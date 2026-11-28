import Resource
import Definitions.Def_DetDLP_D4Slice
import Definitions.Def_DetDLP_W4_M5QueryBridge

open Polynomial DetDLP DetDLP.AppendixD4 DetDLP.ResidualScalarOracle Groundwork
open OAI.Algorithms.SubexponentialSAT Computation SqrtLogSpace

set_option maxHeartbeats 1000000

namespace ClosedLean.Family
noncomputable section

def graph : Graph := ⟨1, 0, Fin.elim0, fun _ => false, Fin.elim0⟩

def sched (m : ℕ) : Schedule := ⟨0, m, 0, 0, Fin.elim0, Fin.elim0, 1⟩

theorem active (m : ℕ) : Active (sched m) m m 1 := by
  refine ⟨?_, fun d => Fin.elim0 d⟩
  have h : m < 8^m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) m)
  simp [sched, Nat.div_eq_of_lt h]

@[simp] theorem charge (m : ℕ) : exponent (sched m) m = 0 := by
  unfold exponent
  simp only [sched, Nat.cast_zero, zero_add]
  exact Finset.sum_eq_zero fun d _ => Fin.elim0 d

def desc (m : ℕ) (f : ℤ[X]) (hf : f.Monic) (x : B f m m) : Bits :=
  Encoding.encodeList id [(sched m).bits f, residue f m m hf x]

def table {R : Type} (x : R) : Tensor graph R := fun _ _ => x

@[simp] theorem contract {R : Type} [CommRing R] (x : R) : BTNContract graph (table x) = x := by
  change (∑ _ : Fin 0 → Bool, ∏ _ : Fin 1, x) = x
  simp

def readField (i : ℕ) (w : Bits) := D4Slice.field i (D4Slice.field 0 w)

theorem reader (i : ℕ) : ∃ (A : PrimitiveMachine) (o : Fin A.tapeCount) (k : ℕ),
    ∀ w, RunsWithin A o w (readField i w) (polyBound k w.length) (polyBound k w.length) :=
  PolyTBridge.polyT_listBool_runsWithin _ (D4Slice.field_poly i (D4Slice.field_poly 0 PolyT.id'))

private theorem lengths (m : ℕ) (w : Bits) (hm : 128 ≤ m) :
    let n := m + w.length
    (encodeBTNInstance w graph m m m).length + 1 ≤ n^2 ∧
    (encodePortQuery w 0 []).length + 1 ≤ n^2 := by
  have hg : graph.encode.length ≤ 32 := by decide
  have hcw := w4_M5QueryBridge.length_countWord_le m
  have hz : (countWord 0).length = 1 := rfl
  have hbig : 128 * (m+w.length) ≤ (m+w.length)^2 := by
    rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  simp only [encodeBTNInstance, encodePortQuery, Encoding.encodeList, id_eq,
    List.length_append, List.length_cons, List.length_nil, w4_M5QueryBridge.length_frame]
  constructor <;> omega

theorem mul_time (c n t : ℕ) (ht : 1 ≤ t) : polyBound c n ≤ polyBound c n * t :=
  le_mul_of_one_le_right (by unfold polyBound; positivity) (by exact_mod_cast ht)

theorem budget {k c len n : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (hc : 2*k+1 ≤ c) (hl : len+1 ≤ n^2) : polyBound k len ≤ (n : ℝ)^c := by
  have h : k*(len+1)^k ≤ n^c := calc
    _ ≤ n * (n^2)^k := Nat.mul_le_mul hk (Nat.pow_le_pow_left hl _)
    _ = n^(2*k+1) := by rw [← pow_mul, pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right hn hc
  unfold polyBound
  exact_mod_cast h

/-- The generator, entry evaluator, solver, tapes, exponent and size threshold all precede
    the family. The generator and evaluator satisfy their actual run promises. The solver
    meets the target even with any smaller time allowance `Told ≥ 1` in its multiplier. -/
theorem uniform_family : ∃ (S E A : PrimitiveMachine) (oS : Fin S.tapeCount)
    (oE : Fin E.tapeCount) (out : Fin A.tapeCount) (c K m₀ : ℕ),
    0 < c ∧ ∀ (m : ℕ), m₀ ≤ m → ∀ (f : ℤ[X]) (hf : f.Monic), RingOK f →
    f.natDegree ≤ m → ∀ x : B f m m,
    let w := desc m f hf x
    let n := m+w.length
    let inp := encodeBTNInstance w graph m m m
    let Told := n^c
    (2 ≤ m ∧ 1 ≤ Told ∧ graph.nE ≤ 1*m / 8^(sched m).start ∧ graph.nV ≤ (n+1)^c ∧
      1 ≤ m ∧ m ≤ (m+1)^c ∧ m ≤ 1*m ∧ f.natDegree ≤ (m+1)^c) ∧
    Active (sched m) (1*m) m 1 ∧
    RunsWithin S oS inp ((sched m).bits f) (polyBound c n) (polyBound c n) ∧
    (∀ v α, RunsWithin E oE (encodePortQuery w v.val (List.ofFn α))
        (residue f m m hf (table x v α)) Told ((n : ℝ)^c)) ∧
    (∀ t : ℕ, 1 ≤ t → RunsWithin A out inp (residue f m m hf (BTNContract graph (table x)))
      (polyBound K n * t * (2 : ℝ)^((K : ℝ)*exponent (sched m) m)) (polyBound K n)) := by
  obtain ⟨S, os, ks, hs⟩ := reader 0
  obtain ⟨E, oe, ke, he⟩ := reader 1
  let c := 2*(ks+ke)+1
  refine ⟨S,E,E,os,oe,oe,c,c,128+ks+ke,by dsimp [c]; omega,?_⟩
  intro m hm f hf _ hdeg x
  let w := desc m f hf x
  let n := m+w.length
  let inp := encodeBTNInstance w graph m m m
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hc : 1 ≤ c := by dsimp [c]; omega
  have hp (z : ℕ) : z ≤ (z+1)^c := by
    have h := Nat.pow_le_pow_right (n := z+1) (by omega) hc
    exact (Nat.le_succ z).trans (by simpa using h)
  have hpoly : (n : ℝ)^c ≤ polyBound c n := by
    unfold polyBound
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    calc
      _ ≤ ((n : ℝ)+1)^c := by gcongr; linarith
      _ ≤ _ := le_mul_of_one_le_left (by positivity) this
  obtain ⟨hi,hq⟩ := lengths m w (by omega)
  have bi (k : ℕ) (hk : k ≤ ks+ke) : polyBound k inp.length ≤ polyBound c n :=
    (budget hn (by dsimp [n]; omega) (by dsimp [c]; omega) hi).trans hpoly
  have bq : polyBound ke (encodePortQuery w 0 []).length ≤ (n : ℝ)^c :=
    budget hn (by dsimp [n]; omega) (by dsimp [c]; omega) hq
  have keyS : readField 0 inp = (sched m).bits f := by
    simp [readField, inp, encodeBTNInstance, w, desc, D4Slice.field]
  have keyA : readField 1 inp = residue f m m hf x := by
    simp [readField, inp, encodeBTNInstance, w, desc, D4Slice.field]
  have keyE : readField 1 (encodePortQuery w 0 []) = residue f m m hf x := by
    simp [readField, encodePortQuery, w, desc, D4Slice.field]
  refine ⟨⟨by omega, Nat.one_le_pow _ _ hn, Nat.zero_le _, ?_, by omega, hp m,
      by simp, hdeg.trans (hp m)⟩, by simpa using active m, ?_, ?_, ?_⟩
  · exact Nat.one_le_pow _ _ (by omega)
  · rw [← keyS]; exact PolyTBridge.runsWithin_mono_local (hs inp) (bi ks (by omega)) (bi ks (by omega))
  · intro v α
    have hv : v.val = 0 := by have := v.isLt; change _ < 1 at this; omega
    have ha : List.ofFn α = [] := List.length_eq_zero_iff.mp (by rw [List.length_ofFn]; rfl)
    simp only [hv, ha, table, Nat.cast_pow, ← keyE]
    exact PolyTBridge.runsWithin_mono_local (he _) bq bq
  · intro t ht
    simp only [contract, ← keyA, charge, mul_zero, Real.rpow_zero, mul_one]
    exact PolyTBridge.runsWithin_mono_local (he inp) ((bi ke (by omega)).trans (mul_time c n t ht)) (bi ke (by omega))

#print axioms uniform_family
end
end ClosedLean.Family
