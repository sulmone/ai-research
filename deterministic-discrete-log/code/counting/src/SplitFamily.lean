import Family

open Groundwork Polynomial DetDLP DetDLP.AppendixD4 DetDLP.ResidualScalarOracle
open OAI.Algorithms.SubexponentialSAT Computation SqrtLogSpace
open ClosedLean.Family (readField reader budget mul_time)

set_option maxHeartbeats 800000

namespace ClosedLean.SplitFamily
noncomputable section

def mass : ℕ := 2^27
def scale (k : ℕ) := mass * 8^k

def matching (m : ℕ) : Graph where
  nV := 2*m
  nE := m
  endpoints e := (⟨e.val, by omega⟩, ⟨m+e.val, by omega⟩)
  side v := decide (m ≤ v.val)
  bipartite e := by simp [Nat.not_le_of_lt e.isLt]

theorem degree_le_one (m : ℕ) (v : Fin (matching m).nV) : (matching m).deg v ≤ 1 := by
  unfold BipartiteMultigraph.deg BipartiteMultigraph.ports
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), Finset.card_le_one_iff]
  intro a b ha hb
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at ha hb
  have hv (i : Fin m) (h : ((matching m).endpoints i).1 = v ∨ ((matching m).endpoints i).2 = v) :
      i.val = v.val ∨ m+i.val = v.val := h.imp (congrArg Fin.val) (congrArg Fin.val)
  have := hv a ha; have := hv b hb
  exact Fin.ext (by have ha' : a.val < m := a.isLt; have hb' : b.val < m := b.isLt; omega)

def sched (k : ℕ) : Schedule := ⟨mass-1,k,1,4,fun _ => 1,fun _ => 1,k+30⟩

private theorem mass_at_start (k : ℕ) : scale k / 8^k = mass :=
  Nat.mul_div_cancel _ (by positivity)

private theorem points_fit (k : ℕ) : points mass 1 ≤ 2^(k+30) :=
  (by decide : points mass 1 ≤ 2^30).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem active (k : ℕ) : Active (sched k) (scale k) 1 33 := by
  constructor
  · change scale k / 8^(k+1) ≤ mass-1
    rw [pow_succ, ← Nat.div_div_eq_div_mul, mass_at_start]; decide
  · intro d M hlo hhi
    have hd : d.val = 0 := by have := d.isLt; change _ < 1 at this; omega
    change M ≤ scale k / 8^(k+d.val) at hhi
    rw [hd, add_zero, mass_at_start] at hhi
    change mass-1 < M at hlo
    have hmass : 0 < mass := by decide
    obtain rfl : M = mass := by omega
    dsimp only [sched]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, points_fit k, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    have hp : inherited (sched k) (scale k) 1 d.val = 1 := by simp [hd, inherited]
    change (inherited (sched k) (scale k) 1 d.val + increase mass 1 1 0)*1 ≤ 33*mass*tileScale 1 0
    rw [hp]; decide

@[simp] theorem charge (k : ℕ) : exponent (sched k) (scale k) = (mass-1 : ℕ) + (mass : ℝ) := by
  change _ + (∑ d : Fin 1, ((scale k : ℝ) / 8^(k+d.val)) / Real.sqrt (1:ℕ)) = _
  simp [scale, sched]

private theorem degree_budget (k : ℕ) : 2^(k+30) ≤ (scale k+2)^2 := by
  have h : 2^k ≤ 8^k := Nat.pow_le_pow_left (by decide) _
  have hs : 8 ≤ scale k := (by decide : 8 ≤ mass).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have step : 2^(k+30) ≤ 8*scale k := by
    rw [pow_add, scale, ← Nat.mul_assoc, Nat.mul_comm (2^k)]
    exact Nat.mul_le_mul_left (8*mass) h
  exact step.trans (by nlinarith [Nat.mul_le_mul_right (scale k) hs])

def uniformTable (G : Graph) {f : ℤ[X]} {l : ℕ} (x : B f l 1) : Tensor G (B f l 1) := fun _ _ => x

/-- All assignments give the same product. Their even multiplicity vanishes at precision one. -/
theorem contract_zero (G : Graph) (hedges : 0 < G.nE) {f : ℤ[X]} {l : ℕ} (x : B f l 1) :
    BTNContract G (uniformTable G x) = 0 := by
  let h : ZMod (2^1) →+* B f l 1 := (AdjoinRoot.of _).comp (AdjoinRoot.of _)
  have h2 : (2 : B f l 1) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg h (by decide : (2 : ZMod (2^1)) = 0)
  have vanish (a v : ℕ) (ha : a ≠ 0) : (∑ _ : Fin a → Bool, ∏ _ : Fin v, x) = 0 := by
    simp [Finset.sum_const, Finset.prod_const, Finset.card_univ,
      nsmul_eq_mul, h2, ha]
  exact vanish G.nE G.nV (by omega)

private theorem encoding_bounds (G : Graph) (m : ℕ) (w : Bits)
    (hg : G.encode.length ≤ m) (hv : G.nV ≤ m)
    (large : 128 ≤ m) (v : Fin G.nV) (α : Fin (G.deg v) → Bool) (hdeg : G.deg v ≤ 4) :
    let n := m+w.length
    (encodeBTNInstance w G m 1 m).length+1 ≤ n^2 ∧
    (encodePortQuery w v.val (List.ofFn α)).length+1 ≤ n^2 := by
  have hcw := w4_M5QueryBridge.length_countWord_le m
  have hcv := w4_M5QueryBridge.length_countWord_le v.val
  have h1 : (countWord 1).length = 1 := rfl
  have hv' : v.val < G.nV := v.isLt
  have hbig : 128 * (m+w.length) ≤ (m+w.length)^2 := by
    rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  simp only [encodeBTNInstance, encodePortQuery, Encoding.encodeList, id_eq, List.length_append,
    List.length_cons, List.length_nil, w4_M5QueryBridge.length_frame, List.length_ofFn]
  constructor <;> omega

theorem scale_ge (k : ℕ) : k ≤ scale k :=
  Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 8) k).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < mass)))

/-- Frontier requires size ≤ edge count and truncation ≤ D(size+1)^d. No fixed D,d
    can admit all these unchanged networks, even if Frontier's size is chosen afresh. -/
theorem exceeds_frontier_truncation (D d k₀ : ℕ) : ∃ k ≥ k₀, ∀ s ≤ mass,
    D * (s+1)^d < scale k := by
  let k := k₀ + D*(mass+1)^d + 1
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  intro s hs
  have h : D*(s+1)^d ≤ D*(mass+1)^d := Nat.mul_le_mul_left D (Nat.pow_le_pow_left (Nat.succ_le_succ hs) d)
  exact lt_of_lt_of_le (by dsimp [k]; omega : D*(s+1)^d < k) (scale_ge k)

private def desc (k : ℕ) (f : ℤ[X]) (hf : f.Monic) (x : B f (scale k) 1) : Bits :=
  Encoding.encodeList id [(sched k).bits f, residue f (scale k) 1 hf x]

private def zeroWord (w : Bits) := encodeNatListBin ((w5_M6Sort.decode w).map fun _ => 0)

private theorem zeroWord_residue (f : ℤ[X]) (hf : f.Monic) (l P : ℕ) (x : B f l P) :
    zeroWord (residue f l P hf x) = residue f l P hf 0 := by
  simp [zeroWord, residue, word, List.map_ofFn, Function.comp_def]

private theorem zeroReader : ∃ (A : PrimitiveMachine) (o : Fin A.tapeCount) (k : ℕ),
    ∀ w, RunsWithin A o w (zeroWord (readField 1 w)) (polyBound k w.length) (polyBound k w.length) := by
  apply PolyTBridge.polyT_listBool_runsWithin
  apply w5_M6Sort.encode_poly
  apply PolyT.map (f := fun (_ : Bits) (_ : ℕ) => 0) (PolyT.const 0)
  exact w5_M6Sort.decode_poly.comp (D4Slice.field_poly 1 (D4Slice.field_poly 0 PolyT.id'))

/-- A genuine split with arbitrary coefficient data in the supplied ring. The descriptor carries the
    schedule and one entry. The solver computes the canonical zero from the entry shape. -/
theorem uniform_split (G : Graph) (hM : G.nE = mass) (hV : 0 < G.nV)
    (hcap : G.maxDeg ≤ 4) : ∃ (S E A : PrimitiveMachine) (oS : Fin S.tapeCount)
    (oE : Fin E.tapeCount) (out : Fin A.tapeCount) (c K k₀ : ℕ), 0 < c ∧
    ∀ k, k₀ ≤ k → ∀ (f : ℤ[X]) (hf : f.Monic), RingOK f →
    (f.natDegree = (sched k).κ ∨ f.natDegree = 1) → ∀ x : B f (scale k) 1,
    let s := sched k
    let m := scale k
    let w := desc k f hf x
    let n := m+w.length
    let inp := encodeBTNInstance w G m 1 m
    let Told := n^c
    (2 ≤ m ∧ 1 ≤ Told ∧ G.nE ≤ 1*m / 8^s.start ∧ G.nV ≤ (n+1)^c ∧
      1 ≤ (m+1)^c ∧ 1 ≤ m ∧ m ≤ 1*m ∧ f.natDegree ≤ (m+1)^c) ∧
    (s.H < G.nE ∧ G.maxDeg ≤ s.cap ∧ s.cap ≤ 1*m ∧ 0 < s.κ ∧
      2^s.κ ≤ (m+2)^c ∧ Active s (1*m) 1 33) ∧
    RunsWithin S oS inp (s.bits f) (polyBound c n) (polyBound c n) ∧
    (∀ v α, RunsWithin E oE (encodePortQuery w v.val (List.ofFn α))
        (residue f m 1 hf (uniformTable G x v α)) Told ((n : ℝ)^c)) ∧
    (∀ t : ℕ, 1 ≤ t → RunsWithin A out inp (residue f m 1 hf (BTNContract G (uniformTable G x)))
      (polyBound K n * t * (2 : ℝ)^((K : ℝ)*exponent s m)) (polyBound K n)) := by
  obtain ⟨S,os,ks,hs⟩ := reader 0
  obtain ⟨E,oe,ke,he⟩ := reader 1
  obtain ⟨A,oa,ka,ha⟩ := zeroReader
  let b := ks+ke+ka
  let c := 2*b+2
  refine ⟨S,E,A,os,oe,oa,c,c,128+G.encode.length+G.nV+b,by dsimp [c]; omega,?_⟩
  intro k hk f hf _ hdeg x
  let m := scale k
  let w := desc k f hf x
  let n := m+w.length
  let inp := encodeBTNInstance w G m 1 m
  have hkm := scale_ge k
  have hm : 128+G.encode.length+G.nV+b ≤ m := hk.trans hkm
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hc : 2 ≤ c := by dsimp [c]; omega
  have lin (z : ℕ) : z+1 ≤ (z+1)^c := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=z+1) (by omega) (show 1 ≤ c by omega)
  have hpoly : (n : ℝ)^c ≤ polyBound c n := calc
    _ ≤ ((n : ℝ)+1)^c := by gcongr; linarith
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ c by omega))
  have lens (v : Fin G.nV) (α : Fin (G.deg v) → Bool) : _ := encoding_bounds G m w (by omega) (by omega) (by omega) v α
    ((Finset.le_sup (s := Finset.univ) (f := G.deg) (Finset.mem_univ v)).trans hcap)
  let v₀ : Fin G.nV := ⟨0, hV⟩
  have bi (i : ℕ) (hi : i ≤ b) : polyBound i inp.length ≤ polyBound c n :=
    (budget hn (by dsimp [n]; omega) (by dsimp [c]; omega) (lens v₀ (fun _ => false)).1).trans hpoly
  have keyS : readField 0 inp = (sched k).bits f := by
    simp [readField, inp, encodeBTNInstance, w, desc, D4Slice.field]
  have keyA : zeroWord (readField 1 inp) = residue f m 1 hf 0 := by
    simp [readField, inp, encodeBTNInstance, w, desc, D4Slice.field, m, zeroWord_residue]
  have hv : G.nV ≤ n+1 := by dsimp [n]; omega
  have hd : f.natDegree ≤ (m+1)^c := by
    have hκ : (sched k).κ ≤ (m+1)^2 := by
      change k+30 ≤ (scale k+1)^2
      nlinarith [show 128 ≤ scale k by omega]
    have hj : (m+1)^2 ≤ (m+1)^c := Nat.pow_le_pow_right (by omega) hc
    rcases hdeg with h | h <;> rw [h]
    · exact hκ.trans hj
    · exact Nat.one_le_pow _ _ (by omega)
  refine ⟨⟨by omega, Nat.one_le_pow _ _ hn, ?_, hv.trans (lin n), Nat.one_le_pow _ _ (by omega),
      by omega, by simp, hd⟩, ⟨by change mass-1 < G.nE; rw [hM]; decide, ?_, ?_, by change 0 < k+30; omega,
      (degree_budget k).trans (Nat.pow_le_pow_right (by omega) hc), by simpa using active k⟩, ?_, ?_, ?_⟩
  · change G.nE ≤ 1 * scale k / 8^k
    simp only [one_mul, mass_at_start, hM, le_refl]
  · exact hcap
  · change 4 ≤ 1*m; omega
  · rw [← keyS]; exact PolyTBridge.runsWithin_mono_local (hs inp) (bi ks (by dsimp [b]; omega)) (bi ks (by dsimp [b]; omega))
  · intro v α
    let q := encodePortQuery w v.val (List.ofFn α)
    have keyE : readField 1 q = residue f m 1 hf x := by
      simp [q, readField, encodePortQuery, w, desc, D4Slice.field, m]
    have qb : polyBound ke q.length ≤ (n : ℝ)^c :=
      budget hn (by dsimp [n]; dsimp [b] at hm; omega) (by dsimp [c,b]; omega) (lens v α).2
    change RunsWithin E oe q (residue f m 1 hf x) (↑(n^c : ℕ)) ((n : ℝ)^c)
    rw [← keyE, Nat.cast_pow]
    exact PolyTBridge.runsWithin_mono_local (he q) qb qb
  · intro t ht
    change RunsWithin A oa inp (residue f m 1 hf (BTNContract G (uniformTable G x))) _ _
    rw [contract_zero G (by rw [hM]; decide), ← keyA]
    have be := bi ka (by dsimp [b]; omega)
    have ch : (0 : ℝ) ≤ exponent (sched k) (scale k) := by rw [charge]; positivity
    have factor : (1 : ℝ) ≤ 2^((c : ℝ)*exponent (sched k) (scale k)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) ch)
    have posPoly (a z : ℕ) : 0 ≤ polyBound a z := by unfold polyBound; positivity
    exact PolyTBridge.runsWithin_mono_local (ha inp)
      ((be.trans (mul_time c n t ht)).trans
        (le_mul_of_one_le_right (mul_nonneg (posPoly c n) (Nat.cast_nonneg t)) factor)) be

theorem matching_cap : (matching mass).maxDeg ≤ 4 := by
  apply Finset.sup_le
  intro v _; exact (degree_le_one _ _).trans (by decide)

/-- Concrete inhabited graph, with machines fixed before the unbounded index. -/
theorem matching_family : type_of% (uniform_split (matching mass) rfl (by change 0 < 2*mass; decide) matching_cap) :=
  uniform_split (matching mass) rfl (by change 0 < 2*mass; decide) matching_cap

#print axioms exceeds_frontier_truncation
#print axioms matching_family
#print axioms uniform_split
#print axioms charge
end
end ClosedLean.SplitFamily
