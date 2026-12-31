/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PhysicalAuxiliaryBaseCenter
public import AuxiliaryFiniteTransfer
public import OriginalSignedRootTape
import all PhysicalAuxiliaryBaseCenter
import all AuxiliaryFiniteTransfer
import all OriginalSignedRootTape

@[expose] public section

noncomputable section
namespace Wave3GFinitePair

open Filter Real IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales ActualFieldDegree
open scoped Topology Classical

private theorem cutoffBits {κ cap : ℝ} (κ0 : 0<κ) (κ2 : κ<2) (cap0 : 0<cap) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → q≤alphabet κ cap N →
      64≤N.size ∧ degree κ N≤N.size ∧ q≤2^N.size ∧ 2≤(noise N:ℝ)/q ∧
      log (1024*(degree κ N:ℝ)+1024)≤Real.pi*((noise N:ℝ)/q)^2 := by
  filter_upwards [PhysicalAuxiliaryBaseCenter.scales κ κ0 κ2,
    PhysicalAuxiliaryLatticeTail.room κ cap κ0 cap0,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2048,eventually_gt_atTop (0:ℕ)]
    with N sizes room big np
  intro q qp qCap
  let j := (N.size:ℝ)
  let V := alphabet κ cap N
  have Vp : 0<V := Nat.pow_pos (by decide)
  have sq : V≤V^2 := by
    simpa only [pow_two] using Nat.le_mul_of_pos_right V Vp
  have mN : height κ N≤N := by
    apply Nat.floor_le_of_le
    have d1 : (1:ℝ)≤degree κ N := Nat.one_le_cast.mpr ((by decide : 1≤3).trans (ActualFieldDegree.rounding (ActualFieldDegree.target κ N)).2.1)
    have upper : 1/(degree κ N:ℝ)≤1 :=
      (div_le_iff₀ (zero_lt_one.trans_le d1)).mpr (by simpa only [one_mul] using d1)
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr np) upper
  have dj : degree κ N≤N.size := by
    by_contra! bad
    exact not_le_of_gt (Nat.lt_size_self N) ((Nat.pow_le_pow_right (by decide : 0<2) bad.le).trans
      (sizes.1.trans mN))
  have j0 : (2048:ℝ)≤j := by dsimp only [j]; exact_mod_cast big
  have jp : 0<j := (by norm_num : (0:ℝ)<2048).trans_le j0
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have sq6 : 1≤sqrt (6:ℝ) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have qV : (q:ℝ)≤(V:ℝ)^2 := by exact_mod_cast qCap.trans sq
  have spread : j≤(noise N:ℝ)/q := (le_div_iff₀ qr).mpr (calc
    _ ≤ j*(V:ℝ)^2 := mul_le_mul_of_nonneg_left qV jp.le
    _ ≤ (j*sqrt 6)*(V:ℝ)^2 := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right jp.le sq6) (sq_nonneg _)
    _ ≤ _ := room)
  have j1 : 1≤j := by linarith only [j0]
  have jq : q≤2^N.size := by
    have qNoise : q≤noise N := Nat.cast_le.mp ((one_le_div qr).mp (j1.trans spread))
    apply qNoise.trans
    unfold noise
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.ceil_le.mpr
    exact (sqrt_le_iff).mpr ⟨jp.le, le_self_pow₀ j1 (by decide)⟩
  have two : 2≤(noise N:ℝ)/q := (by linarith only [j0] : (2:ℝ)≤j).trans spread
  have dr : (degree κ N:ℝ)≤j := Nat.cast_le.mpr dj
  have lh := log_le_sub_one_of_pos (by positivity : 0<(1024:ℝ)*(degree κ N:ℝ)+1024)
  have quad := mul_le_mul_of_nonneg_right j0 jp.le
  have logBound : log (1024*(degree κ N:ℝ)+1024)≤j^2 := by
    nlinarith only [lh,dr,quad,j0]
  have pi1 : 1≤Real.pi := by linarith only [Real.pi_gt_three]
  exact ⟨by omega,dj,jq,two,logBound.trans ((pow_le_pow_left₀ jp.le spread 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) pi1))⟩

/-- The marked and unmarked branches of the actual rounded tape
inherit the same positive-plane estimates up to squared exponential
precision. No printed degree or child cutoff is used here. -/
theorem finiteComparison {κ cap : ℝ} (κ0 : 0<κ) (κ2 : κ<2) (cap0 : 0<cap) :
    ∀ᶠ N : ℕ in atTop, ∀ n q Q r : ℕ,
      n+2=degree κ N → (q=1 ∨ q.Prime ∧ 2<q) → q≤alphabet κ cap N →
      ∀ (f : FieldIncidences.Form (n+2)) (s : ZMod q), (q=1 ∨ admissible q Q r s) →
      ∀ F : (Fin (n+2)→ℤ)→ℝ, (∀ x,|F x|≤1) →
        |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s F-
          AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s F|≤(exp (-H N))^2 := by
  filter_upwards [cutoffBits κ0 κ2 cap0,OriginalSignedRootTape.precisionRate 1 zero_le_one,geometry]
    with N guards precision geo
  intro n q Q r dg condition capQ f s phase F small
  have qp : 0<q := condition.elim (fun eq=>eq ▸ Nat.one_pos) (fun h=>h.1.pos)
  obtain ⟨large,dJ,qJ,flat,wide⟩ := guards q qp capQ
  have sp : 0<noise N := Nat.pow_pos (by decide)
  have cardPrice : (D N)^(-8*IntegerInputScales.B N)≤1 :=
    rpow_le_one_of_one_le_of_nonpos geo.1 (by
      have B0 : 0≤IntegerInputScales.B N := by unfold IntegerInputScales.B; positivity
      linarith only [B0])
  have eBound : 16*(q:ℝ)*exp (-(N.size:ℝ)^10)≤(exp (-H N))^2 := by
    have debit := precision q qp qJ (exp (-H N)) (by rw [neg_one_mul])
    exact debit.trans (mul_le_of_le_one_right (sq_nonneg _) cardPrice)
  rcases condition with eq|⟨pr,q2⟩
  · rw [AuxiliaryFiniteTransfer.finite,AuxiliaryFiniteTransfer.ideal,ite_eq_left eq,ite_eq_left eq]
    have z := DyadicSearchLaw.originalSigned N.size (noise N) (n+2) large sp (dg ▸ dJ) F small
    have h : 2≤16*(q:ℝ) := by rw [eq,Nat.cast_one]; norm_num
    exact z.trans ((mul_le_mul_of_nonneg_right h (exp_pos _).le).trans eBound)
  · let prFact : Fact q.Prime := ⟨pr⟩
    rw [AuxiliaryFiniteTransfer.finite,AuxiliaryFiniteTransfer.ideal,ite_eq_right pr.ne_one,ite_eq_right pr.ne_one]
    exact (OriginalSignedRootTape.affineRoot N.size (noise N) large sp (dg ▸ dJ) qJ q2 f s
      (phase.resolve_left pr.ne_one) flat (dg ▸ wide) F small).2.2.trans eBound

end Wave3GFinitePair

#print axioms Wave3GFinitePair.finiteComparison
