/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FifthChildSlopeGrid
import all FifthChildSlopeGrid

@[expose] public section

noncomputable section
namespace Wave3GRationalNearGuard

open Real Finset FifthChildRationalGrid FifthIncoming
open scoped Classical Topology
set_option maxHeartbeats 1800000

/-- A guarded smooth-rational grid controls the number of near ordered
pairs after any of the subsequent source-dependent site deletions. -/
theorem near {q y j M V Q r : ℕ} [Fact q.Prime] (jp : 0<j) (vp : 0<V)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s)
    (P : Finset (ℕ×ℕ)) (sub : P⊆childBox q y M V Q r s)
    (C A m : ℝ) (m0 : 0≤m)
    (cell : ∀i∈range j,∀k∈range j,
      cellReference q y j M V Q i k+cellAllowance C q j M V Q i
        (RationalGridEnergy.cell (childDenominatorsAt q V) (bkey j V) k)≤A*m/(j:ℝ)^2)
    (good : sumErrors C q y j M V Q r s≤m^2/(j:ℝ)^4) :
    (StrongConcentration.thinCount P (fun v => P.filter (FifthChildSlopeGrid.close j v)):ℝ)≤
      13*(A+1)^2*m^2/(j:ℝ) := by
  let G := childBox q y M V Q r s
  have jp' : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have ref : ∀i∈range j,∀k∈range j,
      (cellCount q y j M V Q r i k s:ℝ)≤(A+1)*m/(j:ℝ)^2 := by
    intro i hi k hk
    have e := (cellSqLeSum C s hi hk).trans good
    have e' : cellError C q y j M V Q r i k s≤m/(j:ℝ)^2 := by
      rw [show m^2/(j:ℝ)^4=(m/(j:ℝ)^2)^2 by rw [div_pow,←pow_mul]] at e
      apply (le_abs_self _).trans
      exact sq_le_sq.mp e |>.trans_eq (abs_of_nonneg (div_nonneg m0 (sq_nonneg _)))
    have cnt := countLe (C:=C) (q:=q) (y:=y) (j:=j) (M:=M) (V:=V) (Q:=Q)
      (r:=r) (i:=i) (k:=k) s
    linarith only [cnt,cell i hi k hk,e',show (A+1)*m/(j:ℝ)^2=
      A*m/(j:ℝ)^2+m/(j:ℝ)^2 by ring]
  have cells : (∑i∈range j,∑k∈range j,(cellCount q y j M V Q r i k s:ℝ)^2)≤
      (j:ℝ)^2*((A+1)*m/(j:ℝ)^2)^2 := by
    have b := sum_le_sum (fun i hi => sum_le_sum (fun k hk =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (ref i hi k hk) 2))
    simp only [sum_const,card_range,nsmul_eq_mul] at b
    exact b.trans_eq (by ring)
  have inclusion : FifthChildSlopeGrid.pairSet j P⊆FifthChildSlopeGrid.pairSet j G := by
    intro p hp
    obtain ⟨h,cond⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_product.mp h).1,sub (mem_product.mp h).2⟩,cond⟩
  have c := (Nat.cast_le.mpr (card_le_card inclusion) : ((FifthChildSlopeGrid.pairSet j P).card:ℝ)≤_)
  rw [FifthChildSlopeGrid.pairSetCard] at c
  refine c.trans ((FifthChildSlopeGrid.physicalClose jp vp hQ hr s hs).trans ?_)
  calc
    _ ≤ 13*(j:ℝ)*((j:ℝ)^2*((A+1)*m/(j:ℝ)^2)^2) := mul_le_mul_of_nonneg_left cells (by positivity)
    _ = _ := by field_simp [jp'.ne']

/-- The actual grid-good predicate is charged by the pooled GRH
residual energy, with its schedule-dependent reference mass. -/
theorem bad_mass {q y j M V : ℕ} [NeZero q]
    (C m E : ℝ) (jp : 0<j) (mp : 0<m)
    (budget : markedMean q M (fun Q r s => sumErrors C q y j M V Q r s)≤E) :
    markedMean q M (fun Q r s =>
      if m^2/(j:ℝ)^4<sumErrors C q y j M V Q r s then 1 else 0)≤
        ((j:ℝ)^4/m^2)*E := by
  let B := (j:ℝ)^4/m^2
  have jP : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have B0 : 0≤B := by dsimp only [B]; positivity
  have h := markedMono q M
    (fun Q r s => if m^2/(j:ℝ)^4<sumErrors C q y j M V Q r s then 1 else 0)
    (fun Q r s => B*sumErrors C q y j M V Q r s) (by
      intro Q _ r _ s _
      split
      · rename_i hit
        have p := (div_lt_iff₀ (pow_pos jP 4)).mp hit
        unfold B
        rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos mp),one_mul]
        linarith only [p]
      · exact mul_nonneg B0 (sumErrorNonneg C q y j M V Q r s))
  rw [markedScale] at h
  exact h.trans (mul_le_mul_of_nonneg_left budget B0)

/-- A coarse smooth-rational grid bounds the part discarded to keep
the projected centers away from the exact ancestor slope. -/
theorem discard {q y j M V Q r : ℕ} [Fact q.Prime] (jp : 0<j) (vp : 0<V)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s)
    (P : Finset (ℕ×ℕ)) (sub : P⊆childBox q y M V Q r s)
    (C A m center δ : ℝ) (m8 : 8≤m) (sep : 2*δ<1/(j:ℝ))
    (large : 1664*(A+1)^2≤(j:ℝ))
    (cell : ∀i∈range j,∀k∈range j,
      cellReference q y j M V Q i k+cellAllowance C q j M V Q i
        (RationalGridEnergy.cell (childDenominatorsAt q V) (bkey j V) k)≤A*m/(j:ℝ)^2)
    (good : sumErrors C q y j M V Q r s≤m^2/(j:ℝ)^4) :
    ((P.filter (fun v => |(v.1:ℝ)/v.2-center|≤δ)).card:ℝ)≤m/8 := by
  let S := P.filter (fun v => |(v.1:ℝ)/v.2-center|≤δ)
  have sSub : S⊆childBox q y M V Q r s := (filter_subset _ _).trans sub
  have h := near jp vp hQ hr s hs S sSub C A m (by linarith only [m8]) cell good
  have all : S.offDiag⊆FifthChildSlopeGrid.pairSet j S := by
    intro p pm
    obtain ⟨p1,p2,ne⟩ := mem_offDiag.mp pm
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨p1,p2⟩,ne,?_⟩
    have a := (mem_filter.mp p1).2
    have b := (mem_filter.mp p2).2
    have gap := abs_sub_le ((p.2.1:ℝ)/p.2.2) center ((p.1.1:ℝ)/p.1.2)
    rw [abs_sub_comm center] at gap
    linarith only [gap,a,b,sep]
  have l := (Nat.cast_le.mpr (card_le_card all) : (S.offDiag.card:ℝ)≤(FifthChildSlopeGrid.pairSet j S).card)
  rw [FifthChildSlopeGrid.pairSetCard] at l
  have na : (S.offDiag.card:ℝ)≤13*(A+1)^2*m^2/(j:ℝ) := l.trans h
  by_cases small : S.card≤1
  · exact (by exact_mod_cast small : (S.card:ℝ)≤1).trans (by linarith only [m8])
  have big : 2≤S.card := by omega
  have subNat : S.card≤S.card*S.card := Nat.le_mul_of_pos_right _ (by omega)
  rw [offDiag_card,Nat.cast_sub subNat,Nat.cast_mul] at na
  have bP : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have work : (S.card:ℝ)^2≤26*(A+1)^2*m^2/(j:ℝ) := by
    have starting : (2:ℝ)≤S.card := Nat.cast_le.mpr big
    have charge := mul_le_mul_of_nonneg_right starting (Nat.cast_nonneg S.card : 0≤(S.card:ℝ))
    calc
      _ ≤ 2*((S.card:ℝ)*(S.card:ℝ)-(S.card:ℝ)) := by nlinarith only [charge]
      _ ≤ _ := (mul_le_mul_of_nonneg_left na (by norm_num)).trans_eq (by ring)
  have m8p : 0≤m/8 := div_nonneg (by linarith only [m8]) (by norm_num)
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg S.card : 0≤(S.card:ℝ)) m8p (by decide : (2:ℕ)≠0)).mp
  apply work.trans
  apply (div_le_iff₀ bP).mpr
  have cap := mul_le_mul_of_nonneg_right large (sq_nonneg m)
  nlinarith only [cap]

end Wave3GRationalNearGuard

#print axioms Wave3GRationalNearGuard.near
#print axioms Wave3GRationalNearGuard.bad_mass
#print axioms Wave3GRationalNearGuard.discard
