/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenArray
public import LatePrivateReports
public import BitGenusVerifiedHandoff
import all LatePrivateReports
import all BitGenusVerifiedHandoff
import all Wave3GPrivateTenCutoffs

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenPaidReport

open Filter Finset
open scoped Classical Topology
open MainPrivateScreenReports (State natPrime value_append extractPositive)
open Wave3GPrivateTenMask (Mask represented usable)
open Wave3GPrivateTenBalanced (chosen)
open Wave3GPrivateTenBoxes (boxes)
open Wave3GPrivateTenCutoffs (target)
open Wave3GPrivateTenAggregate (baseCutoff)
open FastEllipticTreeGate (GateTape combined)
open FastEllipticTargetOnly (TargetTriples)
open CantorPointCountFibres FifthIncoming KalaiClassLaw

open private bit_size_top from Wave3GPrivateTenCutoffs

set_option maxHeartbeats 3800000
set_option maxRecDepth 17000

abbrev Coins (N : ℕ) (B : ℚ) (j : Fin 10) :=
  GateTape N N.size (baseCutoff N B j) (target N j) N.size

def tree (N : ℕ) (B : ℚ) (j : Fin 10) (a : ℕ) (ap : 0<a) (t : Coins N B j) :
    SmallPart.Tree a :=
  if h : a≤N then
    combined (fun p=>decide p.Prime) N N.size (baseCutoff N B j) (target N j) N.size a ap h t
  else LatePrivateReports.neutral a ap

def advance {N a : ℕ} {B : ℚ} {j : Fin 10} (s : State a) (g : Coins N B j) :
    State a := by
  let T := tree N B j s.remaining s.remaining_pos g
  let next := SmallPart.extract (target N j) T
  have h := SmallPart.extractSound (target N j) T
  refine ⟨s.factors++next.1,next.2,?_,?_,extractPositive _ T⟩
  · intro pe mem
    rcases List.mem_append.mp mem with left|right
    · exact s.valid pe left
    · exact ⟨natPrime (h.1 pe right).1,(h.1 pe right).2.2⟩
  · rw [value_append,Nat.mul_assoc,h.2,s.product]

def Safe {N : ℕ} {B : ℚ} {j : Fin 10} {a : ℕ} (pos : 0<a) (g : Coins N B j) : Prop :=
  SmallPart.safe (target N j) (tree N B j a pos g)

theorem rough {N a : ℕ} {B : ℚ} {j : Fin 10} (s : State a) (g : Coins N B j)
    (ok : Safe s.remaining_pos g) : SmallPart.Rough (target N j) (advance s g).remaining :=
  (SmallPart.completeIff _ _).mpr ok

theorem ordinary {N : ℕ} (mask : Mask N) (z : Reduced N) (hz : z∈represented mask)
    (q : ℕ) (qp : q.Prime) (d : q∣z.a) : ¬NumericalPrimeBands.bad q := by
  obtain ⟨x,prod⟩:=(mem_filter.mp hz).2
  rw [prod] at d
  obtain ⟨p,hp,div⟩:=(qp.prime.dvd_finsetProd_iff id).mp d
  obtain ⟨i,_,h⟩:=mem_biUnion.mp hp
  have u : p∈usable mask i := (mem_powersetCard.mp (x.2 i).property).1 h
  have pp := (sourcePrimeData (mem_filter.mp u).1).1
  have eq : q=p := ((Nat.dvd_prime pp).mp div).resolve_left qp.ne_one
  exact eq ▸ (mem_filter.mp u).2.2.2

theorem domains {B : ℚ} (bp : (0:ℝ)<B) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ j : Fin 10,k≤baseCutoff N B j := by
  have u := LatePrivateCutoffs.units_limit bp
  have b : ∀ᶠ N : ℕ in atTop,k≤LatePrivateCutoffs.units B N := by
    filter_upwards [u.eventually (lt_mem_nhds (half_lt_self bp)),
      FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (Real.log (k:ℝ)/((B:ℝ)/2)),
      FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N lim big hp
    by_cases z : k=0
    · simp [z]
    have kp : (0:ℝ)<k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
    have up : (0:ℝ)<LatePrivateCutoffs.units B N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (Real.log_le_log_iff kp up).mp
    have l := (lt_div_iff₀ hp).mp lim
    have h := (div_le_iff₀ (half_pos bp)).mp big
    exact h.trans (by linarith only [l])
  have e (j : Fin 10) : ∀ᶠ N : ℕ in atTop,k≤target N j := by
    filter_upwards [(bit_size_top j).eventually_ge_atTop (k+1)] with N h
    unfold target at h ⊢
    rw [Nat.size_pow] at h
    exact (Nat.le_of_succ_le_succ h).trans (Nat.lt_two_pow_self (n:=_)).le
  filter_upwards [b,eventually_all.mpr e] with N h w
  exact fun j => le_min h (w j)

/-- The actual two recognizers consume the residual of the preceding
screens. The fixed residual failure debit is uniform over divisors of
each represented norm, allowing a fresh-tape iteration. -/
theorem price (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {c : ℝ} (cp : 0<c) (models : TargetTriples c) {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop,∀ (mask : Mask N) (z : Reduced N),z∈represented mask →
      ∀ (j : Fin 10) (a : ℕ) (ap : 0<a),a∣z.a →
      2^(128*N.size)*((univ : Finset (Coins N B j)).filter (fun t=>¬Safe ap t)).card
        ≤(4*N.size)*Fintype.card (Coins N B j) := by
  obtain ⟨bmin,ymin,law⟩ := FastEllipticTargetTree.combinedDyadic rh
    (publishedFibres (BitGenusVerifiedHandoff.pointCount rh grh)) cp models
  filter_upwards [domains bp (max bmin ymin),eventually_ge_atTop (4:ℕ)] with N cuts large
  intro mask z hz j a ap div
  have zn : z.a≤N := by
    have sq : z.a^2≤4*N := z.leading_square_bound
    by_contra! h
    nlinarith only [sq,Nat.mul_le_mul large (Nat.le_refl N),Nat.mul_self_lt_mul_self h]
  have fit := (Nat.le_of_dvd z.positive div).trans zn
  have lo := (le_max_left bmin ymin).trans (cuts j)
  have baseLe : baseCutoff N B j≤target N j := min_le_right _ _
  have hi := ((le_max_right bmin ymin).trans (cuts j)).trans baseLe
  let test := fun p : ℕ=>decide p.Prime
  have tail := law N N.size (baseCutoff N B j) (target N j) N.size a ap fit lo hi baseLe
    (Nat.size_pos.mpr (by omega)) (fun q qp _ qd _=>ordinary mask z hz q qp (qd.trans div)) test
    (fun _=>rfl)
  have eqCount : ((univ : Finset (Coins N B j)).filter (fun t=>¬Safe ap t)).card =
      SmallFactorTreePrice.count (fun t=>¬SmallPart.safe (target N j)
        (combined test N N.size (baseCutoff N B j) (target N j) N.size a ap fit t)) := by
    unfold SmallFactorTreePrice.count
    congr 1
    ext t
    simp only [mem_filter,mem_univ,true_and,Safe,tree,dite_eq_left fit,test]
  rw [eqCount]
  exact tail.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.size_le_size fit)))

end Wave3GPrivateTenPaidReport

#print axioms Wave3GPrivateTenPaidReport.price
