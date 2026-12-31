/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenPaidScan

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenPaidTape

open Filter Finset
open scoped Classical Topology
open MainPrivateScreenReports (State)
open Wave3GPrivateTenPaidReport (Coins Safe advance)
open Wave3GPrivateTenPaidScan (Tape order safeAlong)
open Wave3GPrivateTenMask (Mask represented)
open FastEllipticTargetOnly (TargetTriples)
open KalaiClassLaw

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

private theorem tapePrice {N a : ℕ} {B : ℚ}
    (scale : ℕ) (charge : Fin 10→ℕ)
    (localPrice : ∀j r (pr : 0<r),r∣a →
      scale*((univ : Finset (Coins N B j)).filter (fun bits=>¬Safe pr bits)).card≤
        charge j*Fintype.card (Coins N B j)) :
    ∀ (l : List (Fin 10)) (s : State a),
      scale*((univ : Finset (Tape N B l)).filter (fun t=>¬safeAlong l s t)).card≤
        (l.map charge).sum*Fintype.card (Tape N B l) := by
  intro l
  induction l with
  | nil => intro s; simp [safeAlong]
  | cons j rest ih =>
    intro s
    let Bad (g : Coins N B j) := (univ : Finset (Tape N B rest)).filter
      (fun cs=>¬safeAlong (j::rest) s (g,cs))
    let Head := (univ : Finset (Coins N B j)).filter (fun g=>¬Safe s.remaining_pos g)
    have bound (g : Coins N B j) : scale*(Bad g).card≤
        (rest.map charge).sum*Fintype.card (Tape N B rest)+Fintype.card (Tape N B rest)*
        (if g∈Head then scale else 0) := by
      by_cases ok : Safe s.remaining_pos g
      · simpa only [Bad,Head,safeAlong,ok,true_and,mem_filter,mem_univ,true_and,
          not_true_eq_false,ite_false,Nat.mul_zero,Nat.add_zero] using ih (advance s g)
      · simp [Bad,Head,safeAlong,ok,Nat.mul_comm scale]
    have fibres : ((univ : Finset (Tape N B (j::rest))).filter
        (fun cs=>¬safeAlong (j::rest) s cs)).card=∑g : Coins N B j,(Bad g).card := by
      let P (g : Coins N B j) (xs : Tape N B rest) := ¬safeAlong (j::rest) s (g,xs)
      have h : ((univ : Finset (Tape N B (j::rest))).filter
          (fun cs=>¬safeAlong (j::rest) s cs)) =
          ((univ : Finset (Coins N B j×Tape N B rest)).filter (fun cs=>P cs.1 cs.2)) := by
        exact @Finset.filter_congr_decidable _ _ _ _ _
      rw [h]
      refine Eq.trans ?_ ((MainInternalChildLoop.cardByFibre P).trans ?_)
      · congr 1
        ext t
        simp only [mem_filter,mem_univ,true_and]
      · apply sum_congr rfl
        intro g _
        congr 1
        ext t
        simp only [Bad,P,mem_filter,mem_univ,true_and]
    have price : scale*Head.card≤charge j*Fintype.card (Coins N B j) :=
      localPrice j s.remaining (s.remaining_pos) (PrivateScreenTape.remainingDivides s)
    have summed := sum_le_sum (s:=univ) (fun g (_ : g∈(univ : Finset (Coins N B j)))=>bound g)
    have headSum : (∑g : Coins N B j,(if g∈Head then scale else 0))=Head.card*scale := by
      rw [←Finset.sum_filter]
      simp
    have product : Fintype.card (Tape N B (j::rest))=Fintype.card (Coins N B j)*Fintype.card (Tape N B rest) :=
      Fintype.card_prod _ _
    rw [fibres,mul_sum]
    refine summed.trans ?_
    rw [List.map_cons,List.sum_cons,product,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,←Finset.mul_sum,headSum]
    calc
      _ ≤ Fintype.card (Coins N B j)*((rest.map charge).sum*Fintype.card (Tape N B rest))+
          Fintype.card (Tape N B rest)*(charge j*Fintype.card (Coins N B j)) := by
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul_left
        exact (Nat.mul_comm _ _).trans_le price
      _ = _ := by ring

/-- On the independent product of the ten actual fresh tape blocks,
the failure count is charged at the residual read from preceding blocks. -/
theorem joint_price (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {c : ℝ} (cp : 0<c) (models : TargetTriples c) {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop, ∀ (mask : Mask N) (z : Reduced N),z∈represented mask →
      ∀ s : State z.a,
      2^(128*N.size)*((univ : Finset (Tape N B order)).filter (fun t=>¬safeAlong order s t)).card
        ≤ 40*N.size*Fintype.card (Tape N B order) := by
  filter_upwards [Wave3GPrivateTenPaidReport.price rh grh cp models bp] with N fresh
  intro mask z hz s
  have p := tapePrice (2^(128*N.size)) (fun _ => 4*N.size) (fresh mask z hz) order s
  have c : (order.map (fun _ => 4*N.size)).sum=40*N.size := by
    change (order.map (Function.const (Fin 10) (4*N.size))).sum=_ 
    rw [List.map_const,List.sum_replicate]
    rw [order,List.length_finRange]
    ring
  rw [c] at p
  exact p

end Wave3GPrivateTenPaidTape

#print axioms Wave3GPrivateTenPaidTape.joint_price
