module

public import MainRecursiveFareCm

@[expose] public section

/-! Bound all ten actual Main launch fares from the prices of reached
local counters. The bounded stack depth keeps child expansion small. -/
noncomputable section
namespace MainQuotaRecurrenceCm

open Filter BitTape BitXCode BitYBackend
open RetimedMainCallbackCm (Plan Limits routes)
open BitYSource (reportScale)
open BitYSource.Climb (toll testMax)
open LateInternalGatePrices (genus)
open MainRecursiveFareCm (line internal root largest)

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3900000

def localFee (y alg : ℕ) (b : Limits) := b.raw * genus y + b.alg * alg

def rootFee {N : ℕ} (c : Plan N) (i : Fin 10) :=
  localFee (c.top i).rational (reportScale true (c.top i).base (c.top i).target) (c.root i)

def levelFee {N : ℕ} (c : Plan N) (j : ℕ) :=
  let level := c.cut j
  localFee (FifthOwnRationalPopulation.rationalCutoff N)
    (reportScale level.fast (2 ^ c.schedule.terminal) (2 ^ level.next)) level.limits

def expansion (N : ℕ) := 2048*(N.size+1)^2+1

def base (N fare : ℕ) := 1+fare+toll N 0

structure Paid {N : ℕ} (c : Plan N) (fare : ℕ) : Prop where
  root : ∀ i, rootFee c i ≤ fare ∧ (c.root i).cand ≤ 1024*(N.size+1)
  inner : ∀ j ≤ N.size.size+5, levelFee c j ≤ fare ∧ (c.cut j).limits.cand ≤ 1024*(N.size+1)

theorem candidate_bound (N : ℕ) : RoutedSourceTransaction.candidateCap N ≤ 1024*(N.size+1) := by
  unfold RoutedSourceTransaction.candidateCap
  have h := AuxiliaryPrintedWork.repeatsUpper N
  omega

private theorem line_le {N y alg fare next power : ℕ} (b : Limits)
    (room : localFee y alg b ≤ fare) (cand : b.cand ≤ 1024*(N.size+1))
    (positive : 1 ≤ power) (child : next ≤ power * base N fare) :
    line N y alg next b ≤ expansion N * (power * base N fare) := by
  let U := power * base N fare
  have large : base N fare ≤ U := Nat.le_mul_of_pos_left _ positive
  have count := Nat.mul_le_mul_right (N.size+1) cand
  have mult : b.cand*(N.size+1) ≤ 1024*(N.size+1)^2 := by
    simpa only [pow_two,Nat.mul_assoc] using count
  have accumulated : b.cand*((N.size+1)*(toll N 0+next)) ≤ (1024*(N.size+1)^2)*(2*U) := by
    rw [←Nat.mul_assoc]
    apply Nat.mul_le_mul mult
    unfold base at large
    change next ≤ U at child
    omega
  have first : 1+b.raw*genus y+b.alg*alg ≤ U := by
    unfold localFee at room
    unfold base at large
    omega
  change (1+b.raw*genus y+b.alg*alg)+b.cand*((N.size+1)*(toll N 0+next)) ≤ (2048*(N.size+1)^2+1)*U
  rw [show (1024*(N.size+1)^2)*(2*U) = (2048*(N.size+1)^2)*U by ring] at accumulated
  simpa only [Nat.add_mul,Nat.one_mul] using
    (Nat.add_le_add first accumulated).trans_eq (Nat.add_comm _ _)

private theorem within {N fare : ℕ} (c : Plan N) (paid : Paid c fare) (h j : ℕ)
    (bounded : h+j ≤ N.size.size+5) :
    internal c h j ≤ expansion N ^ h * base N fare := by
  have pos : 0<expansion N := by unfold expansion; positivity
  induction h generalizing j with
  | zero => simp [internal,base]; omega
  | succ h ih =>
    have fit : h+(j+1) ≤ N.size.size+5 := by omega
    have recur := ih (j+1) fit
    have next := paid.inner (j+1) (by omega)
    have pay := line_le (c.cut (j+1)).limits next.1 next.2 (Nat.pow_pos pos) recur
    rw [internal,pow_succ',Nat.mul_assoc]
    exact max_le (recur.trans (Nat.le_mul_of_pos_left _ pos)) pay

theorem largest_le {N fare : ℕ} (c : Plan N) (paid : Paid c fare) :
    largest c ≤ expansion N ^ (N.size.size+1) * base N fare := by
  apply Finset.sup_le
  intro i _
  have pos : 0<expansion N := by unfold expansion; positivity
  have limits := paid.root i
  have routed := RetimedMainWidthCm.route_bound i
  have next := within c paid N.size.size (routes i) (by omega)
  have work := line_le (c.root i) limits.1 limits.2 (Nat.pow_pos pos) next
  rw [pow_succ',Nat.mul_assoc]
  exact work

theorem expansion_rate {X : ℕ → Type} : Rate (X:=X) 0 (fun N _ => expansion N ^ (N.size.size+1)) := by
  let scale (N : ℕ) : ℕ := 1024*(N.size+1)^2
  have amount : Rate (X:=X) 0 (fun N _ => scale N) := (Rate.c 1024).left ((Rate.bits.add (.c 1)).pow 2)
  have depth : Rate (X:=X) 0 (fun N _ => LateInternalOverhead.multiplier N) :=
    Rate.small LateInternalOverhead.multiplierRate
  have bound : Rate (X:=X) 0 (fun N _ => (scale N ^ 2) * (LateInternalOverhead.multiplier N)^2) :=
    (amount.pow 2).left (depth.pow 2)
  refine bound.mono (Eventually.of_forall fun N _ => ?_)
  have wide : expansion N ≤ scale N ^ 2 := by
    have nonzero : 1 ≤ (N.size+1)^2 := Nat.one_le_pow _ _ (by omega)
    have enough : 3 ≤ scale N := by dsimp only [scale]; omega
    rw [show expansion N = 2*scale N+1 by unfold expansion scale; ring]
    nlinarith only [enough, Nat.mul_le_mul_left (scale N) enough]
  refine (Nat.pow_le_pow_left wide _).trans_eq ?_
  rw [pow_succ,← pow_mul, Nat.mul_comm 2, pow_mul]
  change (scale N ^ N.size.size)^2 * scale N ^ 2 = scale N ^ 2 * (scale N ^ N.size.size)^2
  exact Nat.mul_comm _ _

theorem aggregate {X : ℕ → Type} {c : ∀ N, X N → Plan N} {work : Cost X} {b : ℝ}
    (scale : Rate b work) (paid : ∀ᶠ N : ℕ in atTop, ∀ x : X N, Paid (c N x) (work N x)) :
    Rate b (fun N x => largest (c N x)) := by
  have tollRate : Rate (X:=X) 0 (fun N _ => toll N 0) := by
    unfold toll testMax
    simp only [Nat.zero_mul,Nat.zero_add]
    exact ((Rate.c 2).left (((Rate.c 38).left (((Rate.c 3).left Rate.bits).add (.c 1))).add (.c 56))).add (.c 100)
  have envelope : Rate b (fun N x => base N (work N x)) :=
    (((Rate.c 1).widen scale.sign).add scale).add (tollRate.widen scale.sign)
  exact (expansion_rate.left envelope).mono (paid.mono (fun N h x => largest_le _ (h x)))

end MainQuotaRecurrenceCm

#print axioms MainQuotaRecurrenceCm.aggregate
