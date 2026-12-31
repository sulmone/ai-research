module

public import WideAuxNumericScheduleCm
public import WideDirectPriceRateCm
public import RetimedMainFloorSharpRateCm
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The wide source uses its actual base-inverse counters and a fixed
26-frame itinerary. Its arithmetic controller has rate B. -/
noncomputable section
namespace WideDirectSharpFareCm

open Filter BitTape BitXCode
open BitYBackend (Rate Cost)
open WideAuxNumericScheduleCm (Rates mount algebraicBase)
open BitTape.Public (Field)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open LateInternalGatePrices (genus)
open RetimedMainFloorSharpRateCm (units_rate)

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

variable {X : ℕ → Type}

private theorem raw_rate (r : Rates) (positive : (0 : ℝ) < r.base)
    (field : ∀ N, X N → Field N) :
    Rate (r.base : ℝ) (fun N x => (mount r (field N x)).field.raw) :=
  ((Rate.c 4096).left (Public.cand_rate.add Public.repeats_rate)).left (units_rate positive)

private theorem alg_rate (r : Rates) (positive : (0 : ℝ) < r.base)
    (field : ∀ N, X N → Field N) :
    Rate (r.base : ℝ) (fun N x => (mount r (field N x)).field.alg) :=
  ((Rate.c 4096).left (units_rate positive)).right Public.repeats_rate

theorem search_rate (r : Rates) (positive : (0 : ℝ) < r.base) (field : ∀ N, X N → Field N)
    {width alg : Cost X} (physical : Rate 0 width)
    (size : Rate 0 (fun N x => (mount r (field N x)).rational.size))
    (ratScreen : Rate 0 (fun N x => genus (mount r (field N x)).rational))
    (algScreen : Rate 0 alg) :
    Rate (r.base : ℝ) (fun N x => WideDirectDescentCm.price (mount r (field N x)) (width N x) (alg N x)) :=
  WideDirectPriceRateCm.search_rate physical size ratScreen algScreen (raw_rate r positive field)
    (alg_rate r positive field) 26 (Eventually.of_forall fun N x => (WideAuxNumericScheduleCm.depth r (field N x)).le)

end WideDirectSharpFareCm

#print axioms WideDirectSharpFareCm.search_rate
