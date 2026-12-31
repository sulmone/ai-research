module

public import WideDirectDescentCm
public import RelaxedTerminalPriceCm

@[expose] public section

/-! The charged terminal search preserves the direct coefficient callback's raw quota exponent
at fixed depth. Only the distinct terminal keys multiply that exponent. -/
noncomputable section
namespace WideDirectPriceRateCm

open BitTape BitYBackend Filter
open RelaxedDispatchCm (Mount)
open WideDirectDescentCm (fare fixed area reportUnit rawCost desk depth)
open BitTape.Public (Field)
open LateInternalGatePrices (genus)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {X : ℕ → Type} {N : ℕ} {a b : ℝ}

private theorem area_mono (c : Mount N) (W : ℕ) {h H : ℕ} (le : h ≤ H) :
    area c W h ≤ area c W H := by
  have output := BitTape.Private.Source.output_mono (N := N) (P := desk c W) le
  unfold area
  omega

private theorem fixed_mono (c : Mount N) (W : ℕ) {h H : ℕ} (le : h ≤ H) :
    fixed c W h ≤ fixed c W H := by
  unfold fixed
  gcongr
  exact area_mono c W le

private theorem fare_area_mono (c : Mount N) (W alg : ℕ) {h H : ℕ} (room : h ≤ H) (level : ℕ) :
    fare c W h alg level ≤ fare c W H alg level := by
  induction level with
  | zero => exact fixed_mono c W room
  | succ level ih =>
    exact Private.Source.bill_mono (fixed_mono c W room) le_rfl le_rfl ih le_rfl le_rfl le_rfl le_rfl

private theorem fare_depth_mono (c : Mount N) (W H alg : ℕ) :
    Monotone (fare c W H alg) := by
  apply monotone_nat_of_le_succ
  intro level
  induction level with
  | zero => exact Nat.le_add_right _ _
  | succ level ih =>
    exact Private.Source.bill_mono le_rfl le_rfl le_rfl ih le_rfl le_rfl le_rfl le_rfl

def searchBound (c : Mount N) (W alg H : ℕ) : ℕ := fare c W H alg H + fixed c W H

theorem search_price_le (c : Mount N) (W alg H : ℕ) (room : depth c ≤ H) :
    WideDirectDescentCm.price c W alg ≤ searchBound c W alg H := by
  exact Nat.add_le_add
    ((fare_area_mono c W alg room _).trans (fare_depth_mono c W H alg room))
    (fixed_mono c W room)

variable {cfg : ∀ N, X N → Mount N} {width alg : Cost X}

private theorem span_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) :
    Rate 0 (fun N x => (cfg N x).span (width N x)) :=
  ((Public.span_rate physical).add ((Rate.c 4).left rational)).add (.c 1)

private theorem unit_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) :
    Rate 0 (fun N x => reportUnit (cfg N x) (width N x)) :=
  ((Rate.bits.add (span_rate physical rational)).add (.c 2)).pow _

private theorem desk_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) :
    Rate 0 (fun N x => desk (cfg N x) (width N x)) :=
  ((unit_rate physical rational).add (span_rate physical rational)).add (.c 200)

theorem area_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) (H : ℕ) :
    Rate 0 (fun N x => area (cfg N x) (width N x) H) := by
  have saved := ((desk_rate physical rational).add (.c 10)).left ((Rate.bits.add (.c 4)).pow H)
  have bank := (((Public.budget_rate physical).add (.c 110)).add (span_rate physical rational)).add saved
  exact (bank.add Rate.bits).add (.c 1)

private theorem work_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) :
    Rate 0 (fun N x => Trial.Auxiliary.work
      (Trial.Auxiliary.exponent WideDirectCoefficientCm.code ScreenReport.exponent)
      N ((cfg N x).span (width N x))) := by
  have span := span_rate physical rational
  have desk := desk_rate physical rational
  exact (((Public.fee_rate _ (((Rate.c 2).left span).add (.c 20))).add (Public.susp_rate _ _ desk)).add
    (Public.susp_rate _ _ desk)).add (.c 5)

private theorem fixed_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) (H : ℕ) :
    Rate 0 (fun N x => fixed (cfg N x) (width N x) H) :=
  (((area_rate physical rational H).add (.c H)).add (.c 2)).pow _

private theorem fare_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size))
    (rationalScreen : Rate 0 (fun N x => genus (cfg N x).rational))
    (algebraicScreen : Rate 0 alg)
    (raw : Rate a (fun N x => (cfg N x).field.raw))
    (algebraic : Rate a (fun N x => (cfg N x).field.alg)) (H h : ℕ) :
    Rate a (fun N x => fare (cfg N x) (width N x) H (alg N x) h) := by
  have fixed := fixed_rate physical rational H
  have rawPrice := (work_rate physical rational).add ((unit_rate physical rational).left rationalScreen)
  have fixedWiden := fixed.widen raw.sign
  induction h with
  | zero => exact fixedWiden
  | succ h ih =>
    have returned := ((Rate.c 2).left fixed).widen raw.sign
    have child := Public.cand_rate.left (((Rate.bits.add (.c 1)).add (.c 1)).left (ih.add returned))
    have once := (raw.add ((Rate.c (X := X) 1).widen raw.sign)).right fixed
    exact fixedWiden.add (((once.add (raw.right rawPrice)).add (algebraic.right algebraicScreen)).add child)

theorem search_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size))
    (rationalScreen : Rate 0 (fun N x => genus (cfg N x).rational))
    (algebraicScreen : Rate 0 alg)
    (raw : Rate a (fun N x => (cfg N x).field.raw))
    (algebraic : Rate a (fun N x => (cfg N x).field.alg)) (H : ℕ)
    (depthBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N, depth (cfg N x) ≤ H) :
    Rate a (fun N x => WideDirectDescentCm.price (cfg N x) (width N x) (alg N x)) := by
  have bound : Rate a (fun N x => searchBound (cfg N x) (width N x) (alg N x) H) :=
    (fare_rate physical rational rationalScreen algebraicScreen raw algebraic H H).add
      ((fixed_rate physical rational H).widen raw.sign)
  exact bound.mono (depthBound.mono fun N limited x => search_price_le _ _ _ _ (limited x))

end WideDirectPriceRateCm

#print axioms WideDirectPriceRateCm.search_rate
