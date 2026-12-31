/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericFullPrivateTraceCm
public import NumericPrivateClassLawCm
public import ConfigurablePrivateScreenReaderCm

@[expose] public section

/-! Interleave the actual class cursor and ten-screen reader in the
adaptive plan, keeping the augmented chronological rows. -/
noncomputable section
namespace NumericPrivatePlanLawCm

open BitTape KalaiClassLaw
open MainPrivateScreenReports (State initial)
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open AdaptiveClassDraw

set_option maxRecDepth 28000
set_option maxHeartbeats 5000000
open scoped Classical

private theorem publicRead_run {α β : Type} {n : ℕ}
    (cursor : Cursor (Option α)) (reader : Reader β) (next : β → Plan α n)
    {bits tail : List Bool} {out : β} (read : reader.read bits = some (out, tail)) :
    AdaptiveClassTape.execute cursor (ReachedPrivatePlan.publicRead reader next) bits =
      AdaptiveClassTape.execute cursor (next out) tail := by
  induction reader generalizing bits with
  | done value =>
    change some (value, bits) = _ at read
    cases read
    rfl
  | draw zero one ihZero ihOne =>
    cases bits with
    | nil => simp [Reader.read] at read
    | cons bit rest =>
      cases bit
      · exact ihZero read
      · exact ihOne read

abbrev PrivateRow := TenScreenPrivateParityCm.Row

def screen (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N : ℕ} (row : PrivateChronological.Row N) (positive : 0 < row.endpoint.a) :=
  ConfigurablePrivateScreenReaderCm.reader rh grh N (List.ofFn (TenScreenNumericCm.window N))
    (initial row.endpoint.a positive)

def body (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ} (I : Reduced N)
    (finish : List PrivateRow → Reader Bool) :
    (remaining : ℕ) → List PrivateRow → Plan (Reduced N) remaining
  | 0, old => ReachedPrivatePlan.terminal 0 (finish old)
  | n + 1, old => .ask fun J =>
    match BitTape.Private.Endpoint.result I J with
    | .factor d => .stop (decide (BitXHeap.Safe N d))
    | .accepted r =>
      if positive : 0 < r.endpoint.a then
        ReachedPrivatePlan.publicRead (screen rh grh r positive) fun res =>
          body rh grh I finish n (old ++ (res.map (ScheduledFullPrivateSlotCm.row r)).toList)
      else .stop false

def plan (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N horizon : ℕ)
    (finish : Reduced N → List PrivateRow → Reader Bool) : Plan (Reduced N) (horizon + 1) :=
  .ask fun I => body rh grh I (finish I) horizon []

theorem receipt (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N raw : ℕ} {I : Reduced N} {caps : MainPrivateScreenScan.Caps}
    {vs : List (ScheduledPrivateTraceCm.Visit I)} {before after : List Bool}
    (trace : NumericFullPrivateTraceCm.Trace rh grh raw I caps vs before after)
    (finish : List PrivateRow → Reader Bool) (old : List PrivateRow) :
    let cursor := NumericPrivateDrawCm.cursor rh grh raw N
    AdaptiveClassTape.execute cursor (body rh grh I finish vs.length old) before =
      AdaptiveClassTape.execute cursor (ReachedPrivatePlan.terminal 0
        (finish (old ++ NumericFullPrivateTraceCm.rows vs))) after := by
  intro cursor
  induction trace generalizing old with
  | done bits => simp [body, NumericFullPrivateTraceCm.rows, ScheduledPrivateTraceCm.kept]
  | @step v vs before middle tail after eligible margin sample report indexed ih =>
    have read : (screen rh grh v.row v.positive).read middle = some (v.response, tail) := by
      rw [screen, ConfigurablePrivateScreenReaderCm.scan_eq]
      exact report
    simp only [List.length_cons, body, AdaptiveClassTape.execute, FairCursorLaw.chain, cursor, sample,
      Option.elim_some, v.endpoint, dite_eq_left v.positive]
    rw [publicRead_run _ _ _ read, ih]
    cases done : v.response <;> simp [NumericFullPrivateTraceCm.rows, ScheduledPrivateTraceCm.kept,
      ScheduledPrivateTraceCm.Visit.kept, ScheduledFullPrivateSlotCm.row, done, List.append_assoc]
    all_goals rfl

end NumericPrivatePlanLawCm

#print axioms NumericPrivatePlanLawCm.receipt
