/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalBoundedPrivateHitCm
public import CofinalPrivateHistoryExtractionCm
public import NumericPrivateVisitNormCm
public import Batteries.Tactic.OpenPrivate
import all CofinalQuotaPathHistoryCm

@[expose] public section

/-! A credited guarded word pays for the actual ten-window visits.
The early-factor path also pays its final ask, without adding a screen. -/
noncomputable section
namespace CofinalPrivateQuotaHistoryJoinCm

open BitTape
open KalaiClassLaw (Reduced)
open FairStoppedSuffix FairStoppedSuffix.Reader
open AdaptiveClassDraw (Plan)
open ScheduledPrivateTraceCm (Visit)
open NumericFullPrivateTraceCm (Trace)
open CofinalPrivateHistoryPlanCm (History empty body)
open CofinalQuotaGuardPlanCm (Path)
open CofinalQuotaPathHistoryCm (visits_before same_asks)
open CofinalBoundedPrivatePlanCm (mark)
open Wave3GPrivateTenCenteredVisit (raw capVisits before)
open Wave3GPrivateTenCenteredPrefix (quotaForms)
open MainPrivateCounterReserve (debit)
open private read_path from CofinalQuotaPathHistoryCm
open scoped Classical

set_option maxRecDepth 35000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 145000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

/-- Count on the actual visited endpoints in chronological order, using
the proved canonical representative of each accepted endpoint. -/
def visitsCount {seed : Reduced (u*v)} (visits : List (Visit seed)) (i : Fin 10) : ℕ :=
  MainPrivateQuotaRun.count (fun z=>z∈quotaForms (u*v) (before i))
    (fun j=>NumericPrivateVisitNormCm.norm (u:=u) (v:=v) seed (visits.get j).draw)

theorem visited_endpoint {seed : Reduced (u*v)} (visits : List (Visit seed)) (j : Fin visits.length) :
    (visits.get j).row.endpoint=.ofAccepted (NumericPrivateVisitNormCm.norm (u:=u) (v:=v) seed (visits.get j).draw) :=
  NumericPrivateVisitNormCm.visit (u:=u) (v:=v) (visits.get j)

private theorem list_debit {A : Type} (xs : List A) (test : A→Prop) :
    (xs.map (fun a=>debit (test a))).sum=MainPrivateQuotaRun.count test xs.get := by
  have coordinates : List.ofFn (fun i : Fin xs.length=>xs.get i)=xs := by
    change List.ofFn (fun i : Fin xs.length=>xs[i.val])=xs
    exact List.ofFn_getElem
  have mapped : List.ofFn (fun i : Fin xs.length=>debit (test (xs.get i)))=xs.map (fun a=>debit (test a)) := by
    simpa only [List.map_ofFn,Function.comp_def] using
      congrArg (List.map (fun a=>debit (test a))) coordinates
  rw [←mapped,List.sum_ofFn,MainPrivateQuotaRun.count]

theorem debit_eq_visits {seed : Reduced (u*v)} (visits : List (Visit seed)) (i : Fin 10) :
    (visits.map (fun visit=>debit (mark (u:=u) (v:=v) seed i visit.draw))).sum=visitsCount visits i :=
  list_debit visits (fun visit=>mark (u:=u) (v:=v) seed i visit.draw)

/-- The same bounds are available directly on a chronological measured
bill whose visit projection is the recovered private history. -/
theorem bill_counts {seed : Reduced (u*v)} (visits : List (Visit seed)) (bill : List (Visit seed × ℕ))
    (same : bill.map Prod.fst=visits) (limit : Fin 10→ℕ) (paid : ∀ i,visitsCount visits i ≤ limit i) :
    ∀ i,MainPrivateQuotaRun.count (fun z=>z∈quotaForms (u*v) (before i))
      (fun j=>NumericPrivateVisitNormCm.norm (u:=u) (v:=v) seed (bill.get j).1.draw) ≤ limit i := by
  intro i
  have cost := paid i
  rw [←debit_eq_visits,←same,List.map_map] at cost
  exact (le_of_eq (list_debit bill (fun entry=>mark (u:=u) (v:=v) seed i entry.1.draw)).symm).trans cost

omit [Fact (2 < u)] [Fact (2 < v)] in
/-- A completed history consumes exactly its listed class calls. Once
its Boolean continuation starts, the rest of the path is public. -/
theorem completed_path {rawCount : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {seed : Reduced (u*v)} {caps : MainPrivateScreenScan.Caps}
    {visits : List (Visit seed)} {bits after tail : List Bool}
    (trace : Trace rh grh rawCount seed caps visits bits after) (amount : visits.length=rawCount)
    (finish : History→Reader Bool) (read : (finish (empty.after visits)).read after=some (true,tail)) :
    Path (NumericPrivateDrawCm.cursor rh grh rawCount (u*v))
      (body rh grh seed finish rawCount empty) bits (visits.map Visit.draw) tail := by
  let cursor := NumericPrivateDrawCm.cursor rh grh rawCount (u*v)
  have last : Path cursor (body rh grh seed finish 0 (empty.after visits)) after [] tail := by
    change Path cursor (ReachedPrivatePlan.terminal 0 (finish (empty.after visits))) after [] tail
    exact read_path cursor (finish (empty.after visits)) AdaptiveClassDraw.Plan.stop read (.stop 0 tail)
  have span : 0 + visits.length = rawCount := (Nat.zero_add _).trans amount
  have joined := visits_before rh grh trace empty finish (remaining := 0) last
  rw [span, List.append_nil] at joined
  exact joined

omit [Fact (2 < u)] [Fact (2 < v)] in
/-- There is one additional charged ask when a proper factor stops the
plan. It is kept as a debit after the screened chronological visits. -/
theorem factor_path {rawCount : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {seed : Reduced (u*v)} {caps : MainPrivateScreenScan.Caps}
    {visits : List (Visit seed)} {bits beforeFactor tail : List Bool}
    (trace : Trace rh grh rawCount seed caps visits bits beforeFactor) (amount : visits.length<rawCount)
    (finish : History→Reader Bool) (J : Reduced (u*v)) {d : ℕ}
    (drawn : NumericPrivateDrawCm.cursor rh grh rawCount (u*v) beforeFactor=(some J,tail))
    (reply : BitTape.Private.Endpoint.result seed J=.factor d) (safe : BitXHeap.Safe (u*v) d) :
    Path (NumericPrivateDrawCm.cursor rh grh rawCount (u*v))
      (body rh grh seed finish rawCount empty) bits (visits.map Visit.draw++[J]) tail := by
  let cursor := NumericPrivateDrawCm.cursor rh grh rawCount (u*v)
  let remaining := rawCount-visits.length-1
  have stop : Path cursor (body rh grh seed finish (remaining+1) (empty.after visits)) beforeFactor [J] tail := by
    simp only [body]
    apply Path.ask drawn
    rw [reply]
    simpa only [safe,decide_true] using (Path.stop (p:=cursor) remaining tail)
  have total := visits_before rh grh trace empty finish stop
  have length : (remaining+1)+visits.length=rawCount := by dsimp only [remaining]; omega
  rw [length] at total
  exact total

/-- Reconcile the completed native visits with the guarded plan's
already charged calls. The caps are on the actual canonical endpoints. -/
theorem completed_counts (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {seed : Reduced (u*v)} {caps : MainPrivateScreenScan.Caps}
    {visits : List (Visit seed)} {bits after tail : List Bool} {asked : List (Reduced (u*v))}
    (trace : Trace rh grh (raw (u*v) B ζ) seed caps visits bits after)
    (amount : visits.length=raw (u*v) B ζ) (finish : History→Reader Bool)
    (read : (finish (empty.after visits)).read after=some (true,tail))
    (credited : Path (NumericPrivateDrawCm.cursor rh grh (raw (u*v) B ζ) (u*v))
      (body rh grh seed finish (raw (u*v) B ζ) empty) bits asked tail)
    (paid : ∀ i,(asked.map (fun draw=>debit (mark (u:=u) (v:=v) seed i draw))).sum ≤ capVisits (u*v) B ζ i) :
    ∀ i,visitsCount visits i ≤ capVisits (u*v) B ζ i := by
  have exactDraws := (same_asks credited (completed_path rh grh trace amount finish read)).1
  intro i
  have cost := paid i
  rw [exactDraws,List.map_map] at cost
  rw [←debit_eq_visits]
  exact cost

/-- Reconcile the actual early prefix. The remaining debit for J is
separate, since J has no accepted native screen endpoint in this path. -/
theorem factor_counts (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {seed : Reduced (u*v)} {caps : MainPrivateScreenScan.Caps}
    {visits : List (Visit seed)} {bits beforeFactor tail : List Bool} {asked : List (Reduced (u*v))}
    (trace : Trace rh grh (raw (u*v) B ζ) seed caps visits bits beforeFactor)
    (amount : visits.length<raw (u*v) B ζ) (finish : History→Reader Bool) (J : Reduced (u*v)) {d : ℕ}
    (drawn : NumericPrivateDrawCm.cursor rh grh (raw (u*v) B ζ) (u*v) beforeFactor=(some J,tail))
    (reply : BitTape.Private.Endpoint.result seed J=.factor d) (safe : BitXHeap.Safe (u*v) d)
    (credited : Path (NumericPrivateDrawCm.cursor rh grh (raw (u*v) B ζ) (u*v))
      (body rh grh seed finish (raw (u*v) B ζ) empty) bits asked tail)
    (paid : ∀ i,(asked.map (fun draw=>debit (mark (u:=u) (v:=v) seed i draw))).sum ≤ capVisits (u*v) B ζ i) :
    ∀ i,visitsCount visits i+debit (mark (u:=u) (v:=v) seed i J) ≤ capVisits (u*v) B ζ i := by
  have exactDraws := (same_asks credited (factor_path rh grh trace amount finish J drawn reply safe)).1
  intro i
  have cost := paid i
  rw [exactDraws,List.map_append,List.sum_append,List.map_map] at cost
  rw [←debit_eq_visits]
  simpa only [Function.comp_def,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using cost

/-- The numerical extraction and the credited quota path agree on the
same selected class and all later actual calls. -/
inductive Paid (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (seed : Reduced (u*v)) (finish : History→Reader Bool) (bits tail : List Bool) : Prop
  | completed (visits : List (Visit seed)) (after : List Bool)
      (amount : visits.length=raw (u*v) B ζ) (fixed : NumericPrivateExtractionCm.Fixed visits)
      (trace : Trace rh grh (raw (u*v) B ζ) seed PrivatePlanInputCm.caps visits bits after)
      (read : (finish (empty.after visits)).read after=some (true,tail))
      (paid : ∀ i,visitsCount visits i ≤ capVisits (u*v) B ζ i)
  | factor (visits : List (Visit seed)) (beforeFactor : List Bool)
      (amount : visits.length<raw (u*v) B ζ) (fixed : NumericPrivateExtractionCm.Fixed visits)
      (trace : Trace rh grh (raw (u*v) B ζ) seed PrivatePlanInputCm.caps visits bits beforeFactor)
      (J : Reduced (u*v)) (d : ℕ)
      (drawn : NumericPrivateDrawCm.cursor rh grh (raw (u*v) B ζ) (u*v) beforeFactor=(some J,tail))
      (reply : BitTape.Private.Endpoint.result seed J=.factor d) (safe : BitXHeap.Safe (u*v) d)
      (margin : BitXUncut.margin (u*v) ≤ tail.length)
      (paid : ∀ i,visitsCount visits i+debit (mark (u:=u) (v:=v) seed i J) ≤ capVisits (u*v) B ζ i)

theorem bounded_accepted (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (large : 4 ≤ u*v) (finish : Reduced (u*v)→History→Reader Bool) {bits tail : List Bool}
    (room : NumericPrivateExtractionCm.inputBits rh grh (u*v) (raw (u*v) B ζ) ≤ bits.length)
    (won : AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh (raw (u*v) B ζ) (u*v))
      (CofinalBoundedPrivatePlanCm.plan (u:=u) (v:=v) B ζ rh grh finish) bits=(true,tail)) :
    ∃ (seed : Reduced (u*v)) (afterShared : List Bool),
      NumericPrivateDrawCm.cursor rh grh (raw (u*v) B ζ) (u*v) bits=(some seed,afterShared) ∧
      BitXUncut.margin (u*v) ≤ afterShared.length ∧ Paid (u:=u) (v:=v) B ζ rh grh seed (finish seed) afterShared tail := by
  let cursor := NumericPrivateDrawCm.cursor rh grh (raw (u*v) B ζ) (u*v)
  obtain ⟨seed,afterShared,asked,shared,credited,bounds⟩ :=
    CofinalBoundedPrivateHitCm.extract (u:=u) (v:=v) B ζ rh grh cursor finish won
  have unguarded := CofinalBoundedPrivateHitCm.unguarded (u:=u) (v:=v) B ζ rh grh cursor finish won
  obtain ⟨nativeSeed,nativeAfter,picked,margin,history⟩ :=
    CofinalPrivateHistoryExtractionCm.plan_extract rh grh large finish room unguarded
  obtain ⟨sameSeed,sameAfter⟩ := Prod.mk.inj (shared.symm.trans picked)
  have same := Option.some.inj sameSeed
  subst nativeSeed
  subst nativeAfter
  refine ⟨seed,afterShared,shared,margin,?_⟩
  cases history with
  | completed visits after amount fixed trace read =>
    exact .completed visits after amount fixed trace read
      (completed_counts (u:=u) (v:=v) B ζ rh grh trace amount (finish seed) read credited bounds)
  | factor visits beforeFactor amount fixed trace J d drawn reply safe tailMargin =>
    exact .factor visits beforeFactor amount fixed trace J d drawn reply safe tailMargin
      (factor_counts (u:=u) (v:=v) B ζ rh grh trace amount (finish seed) J drawn reply safe credited bounds)

end CofinalPrivateQuotaHistoryJoinCm

#print axioms CofinalPrivateQuotaHistoryJoinCm.visited_endpoint
#print axioms CofinalPrivateQuotaHistoryJoinCm.bill_counts
#print axioms CofinalPrivateQuotaHistoryJoinCm.completed_counts
#print axioms CofinalPrivateQuotaHistoryJoinCm.factor_counts
#print axioms CofinalPrivateQuotaHistoryJoinCm.bounded_accepted
