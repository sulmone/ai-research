/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateEarlyFactorCm
public import CofinalGroupedAndWideCm
public import Batteries.Tactic.OpenPrivate
import all CofinalGroupedAndWideCm
import all PrivateThenSetupCm
import all GroupedAuxAfterMainCm

@[expose] public section

/-! Carry a reached numerical private divisor through the actual Main,
grouped narrow and wide prelude. Each later setup branch stays idle. -/
noncomputable section
namespace CofinalPrivateEarlyPreludeCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open PrivateArrayQuotaMountCm (Query)
open NumericPrivateEarlyFactorCm (state model)
open PrivateThenSetupCm (privateLink)
open private idle from PrivateThenSetupCm

set_option maxRecDepth 33000
set_option maxHeartbeats 6100000

def privateBank (p : Store PrivateThenSetupCm.Private Cell) : Store PrivateThenSetupCm.Tape Cell :=
  PrivateThenSetupCm.bank p (fun _ => [])

def preludeBank (p : Store PrivateThenSetupCm.Tape Cell) : Store CofinalGroupedAndWideCm.Tape Cell :=
  CofinalGroupedAndWideCm.bank (GroupedAuxAfterMainCm.bank p)

def compactAt (i : Compact.Stack) : CofinalGroupedAndWideCm.Tape :=
  .inl (GroupedAuxAfterMainCm.mainPort (FreshAuxAfterMainCm.original i))

theorem private_stop (stage : Draw.Block PrivateThenSetupCm.Setup)
    (q : Query) (knobs probe rest : T) (I : Reduced q.N) (d : ℕ) (safe : BitXHeap.Safe q.N d)
    (kept : List TenScreenPrivateParityCm.Row) (j f : ℕ) {coins : List Bool} {work : ℕ}
    (entered : PlannedPrivateEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank (Compact.source q.N j f))
      (state q knobs probe rest I d kept (Compact.source q.N j f)) coins work) :
    let finished := privateBank (state q knobs probe rest I d kept (Compact.output q.N (some d)))
    (PrivateThenSetupCm.block stage).Exec (privateBank (OriginalScheduledPrivateCm.blank (Compact.source q.N j f)))
      finished coins (work + 1 + (ScheduledPrivateDivisorReturnCm.price q.N (Compact.bin j) (Compact.bin f)
        [] (model q I) d + 2 + 2)) ∧
    ∀ i, finished (FreshAuxAfterMainCm.original i) = Compact.output q.N (some d) i := by
  intro finished
  let current := privateBank (state q knobs probe rest I d kept (Compact.source q.N j f))
  have loaded := privateLink.drawRun entered
    (m := privateBank (OriginalScheduledPrivateCm.blank (Compact.source q.N j f))) (s := current)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) off <;> first | rfl | cases off)
  have actual := NumericPrivateEarlyFactorCm.publish idle q knobs probe rest I d safe kept
    (Compact.bin j) (Compact.bin f) []
  have published := privateLink.drawRun actual (m := current) (s := finished)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) off <;> first | rfl | cases off)
  have rejected : PrivateThenSetupCm.ready (peek current) = false := by
    change (!PrivateEarlyDispatchCm.found (peek (state q knobs probe rest I d kept (Compact.source q.N j f))) &&
      NumericPrivateEntryCm.completed (peek (state q knobs probe rest I d kept (Compact.source q.N j f)))) = false
    rw [NumericPrivateEarlyFactorCm.selected]
    rfl
  have bypass := Draw.Block.choose_no (P := PrivateThenSetupCm.opening stage)
    (cond := PrivateThenSetupCm.ready) rejected published
  exact ⟨by simpa only [PrivateThenSetupCm.block,PrivateThenSetupCm.front,PrivateThenSetupCm.failed,
    List.append_nil] using loaded.seq bypass, fun _ => rfl⟩

theorem grouped_not_admitted {N d : ℕ} {m : Store PrivateThenSetupCm.Tape Cell}
    (canonical : ∀ i, m (FreshAuxAfterMainCm.original i) = Compact.output N (some d) i) :
    GroupedAuxAfterMainCm.admitted (peek (GroupedAuxAfterMainCm.bank m)) = false := by
  change ((m FreshAuxAfterMainCm.saved).head?.isSome &&
    (m (FreshAuxAfterMainCm.original .f)).head?.isSome &&
    !((m (FreshAuxAfterMainCm.original .flag)).head? == some (.bit true))) = false
  rw [canonical .f,canonical .flag]
  cases (m FreshAuxAfterMainCm.saved).head? <;> rfl

section Grouped
open GroupedAuxAfterMainCm (aux)
open GroupedAuxAfterMainCm (front)
open private stopped from GroupedAuxAfterMainCm

theorem grouped_stop (stage : Draw.Block PrivateThenSetupCm.Setup) {N d : ℕ}
    {initial final : Store PrivateThenSetupCm.Tape Cell} {coins : List Bool} {work : ℕ}
    (first : (PrivateThenSetupCm.block stage).Exec initial final coins work)
    (canonical : ∀ i, final (FreshAuxAfterMainCm.original i) = Compact.output N (some d) i) :
    (GroupedAuxAfterMainCm.block stage).Exec (GroupedAuxAfterMainCm.bank initial)
      (GroupedAuxAfterMainCm.bank final) coins (work + 1 + (1 + 2)) := by
  have launched := front.drawRun first (m := GroupedAuxAfterMainCm.bank initial) (s := GroupedAuxAfterMainCm.bank final)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((i | _) | _) off
      · cases off.symm.trans (front.forward i (GroupedAuxAfterMainCm.mainPort i) rfl)
      · rfl
      · rfl)
  let out := GroupedAuxAfterMainCm.bank final
  have stay : stopped.Exec out out [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have selected := Draw.Block.choose_no (P := aux.drawSub CofinalGroupedAuxCm.block)
    (cond := GroupedAuxAfterMainCm.admitted) (grouped_not_admitted canonical) stay
  simpa only [GroupedAuxAfterMainCm.block,List.append_nil] using launched.seq selected

end Grouped

section Wide
open CofinalGroupedAndWideCm (wide)
open CofinalGroupedAndWideCm (oldLink)
open private stopped from CofinalGroupedAndWideCm

theorem wide_stop (stage : Draw.Block PrivateThenSetupCm.Setup) {N d : ℕ}
    {initial final : Store PrivateThenSetupCm.Tape Cell} {coins : List Bool} {work : ℕ}
    (first : (PrivateThenSetupCm.block stage).Exec initial final coins work)
    (canonical : ∀ i, final (FreshAuxAfterMainCm.original i) = Compact.output N (some d) i) :
    (CofinalGroupedAndWideCm.block stage).Exec (preludeBank initial) (preludeBank final)
      coins ((work + 1 + (1 + 2)) + 1 + (1 + 2)) ∧
    CofinalGroupedAndWideCm.admitted (peek (preludeBank final)) = false ∧
    ∀ i, preludeBank final (compactAt i) = Compact.output N (some d) i := by
  have grouped := grouped_stop stage first canonical
  have mounted := oldLink.drawRun grouped (m := preludeBank initial) (s := preludeBank final)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i | _) off
      · cases off.symm.trans (oldLink.forward i (.inl i) rfl)
      · rfl)
  let out := preludeBank final
  have halted : CofinalGroupedAndWideCm.admitted (peek out) = false := grouped_not_admitted canonical
  have stay : stopped.Exec out out [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have selected := Draw.Block.choose_no (P := wide.drawSub CofinalWideSetupCm.block)
    (cond := CofinalGroupedAndWideCm.admitted) halted stay
  exact ⟨by simpa only [CofinalGroupedAndWideCm.block,List.append_nil] using mounted.seq selected,
    halted,canonical⟩

end Wide

/-- Start with the literal scheduled input and retain precisely the source
bits left by the numerical factor draw. -/
theorem reached (stage : Draw.Block PrivateThenSetupCm.Setup)
    (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd q.N)
    (installed : BitYSlotControl.Installed)
    (I J : Reduced q.N) (vs : List (ScheduledPrivateTraceCm.Visit I))
    (room : vs.length < PrivateArrayQuotaMountCm.raw q)
    (fixed : ∀ v ∈ vs, v.remaining = 0 ∧ v.launched = 0 ∧ v.counts = MainPrivateScreenScan.zeroCounts)
    (d : ℕ) (hit : BitTape.Private.Endpoint.result I J = .factor d) (safe : BitXHeap.Safe q.N d)
    {bits afterShared beforeFactor tail : List Bool}
    (margin : BitXUncut.margin q.N ≤ afterShared.length)
    (sample : NumericPrivateDrawCm.cursor rh grh (PrivateArrayQuotaMountCm.raw q) q.N bits = (some I, afterShared))
    (trace : NumericFullPrivateTraceCm.Trace rh grh (PrivateArrayQuotaMountCm.raw q) I
      PrivatePlanInputCm.caps vs afterShared beforeFactor)
    (lastMargin : BitXUncut.margin q.N ≤ tail.length)
    (lastDraw : NumericPrivateDrawCm.cursor rh grh (PrivateArrayQuotaMountCm.raw q) q.N beforeFactor =
      (some J, tail)) :
    let plan := PlannedPrivateEntryCm.plan q knobs probe rest
    let j := BitYBatch.pack (EnumeratedScheduleCm.index plan padding) limit
    let initial := preludeBank (privateBank (OriginalScheduledPrivateCm.blank (Compact.source q.N j cutoff)))
    let finished := preludeBank (privateBank
      (state q knobs probe rest I d (NumericFullPrivateTraceCm.rows vs) (Compact.output q.N (some d))))
    ∃ used work, bits = used ++ tail ∧ (CofinalGroupedAndWideCm.block stage).Exec initial finished used work ∧
      CofinalGroupedAndWideCm.admitted (peek finished) = false ∧
      ∀ i, finished (compactAt i) = Compact.output q.N (some d) i := by
  intro plan j initial finished
  obtain ⟨used,_,suffix,entered⟩ := NumericPrivateEarlyFactorCm.planned q knobs probe rest padding limit cutoff
    rh grh odd installed I J vs room fixed d hit margin sample trace lastMargin lastDraw
  obtain ⟨privateRun,output⟩ := private_stop stage q knobs probe rest I d safe
    (NumericFullPrivateTraceCm.rows vs) j cutoff entered
  obtain ⟨ran,halted,result⟩ := wide_stop stage privateRun output
  exact ⟨used,_,suffix,ran,halted,result⟩

end CofinalPrivateEarlyPreludeCm

#print axioms CofinalPrivateEarlyPreludeCm.private_stop
#print axioms CofinalPrivateEarlyPreludeCm.wide_stop
#print axioms CofinalPrivateEarlyPreludeCm.reached
