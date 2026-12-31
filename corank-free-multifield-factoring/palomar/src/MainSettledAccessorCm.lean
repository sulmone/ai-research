module

public import MainSettledReadCm
public import MainResidentDispatchCm
public import Batteries.Tactic.OpenPrivate
public import CompactSourcePlanCm
import all CompactSourcePlanCm
public import FreshSetupPhaseCm
import all FreshSetupPhaseCm
import all MainSettledReadCm
import all MainSettledSettingCm

public section

/-! Mount the fixed Main accessor directly on the completed physical
setup. The opening address, coefficient field and probe vector all
come from the same archived Main occurrence. -/
noncomputable section
namespace MainSettledAccessorCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (state tape)
open BitTape.Private.Entry (Setting)
open BitYSetup.Field (Strong OutcomeR baseForm)
open RoughInitializedSetupPacket (Accepted)
open MainInternalChildLoop (Outcome)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open CompactSourcePlanCm (Tape bank)
open MainSettledSettingCm (options setting source discriminant)
open RetimedMainCallbackCm (Plan)
open private pairLink from CompactSourcePlanCm
open private reverse_rows from FreshSetupPhaseCm

set_option autoImplicit false
set_option maxRecDepth 27500
set_option maxHeartbeats 3500000

variable {N n k m Q r fields A D K B : ℕ} [NeZero N]
variable (P : FieldSlot m → Proposal N n) (x : LateUniformProbeFamily.Tuple P)

@[expose] def settled (m : Store BitTape.Compact.Stack Cell) (a b : List Cell)
    (N n Q r : ℕ) (seed : T) (probeBits : List Bool) (rows : List T) : FreshSetupEntryCm.Tape → List Cell :=
  FreshSetupEntryCm.bank m
    (FreshSetupPhaseCm.output (SharedSlotTapeCm.header N n Q r seed)
      (ScanReader.state probeBits (MainSettledProbeCountCm.raw P x) false)
      (LiveSharedPoolCm.archiveRows rows [])) a b

def block := MainSettledReadCm.block.seq (pairLink.subcall MainSettledSettingCm.block)

theorem run (c : Plan N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (global : Store BitTape.Compact.Stack Cell) (left right : List Cell)
    (probeBits : List Bool) {seed middle base : T} (rows : List T)
    {outs : List (Outcome N (Accepted n))} {bits tail : List Bool}
    {leaf : Accepted n} {rest : List (Accepted n)}
    (pool : SharedRootDrawCm.poolRun (baseForm N n) Q r fields bits = some (outs,tail))
    (matched : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (head : AcceptedFieldArchiveCm.accepted outs.reverse = leaf :: rest)
    (sameField : leaf.field = (P none).form)
    (basisQ : Call seed (num Q) middle A) (basisR : Call middle (num r) base D)
    (basis : ∀ i, Call base (num i.val) (integer (baseForm N n leaf.Q leaf.r i)) K)
    (coeffBits : ∀ i, (BitYSetup.Field.Guard.read leaf.coefficients i).natAbs.size ≤ B)
    (fieldBits : ∀ i, (leaf.field i).natAbs.size ≤ B)
    (fieldPrice : BitYProbeCount.access (n+3)+20 ≤ K) :
    let probes := MainSettledProbeCountCm.countPacket (MainSettledProbeCountCm.raw P x)
      (MainSettledProbeCountCm.count P)
    let numeric := MainResidentDispatchCm.numerals c
    let a : Setting k N := setting rh grh (source N leaf base K B basis coeffBits)
      (discriminant N leaf) numeric probes
    ∃ paid,
      a.s.Q=Q ∧ a.s.r=r ∧ BitYSetup.Field.Guard.F a.s = leaf.field ∧
      (BitIntegerProbeCursor.numbers N n leaf.field (LateUniformProbeFamily.width N)).count =
        MainSettledProbeCountCm.count P ∧
      MainResidentDispatchCm.Bound c a probes ∧
      block.Exec
        (bank (settled P x global left right N n Q r seed probeBits rows) [] []
          (tape (options k numeric)) [])
        (bank (settled P x global left right N n Q r seed probeBits rows) (tape a.key) [] [] [.bit true]) paid := by
  intro probes numeric a
  let installed := settled P x global left right N n Q r seed probeBits rows
  have member : leaf ∈ AcceptedFieldArchiveCm.accepted outs.reverse := by rw [head]; exact List.mem_cons_self
  obtain ⟨out, seen, selected⟩ := List.mem_filterMap.mp member
  have row : Outcome.row leaf ∈ outs := by
    cases out with
    | failed => cases selected
    | factor e good => cases selected
    | row w =>
      have same : w=leaf := Option.some.inj selected
      subst w
      exact List.mem_reverse.mp seen
  obtain ⟨eqQ, eqr, valid⟩ := SharedRootDrawCm.pool_rows pool leaf row
  have count := (SharedRootDrawCm.pool_consumed pool).2
  have rowBound : rows.reverse.length ≤ fields := by
    rw [List.length_reverse, ←matched.length_eq, count]
  have archive : installed CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rows.reverse.map fun y => .pair y .nil) := by
    simp only [installed, settled, CompactSourcePlanCm.archivePort, FreshSetupEntryCm.bank,
      FreshSetupPhaseCm.output, FreshSetupPhaseCm.bank, FieldArchiveDecodeCm.archive,
      LiveSharedPoolCm.archiveRows, List.flatMap_map, List.append_nil]
    rfl
  obtain ⟨first, exact, materialized⟩ :=
    MainSettledReadCm.run (Q:=Q) (r:=r) P x installed (options k numeric) seed
      (reverse_rows matched) rowBound head archive rfl rfl
  have Qread : Call seed (num leaf.Q) middle A := by rw [eqQ]; exact basisQ
  have Rread : Call middle (num leaf.r) base D := by rw [eqr]; exact basisR
  have call := MainSettledSettingCm.counted (k:=k) rh grh numeric probes exact Qread Rread
    basis coeffBits fieldBits fieldPrice
  have readPacket := pairLink.subrun (TreeIO.one call)
    (m := bank installed (tape (MainSettledSettingCm.readerInput N n k seed first probes numeric))
      [] [] [.bit true])
    (s := bank installed (tape a.key) [] [] [.bit true])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  have joined := materialized.seq readPacket
  exact ⟨_,eqQ,eqr, MainSettledSettingCm.reached_form pool member basis coeffBits,
    MainSettledSettingCm.count_agrees P sameField,rfl, joined⟩

end MainSettledAccessorCm

#print axioms MainSettledAccessorCm.run
