module

public import MainSettledAccessorCm
public import RetimedMainNoiseSetupCm
public import Batteries.Tactic.OpenPrivate
import all MainSettledFieldCm
import all CompactSourcePlanCm
import all MainSettledReadCm
import all FreshSetupPhaseCm
import all MainSettledAccessorCm
import all CompactProbeArchiveCm

@[expose] public section

/-! Read the actual Main-width setup book into the same uniform
resident callback, retaining the coefficient law's exact field. -/
noncomputable section
namespace RetimedMainNoiseResidentCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (frame state tape)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR baseForm)
open NativeInitializedField (Proposal)
open NativeMixedLedger (FieldSlot)
open AcceptedFieldArchiveCm (accepted cells lapFee)
open MainSettledFieldCm (project_strong input packet fee program)
open CompactSourcePlanCm (Tape bank archivePort bookPort headerPort decode_valid)
open private scanBody acceptedBody from MainSettledFieldCm
open private readArchive archive_run pairLink from CompactSourcePlanCm
open private build_run from MainSettledReadCm
open private reverse_rows from FreshSetupPhaseCm

set_option autoImplicit false
set_option maxRecDepth 27500
set_option maxHeartbeats 3500000

def header (σ N n Q r : ℕ) (seed : T) :=
  ScanReader.buffer (RetimedMainNoiseSlotCm.header σ N n Q r seed) []

section Field
variable {N n m cap Q r : ℕ} {d : FieldSlot m → ℕ}
variable (P : ∀ i, Proposal N (d i)) (x : LateUniformProbeFamily.Tuple P)

theorem counted (σ : ℕ) (extra seed : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    {leaf : Accepted n} {rest : List (Accepted n)}
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length ≤ cap)
    (nonempty : accepted outs = leaf :: rest) :
    ∃ first, Strong n leaf first ∧
      Call program (input extra (header σ N n Q r seed) (MainSettledProbeCountCm.raw P x) (cells rows))
        (.pair (packet N n extra seed first (MainSettledProbeCountCm.countPacket
          (MainSettledProbeCountCm.raw P x) (MainSettledProbeCountCm.count P))) (.bit true))
        (fee rows.length cap (MainSettledProbeCountCm.count P)) := by
  obtain ⟨payload, picked, records⟩ := project_strong rowMatch size
  rw [nonempty] at picked records
  obtain ⟨first, restData, rfl, real, restRecords⟩ := records
  refine ⟨first, real, ?_⟩
  apply Call.body
  let data := input extra (header σ N n Q r seed) (MainSettledProbeCountCm.raw P x) (cells rows)
  let ρ := frame scanBody data .nil
  have a : Within .arg ρ data 2 := .arg
  have projected := picked.run Within.literal a.right.right.right
  let reply := T.pair (num (rest.length+1)) (.pair first restData)
  let env := frame acceptedBody reply ρ
  have replyArg : Within .arg env reply 2 := .arg
  have retained : Within T.outer.fst env data 4 := Within.outer.left
  have head := retained.right.left.right
  have probes := (MainSettledProbeCountCm.counted P x).run Within.literal retained.right.right.left
  have exposed := head.right.right.left.mk (head.right.right.right.left.mk
    (head.right.right.right.right.left.mk (replyArg.right.left.mk probes.left)))
  have printed := (retained.left.mk exposed).mk (Within.literal (y:=T.bit true))
  have close := replyArg.left.positive (Nat.succ_pos _) printed (a:=T.literal (.pair .nil (.bit false)))
  exact (Within.app .lam projected close).mono (by unfold fee; omega)

theorem read_run (σ : ℕ) (s : Store FreshSetupEntryCm.Tape Cell) (extra seed : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    {leaf : Accepted n} {rest : List (Accepted n)}
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length ≤ cap)
    (nonempty : AcceptedFieldArchiveCm.accepted outs = leaf :: rest)
    (archive : s archivePort = FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil))
    (headerOnTape : s headerPort = tape (header σ N n Q r seed))
    (book : s bookPort = tape (MainSettledProbeCountCm.raw P x)) :
    ∃ first, Strong n leaf first ∧
      let out := MainSettledFieldCm.packet N n extra seed first
        (MainSettledProbeCountCm.countPacket (MainSettledProbeCountCm.raw P x) (MainSettledProbeCountCm.count P))
      let input := MainSettledFieldCm.input extra (header σ N n Q r seed)
        (MainSettledProbeCountCm.raw P x) (AcceptedFieldArchiveCm.cells rows)
      MainSettledReadCm.block.Exec (bank s [] [] (tape extra) []) (bank s (tape out) [] [] [.bit true])
        (MainSettledReadCm.fee s extra (rows.map fun y => .pair y .nil) cap (MainSettledProbeCountCm.count P) out input) := by
  obtain ⟨first, real, counted⟩ :=
    counted (Q:=Q) (r:=r) P x σ extra seed rowMatch size nonempty
  refine ⟨first, real, ?_⟩
  have decodedRows := decode_valid (rows.map fun y => .pair y .nil)
  rw [←archive] at decodedRows
  have decoded := archive_run s (tape extra) _ decodedRows
  have physical := build_run s extra _ _ _ _ headerOnTape book (TreeIO.one counted)
  simpa only [MainSettledReadCm.block, MainSettledReadCm.fee, List.length_map] using decoded.seq physical

end Field

section UniformMain
open BitTape.Private.Entry (Setting)
open MainSettledSettingCm (options setting source discriminant)
open RetimedMainCallbackCm (Plan)
variable {N n k m Q r fields A D K B : ℕ} [NeZero N]
variable (P : FieldSlot m → Proposal N n) (x : LateUniformProbeFamily.Tuple P)

def settled (m : Store BitTape.Compact.Stack Cell) (a b : List Cell)
    (σ N n Q r : ℕ) (seed : T) (probeBits : List Bool) (rows : List T) : FreshSetupEntryCm.Tape → List Cell :=
  FreshSetupEntryCm.bank m
    (FreshSetupPhaseCm.output (RetimedMainNoiseSlotCm.header σ N n Q r seed)
      (ScanReader.state probeBits (MainSettledProbeCountCm.raw P x) false)
      (LiveSharedPoolCm.archiveRows rows [])) a b

abbrev block := MainSettledAccessorCm.block

theorem run (σ : ℕ) (c : Plan N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (global : Store BitTape.Compact.Stack Cell) (left right : List Cell)
    (probeBits : List Bool) {seed middle base : T} (rows : List T)
    {outs : List (Outcome N (Accepted n))} {bits tail : List Bool}
    {leaf : Accepted n} {rest : List (Accepted n)}
    (pool : RetimedMainNoisePoolCm.poolRun σ (baseForm N n) Q r fields bits = some (outs,tail))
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
        (bank (settled P x global left right σ N n Q r seed probeBits rows) [] []
          (tape (options k numeric)) [])
        (bank (settled P x global left right σ N n Q r seed probeBits rows) (tape a.key) [] [] [.bit true]) paid := by
  intro probes numeric a
  let installed := settled P x global left right σ N n Q r seed probeBits rows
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
  obtain ⟨eqQ, eqr, valid⟩ := RetimedMainNoisePoolCm.pool_rows pool leaf row
  have count := RetimedMainNoisePoolCm.length_eq pool
  have rowBound : rows.reverse.length ≤ fields := by
    rw [List.length_reverse, ←matched.length_eq, count]
  have archive : installed CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rows.reverse.map fun y => .pair y .nil) := by
    simp only [installed, settled, CompactSourcePlanCm.archivePort, FreshSetupEntryCm.bank,
      FreshSetupPhaseCm.output, FreshSetupPhaseCm.bank, FieldArchiveDecodeCm.archive,
      LiveSharedPoolCm.archiveRows, List.flatMap_map, List.append_nil]
    rfl
  obtain ⟨first, exact, materialized⟩ :=
    read_run (Q:=Q) (r:=r) P x σ installed (options k numeric) seed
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
  have same : BitYSetup.Field.Guard.F a.s = leaf.field := by
    change MainParentChildIncidences.tapeForm leaf.Q leaf.r (baseForm N n leaf.Q leaf.r)
      leaf.coefficients = leaf.field
    rw [eqQ,eqr]
    exact valid.coefficients.symm
  exact ⟨_,eqQ,eqr, same,
    MainSettledSettingCm.count_agrees P sameField,rfl, joined⟩

end UniformMain
end RetimedMainNoiseResidentCm

#print axioms RetimedMainNoiseResidentCm.run
