/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalLiveFieldFamilyCm
public import CofinalMeasuredMixedInputsCm
public import CofinalCRTContextMountCm
public import CofinalWinningRecoveryBootCm
public import CofinalWinningMeasuredBootCm
public import TreeTapePairCm
public import BitTapeSweep
import all BitTapeSweep

public section

/-! Join the measured mixed family with the actual public archive and
ordinal controls, and install it on the raw recovery layout. -/
noncomputable section
namespace CofinalWinningMixedCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (state tape)
open ExpandedRadixRecoveryCm (injection)
open CofinalWinningDriverCm (Tape)
open CofinalLiveFieldFamilyCm (Kind Family)
open CofinalPostNarrowArchiveCm (Resident)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9800000
set_option synthInstance.maxSize 180000

abbrev Remainder := Resident ⊕ (Unit ⊕ (Once.Port ⊕ Pair.Port))
abbrev Scratch := (Kind × Family) ⊕ Remainder
abbrev Full := Tape ⊕ Scratch

local instance : Fintype MixedExpandedResidentMountCm.Extra :=
  ⟨{.counts, .archive, .ordinals, .temp}, by intro i; cases i <;> simp⟩
local instance : DecidableEq Full := Classical.decEq _

@[expose] def familyAt (k : Kind) (p : Family) : Full := .inr (.inl (k, p))
@[expose] def residentAt (p : Resident) : Full := .inr (.inr (.inl p))
@[expose] def packetAt : Full := .inr (.inr (.inr (.inl ())))
@[expose] def pairAt (p : Once.Port) : Full := .inr (.inr (.inr (.inr (.inl p))))
@[expose] def callAt : Pair.Port → Full
  | .x => packetAt
  | p => .inr (.inr (.inr (.inr (.inr p))))

private def livePort (k : Kind) : CofinalLiveFieldFamilyCm.Port → Full
  | .inl p => .inl p
  | .inr p => familyAt k p
private def liveLink (k : Kind) := injection (livePort k) (by
  rintro (i | i) (j | j) eq
  · exact congrArg Sum.inl (Sum.inl.inj eq)
  · cases eq
  · cases eq
  · exact congrArg Sum.inr (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj eq))))

@[expose] def joinedPort : CofinalPostNarrowArchiveCm.Joined → Full
  | .inl p => .inl p
  | .inr p => residentAt p
private def joined := injection joinedPort (by
  rintro (i | i) (j | j) eq
  · exact congrArg Sum.inl (Sum.inl.inj eq)
  · cases eq
  · cases eq
  · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq))))

private def contextPort : CofinalCRTContextMountCm.Tape → Full
  | .inl i => joinedPort i
  | .inr () => packetAt
private def contextLink := injection contextPort (by
  rintro ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) eq <;> cases eq <;> rfl)
private def bootPort : CofinalWinningRecoveryBootCm.Port → Full
  | .inl i => .inl i
  | .inr () => packetAt
private def bootLink := injection bootPort (by
  rintro (i | ⟨⟩) (j | ⟨⟩) eq <;> cases eq <;> rfl)
private def pairLink := injection pairAt
  (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))))
private def callLink := injection callAt (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def residentLink := injection residentAt (fun _ _ eq => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq)))

private def compileFamily (k : Kind) := (liveLink k).subcall (CofinalLiveFieldFamilyCm.block k)
def archive := joined.subcall CofinalPostNarrowArchiveCm.block
def books := joined.subcall CofinalPostNarrowProbeBooksCm.block
def joinPair := pairLink.subcall TreeTapePairCm.block
private def cloneBooks := Block.copy (residentAt (.inl .x)) (pairAt .out) (by nofun)
private def pushFamily (k : Kind) := Block.copy (familyAt k CofinalLiveFieldFamilyCm.descriptor) (pairAt .x) (by nofun)
def addFamily (k : Kind) := (pushFamily k).seq joinPair
private def bring := Block.move (pairAt .out) packetAt (by nofun)
@[expose] def arm := Order.Control.one (fun (_ : View Full Cell) p => if p = callAt .second then .push (.bit true) else .stay)
def measure := callLink.subcall CofinalMeasuredMixedInputsCm.block
def contexts := contextLink.subcall CofinalCRTContextMountCm.block
def recoveryBoot := bootLink.subcall CofinalWinningMeasuredBootCm.block
private def clearPacket := Block.clear packetAt

private def copyCursor := Block.copy (.inl CofinalWidePortsMountCm.mainCursor : Full) (pairAt .x) (by nofun)
private def copyStamp := Block.copy (.inl CofinalWidePortsMountCm.stampAt : Full) (pairAt .out) (by nofun)
@[expose] def ordinalProgram : T := .pair
  ((T.arg.fst.snd.fst.fst.mk T.arg.snd.snd).mk (.literal (.bit false))) .nil
private def formatOrdinals := callLink.subcall (TreeIO.body ordinalProgram)
private def sendOrdinals := Block.move packetAt (residentAt (.inr .ordinals)) (by nofun)
def bindParity := residentLink.subcall MixedExpandedResidentMountCm.block
@[expose] def sendParity := Block.move (residentAt (.inl .x)) (.inl CofinalPostNarrowRulesCm.mixedAt) (by nofun)

def fieldFamilies := ((compileFamily .main).seq (compileFamily .wide)).seq (compileFamily .narrow)
def familyInputs := (((cloneBooks.seq (addFamily .narrow)).seq (addFamily .wide)).seq (addFamily .main)).seq bring
def fieldContexts := ((familyInputs.seq arm).seq measure).seq ((contexts.seq recoveryBoot).seq clearPacket)
def ordinals := (((((copyCursor.seq copyStamp).seq joinPair).seq bring).seq arm).seq formatOrdinals).seq sendOrdinals

def install := (((((fieldFamilies.seq archive).seq books).seq fieldContexts).seq ordinals).seq bindParity).seq sendParity

private def keep : Full → Bool
  | .inl _ => true
  | .inr _ => false

def block : Block Tape := BitTape.Mod.Mount.hide (install.seq (Sweep.program keep))

@[expose] def store (m : Store Tape Cell) (fields : Kind → Store Family Cell) (rest : Store Remainder Cell) : Store Full Cell :=
  Sum.elim m (Sum.elim (fun p => fields p.1 p.2) rest)

@[expose] def empty : Store Family Cell := fun _ => []

private theorem lift_family (m : Store Tape Cell) (fields next : Kind → Store Family Cell)
    (rest : Store Remainder Cell) (k : Kind) {work : ℕ}
    (ran : (CofinalLiveFieldFamilyCm.block k).Exec (Block.fill Family m)
      (CofinalLiveFieldFamilyCm.bank m (next k)) work)
    (blank : ∀ p, fields k p = [])
    (same : ∀ j, j ≠ k → fields j = next j) :
    (compileFamily k).Exec (store m fields rest) (store m next rest) work := by
  exact (liveLink k).subrun ran
    (by rintro (p | p); rfl; exact (blank p).symm)
    (by rintro (p | p) <;> rfl) (by
      rintro (p | (⟨j, i⟩ | p)) off
      · rfl
      · by_cases h : j = k
        · subst j
          cases (off.symm.trans ((liveLink k).forward (.inr i) (familyAt k i) rfl))
        · exact congrFun (same j h) i
      · rfl)

theorem savedHeader_eq_retimedHeader (N degree Q r : ℕ) (seed : T) :
    CompactSourceArchivePlanCm.savedHeader N degree Q r seed =
      RetimedMainNoiseResidentCm.header (AuxiliaryPrintedScales.noise N) N degree Q r seed := by rfl

structure FieldTrace (N : ℕ) (m : Store Tape Cell) (k : Kind) where
  degree : ℕ
  Q : ℕ
  r : ℕ
  cap : ℕ
  seed : T
  outs : List (Outcome N (Accepted degree))
  rows : List T
  typed : List.Forall₂ (OutcomeR N (Strong degree)) outs rows
  fit : rows.length ≤ cap
  header : ∃ sigma : ℕ, m (CofinalLiveFieldFamilyCm.source k CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header sigma N degree Q r seed)
  archive : m (CofinalLiveFieldFamilyCm.source k CompactSourcePlanCm.archivePort) =
    FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil)

@[expose] def FieldTrace.ready {N : ℕ} {m : Store Tape Cell} {k : Kind} (t : FieldTrace N m k) (payload : T) : Store Family Cell :=
  CompactSourcePlanCm.bank (CofinalLiveFieldFamilyCm.setup m k)
    (tape (ResidentAcceptedFamilyCm.output N t.degree payload t.seed)) [] [] [.bit true]

@[expose] def FieldTrace.AcceptedRows {N : ℕ} {m : Store Tape Cell} {k : Kind} (t : FieldTrace N m k) (payload : T) : Prop :=
  RL (BitYSetup.PricedRow t.degree (BitYProbeCount.access (t.degree + 3) + 20))
    (AcceptedFieldArchiveCm.accepted t.outs) payload

theorem families_reached {N : ℕ} (m : Store Tape Cell) (rest : Store Remainder Cell)
    (ma : FieldTrace N m .main) (wi : FieldTrace N m .wide) (na : FieldTrace N m .narrow) :
    ∃ a b c work, ma.AcceptedRows a ∧ wi.AcceptedRows b ∧ na.AcceptedRows c ∧
      fieldFamilies.Exec (store m (fun _ => empty) rest)
        (store m (fun | .main => ma.ready a | .wide => wi.ready b | .narrow => na.ready c) rest) work := by
  obtain ⟨σm, hm⟩ := ma.header
  obtain ⟨σw, hw⟩ := wi.header
  obtain ⟨σn, hn⟩ := na.header
  obtain ⟨a, _, aRows, aRun⟩ := CofinalLiveFieldFamilyCm.reached_sigma m .main σm ma.Q ma.r ma.cap ma.seed
    ma.typed ma.fit ma.archive hm
  obtain ⟨b, _, bRows, bRun⟩ := CofinalLiveFieldFamilyCm.reached_sigma m .wide σw wi.Q wi.r wi.cap wi.seed
    wi.typed wi.fit wi.archive hw
  obtain ⟨c, _, cRows, cRun⟩ := CofinalLiveFieldFamilyCm.reached_sigma m .narrow σn na.Q na.r na.cap na.seed
    na.typed na.fit na.archive hn
  let first : Kind → Store Family Cell := fun | .main => ma.ready a | _ => empty
  let second : Kind → Store Family Cell := fun | .main => ma.ready a | .wide => wi.ready b | _ => empty
  let final : Kind → Store Family Cell := fun | .main => ma.ready a | .wide => wi.ready b | .narrow => na.ready c
  have firstRun := lift_family m (fun _ => empty) first rest .main aRun (fun _ => rfl)
    (by intro j apart; cases j <;> first | rfl | exact (apart rfl).elim)
  have secondRun := lift_family m first second rest .wide bRun (fun _ => rfl)
    (by intro j apart; cases j <;> first | rfl | exact (apart rfl).elim)
  have finalRun := lift_family m second final rest .narrow cRun (fun _ => rfl)
    (by intro j apart; cases j <;> first | rfl | exact (apart rfl).elim)
  exact ⟨a, b, c, _, aRows, bRows, cRows, (firstRun.seq secondRun).seq finalRun⟩

theorem ordinal_call (N lo hi count high : ℕ) (key : T) :
    Call ordinalProgram (.pair (CappedPrivateDescendantWalkCm.context N lo hi key count)
      (.pair (num 1) (num high))) (.pair (.pair (num count) (num high)) (.bit false)) 13 := by
  apply Call.body
  exact ((Within.arg.left.right.left.left.mk Within.arg.right.right).mk Within.literal).mono (by decide)

/-- The fixed mixed assembler preserves every public output tape. Its
local work bank is erased after its installed contexts become live. -/
theorem reached {m next : Store Tape Cell} {work room : ℕ} {out : Store Full Cell}
    (native : install.Exec (Block.fill Scratch m) out work)
    (publicStore : ∀ i, out (.inl i) = next i) (bound : ∀ i, (out (.inr i)).length ≤ room) :
    block.Exec m next (work + 1 + (room + 1)) := by
  have clear := Sweep.exec keep out room (by
    rintro (i | i) off
    · cases off
    · exact bound i)
  have same : Sweep.retain keep out = Block.fill Scratch next := by
    funext i
    cases i with
    | inl i => exact publicStore i
    | inr i => rfl
  rw [same] at clear
  exact BitTape.Mod.Mount.hide_exec (native.seq clear)

end CofinalWinningMixedCm

#print axioms CofinalWinningMixedCm.savedHeader_eq_retimedHeader
#print axioms CofinalWinningMixedCm.families_reached
#print axioms CofinalWinningMixedCm.ordinal_call
#print axioms CofinalWinningMixedCm.reached
