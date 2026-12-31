/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMixedInstallBuffersCm
public import Batteries.Tactic.OpenPrivate
public import CofinalWinningMixedCm
import all CofinalWinningMixedCm

public section

/-! Exact pair-call, port projection and ordinal receipts for the
unchanged mixed initializer. -/
noncomputable section
namespace CofinalMixedInstallJunctionsCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (state tape)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off sub injection_off)
open CofinalWinningMixedCm (Full packetAt residentAt ordinals)
open CofinalMixedInstallBuffersCm (write at_write away copy move moved pair_exec pairResult)
open CofinalWinningMixedCm (ordinalProgram)
open CofinalWinningMixedCm (pairAt callAt arm recoveryBoot joinPair)
open private callLink contextLink contextPort clearPacket bootPort bootLink copyCursor copyStamp formatOrdinals sendOrdinals residentLink bring from CofinalWinningMixedCm
open CofinalWinningMixedCm (measure contexts bindParity sendParity)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9500000
set_option synthInstance.maxSize 174000

local instance : DecidableEq Full := Classical.decEq _

local instance : Fintype MixedExpandedResidentMountCm.Extra :=
  ⟨{.counts, .archive, .ordinals, .temp}, by rintro (_ | _ | _ | _) <;> simp⟩

local instance : Fintype CofinalPostNarrowArchiveCm.Joined :=
  Fintype.ofEquiv (CofinalWinningDriverCm.Tape ⊕ CofinalPostNarrowArchiveCm.Resident)
    { toFun := fun | .inl a => .inl a | .inr b => .inr b
      invFun := fun | .inl a => .inl a | .inr b => .inr b
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }

local instance : Fintype CofinalCRTContextMountCm.Tape :=
  Fintype.ofEquiv (CofinalPostNarrowArchiveCm.Joined ⊕ Unit)
    { toFun := fun | .inl a => .inl a | .inr b => .inr b
      invFun := fun | .inl a => .inl a | .inr b => .inr b
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }

@[expose] def callView (m : Store Full Cell) : Store Pair.Port Cell := fun p=>m (callAt p)
def callOut (m : Store Full Cell) (p : Store Pair.Port Cell) : Store Full Cell := overlay callLink m p

theorem call_exact (m : Store Full Cell) (p : Store Pair.Port Cell) (i : Pair.Port) :
    callView (callOut m p) i=p i := overlay_at callLink m p (i:=i) rfl

theorem call_aside (m : Store Full Cell) (p : Store Pair.Port Cell) (q : Full) (apart : ∀ i,callAt i≠q) :
    callOut m p q=m q := overlay_off callLink m p (injection_off _ _ apart)

theorem measure_reached {n : ℕ} {xs : List (RoughInitializedSetupPacket.Accepted n)} {rowTree : T}
    (m : Store Full Cell) (N n₀ : ℕ) (r₀ init₀ init : T)
    (actual : RL (BitYSetup.PricedRow n (BitYProbeCount.access (n+3)+20)) xs rowTree) (b main wide narrow : T)
    (ready : callView m=state (CofinalMeasuredMixedInputsCm.input
      (ResidentAcceptedFamilyCm.output N n₀ r₀ init₀) b
      (ResidentAcceptedFamilyCm.output N n rowTree init) main wide narrow) true) :
    let f := CofinalCRTResidentContextsCm.family (ResidentAcceptedFamilyCm.output N n₀ r₀ init₀) b
      (ResidentAcceptedFamilyCm.output N n rowTree init) main wide narrow
    let packet := CofinalCRTResidentContextsCm.output N N.size (xs.length+1) f
    ∃ work,measure.Exec m (callOut m (state packet false)) work := by
  intro f packet
  have measured := CofinalMeasuredMixedInputsCm.reached N n₀ r₀ init₀ init actual b main wide narrow
  exact ⟨_,sub callLink callAt (fun _=>rfl) (m:=m) measured (fun p=>congrFun ready.symm p)⟩

@[expose] def armed (m : Store Full Cell) := write m (callAt .second) [Cell.bit true]

theorem marked (m : Store Full Cell) (blank : m (callAt .second)=[]) : arm.Exec m (armed m) 1 := by
  apply Order.Control.exec
  intro p
  by_cases atFlag : p=callAt .second
  · subst p
    simp [armed,write,Cmd.act,blank]
  · simp [armed,write,Cmd.act,atFlag]

theorem when_marked (m : Store Full Cell) (x : T) (ready : callView m=state x false) :
    callView (armed m)=state x true := by
  funext p
  cases p
  · exact (away m _ _ _ (by nofun)).trans (congrFun ready .x)
  · exact (away m _ _ _ (by nofun)).trans (congrFun ready .arg)
  · exact (away m _ _ _ (by nofun)).trans (congrFun ready .first)
  · exact at_write m _ _

def contextView (m : Store Full Cell) : Store CofinalCRTContextMountCm.Tape Cell := fun p=>m (contextPort p)
def contextOut (m : Store Full Cell) (target : Store CofinalCRTContextMountCm.Tape Cell) := overlay contextLink m target

theorem context_exact (m : Store Full Cell) (target : Store CofinalCRTContextMountCm.Tape Cell) (i : CofinalCRTContextMountCm.Tape) :
    contextView (contextOut m target) i=target i := overlay_at contextLink m target (i:=i) rfl

theorem contexts_reached (m : Store Full Cell) (packet : T)
    (stored : m packetAt=tape packet)
    (recipeFree : contextView m (.inl CofinalCRTContextMountCm.recipe)=[])
    (rationalFree : contextView m (.inl CofinalCRTContextMountCm.rational)=[])
    (countsFree : contextView m (.inl CofinalCRTContextMountCm.counts)=[]) :
    let base := fun p : CofinalPostNarrowArchiveCm.Joined=>contextView m (.inl p)
    let out := CofinalCRTContextMountCm.bank (CofinalCRTContextMountCm.installed base packet) (tape packet)
    ∃ work,contexts.Exec m (contextOut m out) work := by
  intro base out
  obtain ⟨w, compiled⟩ := CofinalCRTContextMountCm.reached base packet recipeFree rationalFree countsFree
  refine ⟨w, sub contextLink contextPort (fun _=>rfl) (m:=m) compiled ?_⟩
  intro i
  cases i with
  | inl p => rfl
  | inr p => exact stored.symm

def bootView (m : Store Full Cell) : Store CofinalWinningRecoveryBootCm.Port Cell := fun p=>m (bootPort p)
def bootOut (m : Store Full Cell) (out : Store CofinalWinningRecoveryBootCm.Port Cell) := overlay bootLink m out

theorem boot_reached (m : Store Full Cell) (out : Store CofinalWinningRecoveryBootCm.Port Cell) (work : ℕ)
    (ran : CofinalWinningMeasuredBootCm.block.Exec (bootView m) out work) :
    recoveryBoot.Exec m (bootOut m out) work :=
  sub bootLink bootPort (fun _=>rfl) (m:=m) ran (fun _=>rfl)

@[expose] def ordinalInput (m : Store Full Cell) (cursor stamp : T) :=
  moved (pairResult (write (write m (pairAt .x) (tape cursor)) (pairAt .out) (tape stamp)) (.pair cursor stamp))
    (pairAt .out) packetAt (tape (.pair cursor stamp))

def ordinalResult (m : Store Full Cell) (cursor stamp : T) (base high : ℕ) : Store Full Cell :=
  moved (callOut (armed (ordinalInput m cursor stamp)) (state (.pair (num base) (num high)) false))
    packetAt (residentAt (.inr .ordinals)) (tape (.pair (num base) (num high)))

theorem ordinal_call (N lo hi base high : ℕ) (key : T) :
    Call ordinalProgram (.pair (CappedPrivateDescendantWalkCm.context N lo hi key base)
      (.pair (num 1) (num high))) (.pair (.pair (num base) (num high)) (.bit false)) 13 := by
  apply Call.body
  exact (Within.arg.left.right.left.left.mk Within.arg.right.right).mk Within.literal

theorem ordinals_reached (m : Store Full Cell) (N lo hi base high : ℕ) (key : T)
    (readCursor : m (.inl CofinalWidePortsMountCm.mainCursor)=tape (CappedPrivateDescendantWalkCm.context N lo hi key base))
    (readStamp : m (.inl CofinalWidePortsMountCm.stampAt)=tape (.pair (num 1) (num high)))
    (left : m (pairAt .x)=[]) (right : m (pairAt .out)=[]) (packet : m packetAt=[])
    (arg : m (callAt .arg)=[]) (first : m (callAt .first)=[]) (flag : m (callAt .second)=[])
    (free : m (residentAt (.inr .ordinals))=[]) :
    let cursor := CappedPrivateDescendantWalkCm.context N lo hi key base
    let stamp := T.pair (num 1) (num high)
    ∃ work,ordinals.Exec m (ordinalResult m cursor stamp base high) work := by
  intro cursor stamp
  let a := write m (pairAt .x) (tape cursor)
  let b := write a (pairAt .out) (tape stamp)
  let c := pairResult b (.pair cursor stamp)
  let d := ordinalInput m cursor stamp
  let data := T.pair (num base) (num high)
  have ac := copy (p:=.inl CofinalWidePortsMountCm.mainCursor) (q:=pairAt .x) (by nofun) readCursor left
  have bc := copy (p:=.inl CofinalWidePortsMountCm.stampAt) (q:=pairAt .out) (by nofun)
    ((away m (pairAt .x) (.inl CofinalWidePortsMountCm.stampAt) (tape cursor) (by nofun)).trans readStamp)
    ((away m (pairAt .x) (pairAt .out) (tape cursor) (by nofun)).trans right)
  have cc := pair_exec b cursor stamp ((away a _ _ _ (by nofun)).trans (at_write m _ _)) (at_write a _ _)
  have other (p : Full) (pL : p≠pairAt .x) (pR : p≠pairAt .out) : c p=m p := by
    exact (away _ _ _ _ pR).trans ((away _ _ _ _ pL).trans ((away _ _ _ _ pR).trans (away _ _ _ _ pL)))
  have dc := move (p:=pairAt .out) (q:=packetAt) (by nofun) (at_write _ _ _)
    ((other _ (by nofun) (by nofun)).trans packet)
  have dOther (p : Full) (pL : p≠pairAt .x) (pR : p≠pairAt .out) (pK : p≠packetAt) : d p=m p :=
    (away _ _ _ _ pK).trans ((away _ _ _ _ pR).trans (other _ pL pR))
  have flagFree : d (callAt .second)=[] := (dOther _ (by nofun) (by nofun) (by nofun)).trans flag
  have dView : callView d=state (.pair cursor stamp) false := by
    funext p
    cases p
    · exact at_write _ _ _
    · exact (dOther _ (by nofun) (by nofun) (by nofun)).trans arg
    · exact (dOther _ (by nofun) (by nofun) (by nofun)).trans first
    · exact flagFree
  have ec := marked d flagFree
  have fc := sub callLink callAt (fun _=>rfl) (m:=armed d)
    (TreeIO.one (ordinal_call N lo hi base high key))
    (fun i=>congrFun (when_marked d _ dView).symm i)
  have targetFree : callOut (armed d) (state data false) (residentAt (.inr .ordinals))=[] :=
    (call_aside _ _ _ (by intro i; cases i <;> nofun)).trans
      ((away _ _ _ _ (by nofun)).trans ((dOther _ (by nofun) (by nofun) (by nofun)).trans free))
  have gc := move (p:=packetAt) (q:=residentAt (.inr .ordinals)) (by nofun)
    (call_exact (armed d) (state data false) .x) targetFree
  exact ⟨_,((((((ac.seq bc).seq cc).seq dc).seq ec).seq fc).seq gc)⟩

@[expose] def residentView (m : Store Full Cell) : Store CofinalPostNarrowArchiveCm.Resident Cell := fun p=>m (residentAt p)
def residentOut (m : Store Full Cell) (s : Store CofinalPostNarrowArchiveCm.Resident Cell) := overlay residentLink m s

theorem parity_parts (m : Store Full Cell) (c : MixedExpandedFlagsCm.Resident) (main wide narrow : T)
    (book : c.mixed.book=(MixedProbeBooksCm.merged main wide narrow).left.left)
    (ready : residentView m=MixedExpandedResidentMountCm.bank (state (MixedProbeBooksCm.input main wide narrow) true)
      (tape c.mixed.counts) (tape (PairedArchiveParityOrdinalCm.table 0 c.archive)) (tape (.pair (num c.base) (num c.wideBase))) [])
    (blank : m (.inl CofinalPostNarrowRulesCm.mixedAt)=[]) :
    let resident := MixedExpandedResidentMountCm.bank (state c.tree false) (tape c.mixed.counts)
      (tape (PairedArchiveParityOrdinalCm.table 0 c.archive)) (tape (.pair (num c.base) (num c.wideBase))) []
    let done := moved (residentOut m resident) (residentAt (.inl .x)) (.inl CofinalPostNarrowRulesCm.mixedAt) (tape c.tree)
    ∃ warm work,bindParity.Exec m (residentOut m resident) warm ∧ sendParity.Exec (residentOut m resident) done work := by
  intro resident done
  have packed := MixedExpandedResidentMountCm.mounted c main wide narrow book
  have lifted := sub residentLink residentAt (fun _=>rfl) (m:=m) packed (fun p=>congrFun ready.symm p)
  have clear : (residentOut m resident) (.inl CofinalPostNarrowRulesCm.mixedAt)=[] :=
    (overlay_off residentLink m resident (injection_off _ _ (by intro i; nofun))).trans blank
  have read : residentOut m resident (residentAt (.inl .x))=tape c.tree :=
    overlay_at residentLink m resident (i:=.inl .x) rfl
  have sent := move (p:=residentAt (.inl .x)) (q:=.inl CofinalPostNarrowRulesCm.mixedAt) (by nofun) read clear
  exact ⟨_,_,lifted,sent⟩

end CofinalMixedInstallJunctionsCm

#print axioms CofinalMixedInstallJunctionsCm.ordinals_reached
#print axioms CofinalMixedInstallJunctionsCm.parity_parts
