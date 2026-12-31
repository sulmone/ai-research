/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalDriverLayoutCm
public import WideDirectStampCm
import all CofinalGroupedAndWideCm
import all FreshAuxAfterMainCm

public section

/-! Load the wide formatter from the actual grouped-and-wide carrier.
The three source tapes stay live, and the measured Main cursor supplies
its private-prefix count to the wide occurrence stamp. -/
noncomputable section
namespace CofinalWidePortsMountCm

open BitTape BitXCode
open ExpandedRadixRecoveryCm (injection)
open TreeIO (tape state)

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 170000

abbrev Tape := CofinalDriverLayoutCm.Tape
abbrev Context := WideEnumeratedContextWireCm.Port
abbrev Wide := WideDirectContextWireCm.Wide
abbrev Full := Tape ⊕ Pair.Port

local instance : DecidableEq Tape := Classical.decEq _
local instance : DecidableEq Full := Classical.decEq _

@[expose] def sourceAt (i : Wide) : Tape := .inr (.inl (CofinalMainSignedSchedulerCm.preludePort
  (CofinalGroupedAndWideCm.widePort i)))

@[expose] def contextAt (p : Context) : Tape := .inr (.inr (.inr (.inr p)))

@[expose] def fieldAt (i : Wide) : Tape := contextAt (.inl (.inl i))
@[expose] def stampAt : Tape := contextAt (.inl WideDirectContextWireCm.stampAt)
@[expose] def planAt : Tape := contextAt WideEnumeratedContextWireCm.planAt

@[expose] def mainCursor : Tape := .inr (.inl CofinalMainSignedContextCm.contextPort)
@[expose] def savedAt : Tape := .inr (.inl CofinalMainSignedContextCm.planPort)

theorem saved_alias : sourceAt FreshAuxAfterMainCm.auxSaved=savedAt := by rfl

@[expose] def geometry := Block.copy (sourceAt WideDirectContextWireCm.geometryAt) (fieldAt WideDirectContextWireCm.geometryAt) (by nofun)
@[expose] def rows := Block.copy (sourceAt WideDirectContextWireCm.rowsAt) (fieldAt WideDirectContextWireCm.rowsAt) (by nofun)
@[expose] def plan := Block.copy savedAt planAt (by nofun)

@[expose] def write (m : Store Tape Cell) (p : Tape) (v : List Cell) : Store Tape Cell := fun i=>if i=p then v else m i

private theorem here (m : Store Tape Cell) (p : Tape) (v : List Cell) : write m p v p=v := ite_eq_left rfl
private theorem there (m : Store Tape Cell) (p i : Tape) (v : List Cell) (apart : i≠p) :
    write m p v i=m i := ite_eq_right apart

private theorem copied {m : Store Tape Cell} {p q : Tape} {v : List Cell} (apart : p≠q)
    (read : m p=v) (empty : m q=[]) :
    (Block.copy p q apart).Exec m (write m q v) (3*v.length+4) :=
  Block.copy_exec p q apart read empty (here m q v) (fun i h=>(there m q i v h).symm)

private def flagAt : Full := .inr .second
private def clone := Block.copy (.inl mainCursor : Full) (.inl stampAt) (by nofun)
private def arm := Order.Control.one (fun (_ : View Full Cell) i=>if i=flagAt then .push (.bit true) else .stay)
private def reset := Block.clear flagAt

private def pairPort : Pair.Port→Full
  | .x=>.inl stampAt
  | i=>.inr i
private def pairLink := injection pairPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def format := pairLink.subcall (TreeIO.body WideDirectStampCm.fromPrivateProgram)

def stamp := BitTape.Mod.Mount.hide (((clone.seq arm).seq format).seq reset)

@[expose] def stampFee (entry output : T) (count N : ℕ) :=
  (3*(tape entry).length+4)+1+1+1+
    TreeIO.bill WideDirectStampCm.fromPrivateProgram entry output true (WideDirectStampCm.fee count N+12)+1+3

private def flagState (m : Store Tape Cell) (cells : List Cell) : Store Full Cell :=
  Sum.elim m (fun i=>match i with | .second=>cells | _=>[])

theorem stamped (m : Store Tape Cell) (N lo hi count : ℕ) (key : T)
    (read : m mainCursor=tape (CappedPrivateDescendantWalkCm.context N lo hi key count)) (blank : m stampAt=[]) :
    let entry := CappedPrivateDescendantWalkCm.context N lo hi key count
    let out := WideDirectStampCm.stamps count N
    stamp.Exec m (write m stampAt (tape out)) (stampFee entry out count N) := by
  intro entry out
  let a := write m stampAt (tape entry)
  let b := write m stampAt (tape out)
  let yes := [Cell.bit true]
  have copied : clone.Exec (Block.fill Pair.Port m) (flagState a []) (3*(tape entry).length+4) :=
    Block.copy_exec _ _ _ read blank (here m stampAt _) (by
      rintro (i|p) off
      · exact (there m stampAt i _ (fun h=>off (congrArg Sum.inl h))).symm
      · cases p <;> rfl)
  have armed : arm.Exec (flagState a []) (flagState a yes) 1 := by
    apply Order.Control.exec
    rintro (p|p)
    · simp [flagAt,flagState,yes,Cmd.act]
    · cases p <;> simp [flagAt,flagState,yes,Cmd.act]
  have made := pairLink.subrun (WideDirectStampCm.from_private N lo hi key count)
    (m:=flagState a yes) (s:=flagState b yes)
    (by intro i; cases i <;> first | rfl | exact (here m stampAt (tape entry)).symm)
    (by intro i; cases i <;> first | rfl | exact (here m stampAt (tape out)).symm)
    (by
      rintro (i|_) off
      · have apart : i≠stampAt := by
          intro eq
          subst i
          cases (off.symm.trans (pairLink.forward .x (.inl stampAt) rfl))
        exact (there m stampAt i (tape entry) apart).trans (there m stampAt i (tape out) apart).symm
      · rfl)
  have cleared : reset.Exec (flagState b yes) (Block.fill Pair.Port b) 3 :=
    Block.clear_exec _ rfl rfl (by rintro (_|i) off; rfl; cases i <;> first | rfl | exact (off rfl).elim)
  exact BitTape.Mod.Mount.hide_exec (((copied.seq armed).seq made).seq cleared)

def block : Block Tape := ((geometry.seq rows).seq plan).seq stamp

@[expose] def installed (m : Store Tape Cell) (N count : ℕ) : Store Tape Cell :=
  let a := write m (fieldAt WideDirectContextWireCm.geometryAt) (m (sourceAt WideDirectContextWireCm.geometryAt))
  let b := write a (fieldAt WideDirectContextWireCm.rowsAt) (m (sourceAt WideDirectContextWireCm.rowsAt))
  let c := write b planAt (m savedAt)
  write c stampAt (tape (WideDirectStampCm.stamps count N))

theorem reached (m : Store Tape Cell) (N lo hi count : ℕ) (key : T)
    (cursor : m mainCursor=tape (CappedPrivateDescendantWalkCm.context N lo hi key count))
    (geoFree : m (fieldAt WideDirectContextWireCm.geometryAt)=[])
    (rowFree : m (fieldAt WideDirectContextWireCm.rowsAt)=[])
    (planFree : m planAt=[]) (stampFree : m stampAt=[]) :
    ∃ work,block.Exec m (installed m N count) work := by
  let g := fieldAt WideDirectContextWireCm.geometryAt
  let row := fieldAt WideDirectContextWireCm.rowsAt
  let vg := m (sourceAt WideDirectContextWireCm.geometryAt)
  let vr := m (sourceAt WideDirectContextWireCm.rowsAt)
  let a := write m g vg
  let b := write a row vr
  let c := write b planAt (m savedAt)
  have sourceNotContext (p : CofinalDriverLayoutCm.Main) (q : Context) :
      (Sum.inr (.inl p) : Tape) ≠ contextAt q := by
    intro h
    cases h
  have rowNotGeometry : row ≠ g := by
    intro h
    dsimp only [row,g,fieldAt,contextAt,stampAt,planAt,WideDirectContextWireCm.rowsAt,
      WideDirectContextWireCm.geometryAt,WideDirectContextWireCm.stampAt,
      WideEnumeratedContextWireCm.planAt,CofinalFreshAuxCm.port,FreshAuxSetupFromGeometryCm.auxPort] at h
    cases h
  have planNotGeometry : planAt ≠ g := by
    intro h
    dsimp only [row,g,fieldAt,contextAt,stampAt,planAt,WideDirectContextWireCm.rowsAt,
      WideDirectContextWireCm.geometryAt,WideDirectContextWireCm.stampAt,
      WideEnumeratedContextWireCm.planAt,CofinalFreshAuxCm.port,FreshAuxSetupFromGeometryCm.auxPort] at h
    cases h
  have planNotRow : planAt ≠ row := by
    intro h
    dsimp only [row,g,fieldAt,contextAt,stampAt,planAt,WideDirectContextWireCm.rowsAt,
      WideDirectContextWireCm.geometryAt,WideDirectContextWireCm.stampAt,
      WideEnumeratedContextWireCm.planAt,CofinalFreshAuxCm.port,FreshAuxSetupFromGeometryCm.auxPort] at h
    cases h
  have stampNotGeometry : stampAt ≠ g := by
    intro h
    dsimp only [row,g,fieldAt,contextAt,stampAt,planAt,WideDirectContextWireCm.rowsAt,
      WideDirectContextWireCm.geometryAt,WideDirectContextWireCm.stampAt,
      WideEnumeratedContextWireCm.planAt,CofinalFreshAuxCm.port,FreshAuxSetupFromGeometryCm.auxPort] at h
    cases h
  have stampNotRow : stampAt ≠ row := by
    intro h
    dsimp only [row,g,fieldAt,contextAt,stampAt,planAt,WideDirectContextWireCm.rowsAt,
      WideDirectContextWireCm.geometryAt,WideDirectContextWireCm.stampAt,
      WideEnumeratedContextWireCm.planAt,CofinalFreshAuxCm.port,FreshAuxSetupFromGeometryCm.auxPort] at h
    cases h
  have stampNotPlan : stampAt ≠ planAt := by
    intro h
    cases h
  have gRun := copied (m:=m) (p:=sourceAt WideDirectContextWireCm.geometryAt) (q:=g)
    (sourceNotContext _ _) rfl geoFree
  have rRun := copied (m:=a) (p:=sourceAt WideDirectContextWireCm.rowsAt) (q:=row)
    (sourceNotContext _ _) (there m g _ vg (sourceNotContext _ _))
    ((there m g row vg rowNotGeometry).trans rowFree)
  have saved : b savedAt=m savedAt := (there a row savedAt vr (sourceNotContext _ _)).trans
    (there m g savedAt vg (sourceNotContext _ _))
  have blankPlan : b planAt=[] := (there a row planAt vr planNotRow).trans
    ((there m g planAt vg planNotGeometry).trans planFree)
  have pRun := copied (m:=b) (p:=savedAt) (q:=planAt) (sourceNotContext _ _) saved blankPlan
  have sameCursor : c mainCursor=m mainCursor := (there b planAt mainCursor _ (sourceNotContext _ _)).trans
    ((there a row mainCursor vr (sourceNotContext _ _)).trans
      (there m g mainCursor vg (sourceNotContext _ _)))
  have blankStamp : c stampAt=[] := (there b planAt stampAt _ stampNotPlan).trans
    ((there a row stampAt vr stampNotRow).trans ((there m g stampAt vg stampNotGeometry).trans stampFree))
  have sRun := stamped c N lo hi count key (sameCursor.trans cursor) blankStamp
  exact ⟨_,((gRun.seq rRun).seq pRun).seq sRun⟩

end CofinalWidePortsMountCm

#print axioms CofinalWidePortsMountCm.stamped
#print axioms CofinalWidePortsMountCm.reached
