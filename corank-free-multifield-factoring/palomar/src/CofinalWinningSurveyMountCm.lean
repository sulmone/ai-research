/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWinningSurveyHeadersCm
public import CofinalWidePortsMountCm
public import TreeTapePairCm
public import ResidentTreeProjectionCm

public section

/-! Install the wide and stock survey headers on their first reader
registers. The source plan and first-band limits are preserved. -/
noncomputable section
namespace CofinalWinningSurveyMountCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection)
open CofinalWinningSurveyHeadersCm (input output wide mask)
open CofinalWidePortsMountCm (write)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 170000

abbrev Tape := CofinalWinningDriverCm.Tape
abbrev Scratch := Pair.Port ⊕ Pair.Port
abbrev Full := Tape ⊕ Scratch

local instance : DecidableEq Full := Classical.decEq _

@[expose] def wideLocal : WideReachedMainErasureCm.Port := .inl (.inl (.inr (.inl (.inl .x))))
@[expose] def wideAt : Tape := .inr (.inr (.inr (.inl (NarrowWideFactorMountCm.wideAt wideLocal))))

@[expose] def maskLocal : WideQualifiedMaskCm.Port := .inr (.inl (.inr (.inl (.inl .x))))
@[expose] def maskAt : Tape := .inr (.inr (.inr (.inl (NarrowWideFactorMountCm.tailAt (.inr (.inl maskLocal))))))

@[expose] def firstBoundsAt : Tape := .inr (.inl CofinalMainSignedContextCm.boundsPort)

private def codecAt (p : Pair.Port) : Full := .inr (.inl p)
private def selectAt (p : Pair.Port) : Full := .inr (.inr p)
private def codecLink := injection codecAt (fun _ _ h=>Sum.inl.inj (Sum.inr.inj h))
private def pairAt : Once.Port→Full
  | .x=>codecAt .arg
  | .out=>codecAt .x
private def pairLink := injection pairAt (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def result (stock : Bool) : Tape := if stock then maskAt else wideAt
private def projectPort (stock : Bool) : ResidentTreeProjectionCm.Tape→Full
  | .inl i=>selectAt i
  | .inr false=>codecAt .x
  | .inr true=>.inl (result stock)
private def projectLink (stock : Bool) := injection (projectPort stock) (by
  rintro (i|i) (j|j) h
  · cases h; rfl
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> cases h <;> rfl)

private def clonePlan := Block.copy (.inl CofinalWidePortsMountCm.savedAt : Full) (codecAt .arg) (by nofun)
private def cloneBounds := Block.copy (.inl firstBoundsAt : Full) (codecAt .x) (by nofun)
private def pair := pairLink.subcall TreeTapePairCm.block
private def arm := Order.Control.one (fun (_ : View Full Cell) i=>if i=codecAt .second then .push (.bit true) else .stay)
private def compile := codecLink.subcall (TreeIO.body CofinalWinningSurveyHeadersCm.program)
private def select (stock : Bool) := (projectLink stock).subcall (ResidentTreeProjectionCm.block [stock])
private def finish := Block.clear (codecAt .x)
private def inside := ((((((clonePlan.seq cloneBounds).seq pair).seq arm).seq compile).seq (select false)).seq
  (select true)).seq finish

def block : Block Tape := BitTape.Mod.Mount.hide inside

@[expose] def installed (m : Store Tape Cell) (x : CofinalWinningSurveyHeadersCm.Input) : Store Tape Cell :=
  write (write m wideAt (tape (wide x))) maskAt (tape (mask x))

private def store (m : Store Tape Cell) (codec : Store Pair.Port Cell) : Store Full Cell :=
  Sum.elim m (Sum.elim codec RunBandPlanCm.emptyPair)

private theorem projected (m : Store Tape Cell) (x : CofinalWinningSurveyHeadersCm.Input) (stock : Bool)
    (blank : m (result stock)=[]) :
    (select stock).Exec (store m (TreeIO.state (output x) false))
      (store (write m (result stock) (tape (RunBandPlanCm.follow [stock] (output x))))
        (TreeIO.state (output x) false)) (ResidentTreeProjectionCm.fee [stock] (output x)) := by
  have step := ResidentTreeProjectionCm.run [stock] (output x)
  apply (projectLink stock).subrun step
  · rintro (p|b)
    · cases p <;> rfl
    · cases b
      · rfl
      · exact blank.symm
  · rintro (p|b)
    · cases p <;> rfl
    · cases b
      · rfl
      · exact (ite_eq_left rfl).symm
  · rintro (p|i) off
    · have apart : p≠result stock := by
        intro same
        subst p
        cases (off.symm.trans ((projectLink stock).forward (.inr true) (.inl (result stock)) rfl))
      exact (ite_eq_right apart).symm
    · cases i <;> rfl

theorem reached (m : Store Tape Cell) (x : CofinalWinningSurveyHeadersCm.Input)
    (saved : m CofinalWidePortsMountCm.savedAt=tape (ProbePlanNumbersCm.saved x.plan))
    (bounds : m firstBoundsAt=tape (BandLowerDependenciesCm.bounds x.firstLo x.firstHi))
    (noWide : m wideAt=[]) (noMask : m maskAt=[]) :
    ∃ work,block.Exec m (installed m x) work := by
  let a := tape (ProbePlanNumbersCm.saved x.plan)
  let b := tape (BandLowerDependenciesCm.bounds x.firstLo x.firstHi)
  let one := store m (Pair.setup [] a [] [])
  let two := store m (Pair.setup b a [] [])
  let packed := store m (TreeIO.state (input x) false)
  let armed := store m (TreeIO.state (input x) true)
  let printed := store m (TreeIO.state (output x) false)
  let w := write m wideAt (tape (wide x))
  have c : clonePlan.Exec (Block.fill Scratch m) one (3*a.length+4) :=
    Block.copy_exec (.inl CofinalWidePortsMountCm.savedAt) (codecAt .arg) (by nofun)
      (m:=Block.fill Scratch m) (s:=one) saved rfl rfl (by
        rintro (_|(i|j)) off
        · rfl
        · cases i <;> first | rfl | exact (off rfl).elim
        · cases j <;> rfl)
  have d : cloneBounds.Exec one two (3*b.length+4) :=
    Block.copy_exec (.inl firstBoundsAt) (codecAt .x) (by nofun) (m:=one) (s:=two) bounds rfl rfl (by
      rintro (_|(i|j)) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases j <;> rfl)
  have e := pairLink.subrun (TreeTapePairCm.exec (ProbePlanNumbersCm.saved x.plan)
    (BandLowerDependenciesCm.bounds x.firstLo x.firstHi)) (m:=two) (s:=packed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_|(i|j)) off
      · rfl
      · cases i <;> first | rfl | cases (off.symm.trans (pairLink.forward .x (codecAt .arg) rfl)) |
          cases (off.symm.trans (pairLink.forward .out (codecAt .x) rfl))
      · cases j <;> rfl)
  have f : arm.Exec packed armed 1 := by
    apply Order.Control.exec
    rintro (p|(i|j))
    · simp [codecAt,Cmd.act]; rfl
    · cases i <;> simp [codecAt,Cmd.act] <;> rfl
    · cases j <;> simp [codecAt,Cmd.act] <;> rfl
  have g := codecLink.subrun (CofinalWinningSurveyHeadersCm.computed x) (m:=armed) (s:=printed)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(i|j)) off
      · rfl
      · cases (off.symm.trans (codecLink.forward i (codecAt i) rfl))
      · cases j <;> rfl)
  have h := projected m x false noWide
  have k := projected w x true ((show w maskAt=m maskAt from ite_eq_right (by nofun)).trans noMask)
  have clear : finish.Exec (store (installed m x) (TreeIO.state (output x) false))
      (Block.fill Scratch (installed m x)) ((tape (output x)).length+2) :=
    Block.clear_exec (a:=tape (output x)) _ rfl rfl (by
      rintro (_|(i|j)) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases j <;> rfl)
  have linked := (((((c.seq d).seq e).seq f).seq g).seq h).seq k
  exact ⟨_,BitTape.Mod.Mount.hide_exec (linked.seq clear)⟩

end CofinalWinningSurveyMountCm

#print axioms CofinalWinningSurveyMountCm.reached
