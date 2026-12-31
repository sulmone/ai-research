/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWinningMixedCm
public import Batteries.Tactic.OpenPrivate
import all CofinalWinningMixedCm

public section

/-! Account for the exact intermediate stores of the fixed mixed
initializer. The three native family descriptors and probe books
remain live while their copies are assembled. -/
noncomputable section
namespace CofinalMixedInstallBuffersCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (state tape)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off sub)
open CofinalWinningMixedCm (Full packetAt residentAt familyAt familyInputs)
open CofinalLiveFieldFamilyCm (Kind)
open CofinalWinningMixedCm (ordinalProgram)
open CofinalWinningMixedCm (pairAt callAt joinedPort joinPair addFamily arm recoveryBoot)
open private pairLink callLink joined cloneBooks pushFamily bring contextLink contextPort clearPacket bootLink bootPort copyCursor copyStamp formatOrdinals sendOrdinals residentLink from CofinalWinningMixedCm
open CofinalWinningMixedCm (measure contexts bindParity sendParity)
open CofinalWinningMixedCm (archive books)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9500000
set_option synthInstance.maxSize 174000

local instance : DecidableEq Full := Classical.decEq _

local instance : Fintype MixedExpandedResidentMountCm.Extra :=
  ⟨{.counts, .archive, .ordinals, .temp}, by rintro (_ | _ | _ | _) <;> simp⟩

local instance : Fintype CofinalPostNarrowArchiveCm.Joined :=
  Fintype.ofEquiv
    (CofinalWinningDriverCm.Tape ⊕ CofinalPostNarrowArchiveCm.Resident)
    { toFun := fun (x : CofinalWinningDriverCm.Tape ⊕ CofinalPostNarrowArchiveCm.Resident) =>
        match x with
        | Sum.inl a => .inl a
        | Sum.inr b => .inr b
      invFun := fun (x : CofinalPostNarrowArchiveCm.Joined) =>
        match x with
        | .inl a => Sum.inl a
        | .inr b => Sum.inr b
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl }

@[expose] def write (m : Store Full Cell) (p : Full) (data : List Cell) : Store Full Cell :=
  fun q=>if q=p then data else m q

theorem at_write (m : Store Full Cell) (p : Full) (data : List Cell) : write m p data p=data := ite_eq_left rfl

theorem away (m : Store Full Cell) (p q : Full) (data : List Cell) (apart : q≠p) :
    write m p data q=m q := ite_eq_right apart

theorem copy {m : Store Full Cell} {p q : Full} {data : List Cell} (apart : p≠q)
    (read : m p=data) (blank : m q=[]) :
    (Block.copy p q apart).Exec m (write m q data) (3*data.length+4) :=
  Block.copy_exec p q apart read blank (at_write m q data) (fun i h=>(away m q i data h).symm)

@[expose] def moved (m : Store Full Cell) (p q : Full) (data : List Cell) : Store Full Cell := write (write m p []) q data

theorem move {m : Store Full Cell} {p q : Full} {data : List Cell} (apart : p≠q)
    (read : m p=data) (blank : m q=[]) :
    (Block.move p q apart).Exec m (moved m p q data) (4*data.length+7) := by
  apply Block.move_exec p q apart read blank
  · exact (away (write m p []) q p data apart).trans (at_write m p [])
  · exact at_write _ _ _
  · intro i h k
    exact ((away _ q i data k).trans (away m p i [] h)).symm

@[expose] def joinedView (m : Store Full Cell) : Store CofinalPostNarrowArchiveCm.Joined Cell := fun p=>m (joinedPort p)

def joinedOut (m : Store Full Cell) (s : Store CofinalPostNarrowArchiveCm.Joined Cell) := overlay joined m s

theorem joined_exact (m : Store Full Cell) (s : Store CofinalPostNarrowArchiveCm.Joined Cell) (i : CofinalPostNarrowArchiveCm.Joined) :
    joinedView (joinedOut m s) i=s i := overlay_at joined m s (i:=i) rfl

theorem joined_aside (m : Store Full Cell) (s : Store CofinalPostNarrowArchiveCm.Joined Cell)
    (p : Full) (apart : ∀ i,joinedPort i≠p) : joinedOut m s p=m p :=
  overlay_off joined m s (ExpandedRadixRecoveryCm.injection_off _ _ apart)

theorem archive_reached (m : Store Full Cell) (old frontier : List CorrectedPrivateSurveyCm.Public)
    (past : joinedView m (.inl CofinalPostNarrowArchiveCm.pastAt)=(CorrectedArchiveLedgerAppendCm.stream old).reverse)
    (live : joinedView m (.inl CofinalPostNarrowArchiveCm.frontAt)=(CorrectedArchiveLedgerAppendCm.stream frontier).reverse)
    (blank : joinedView m (.inr CofinalPostNarrowArchiveCm.archiveAt)=[]) :
    let top := fun p : CofinalWinningDriverCm.Tape=>joinedView m (.inl p)
    let resident := fun p : CofinalPostNarrowArchiveCm.Resident=>joinedView m (.inr p)
    let done := CofinalPostNarrowArchiveCm.bank top (CofinalPostNarrowArchiveCm.installed resident (old++frontier))
    ∃ work,archive.Exec m (joinedOut m done) work := by
  intro top resident done
  obtain ⟨w, ran⟩ := CofinalPostNarrowArchiveCm.reached top resident old frontier past live blank
  refine ⟨w, ?_⟩
  exact sub joined joinedPort (fun _=>rfl) (m:=m) ran (by rintro (_|_) <;> rfl)

theorem books_reached (m : Store Full Cell) (M W A : T)
    (main : joinedView m (.inl CofinalPostNarrowProbeBooksCm.mainAt)=tape M)
    (wide : joinedView m (.inl CofinalPostNarrowProbeBooksCm.wideAt)=tape W)
    (narrow : joinedView m (.inl CofinalPostNarrowProbeBooksCm.narrowAt)=tape A)
    (blank : joinedView m (.inr (.inl .x))=[]) (flag : joinedView m (.inr (.inl .second))=[]) :
    let top := fun p : CofinalWinningDriverCm.Tape=>joinedView m (.inl p)
    let resident := fun p : CofinalPostNarrowArchiveCm.Resident=>joinedView m (.inr p)
    let out := CofinalPostNarrowProbeBooksCm.stored resident (tape (MixedProbeBooksCm.input M W A)) [.bit true]
    ∃ work,books.Exec m (joinedOut m (CofinalPostNarrowArchiveCm.bank top out)) work := by
  intro top resident out
  obtain ⟨w, ran⟩ := CofinalPostNarrowProbeBooksCm.reached top resident M W A main wide narrow blank flag
  refine ⟨w, ?_⟩
  exact sub joined joinedPort (fun _=>rfl) (m:=m) ran (by rintro (_|_) <;> rfl)

@[expose] def pairResult (m : Store Full Cell) (value : T) : Store Full Cell :=
  write (write m (pairAt .x) []) (pairAt .out) (tape value)

theorem pair_exec (m : Store Full Cell) (a b : T)
    (left : m (pairAt .x)=tape a) (right : m (pairAt .out)=tape b) :
    joinPair.Exec m (pairResult m (.pair a b)) (TreeTapePairCm.fee a) := by
  apply pairLink.subrun (TreeTapePairCm.exec a b)
  · intro p
    cases p
    · exact left.symm
    · exact right.symm
  · intro p
    cases p
    · exact ((away _ _ _ _ (by nofun)).trans (at_write m (pairAt .x) [])).symm
    · exact (at_write _ _ _).symm
  · intro p off
    have noLeft : p≠pairAt .x := by
      intro eq
      subst p
      cases (off.symm.trans (pairLink.forward .x (pairAt .x) rfl))
    have noRight : p≠pairAt .out := by
      intro eq
      subst p
      cases (off.symm.trans (pairLink.forward .out (pairAt .out) rfl))
    exact ((away _ _ _ _ noRight).trans (away m _ _ _ noLeft)).symm

@[expose] def familySource (k : Kind) := familyAt k CofinalLiveFieldFamilyCm.descriptor

@[expose] def withFamily (m : Store Full Cell) (_k : Kind) (a b : T) :=
  pairResult (write m (pairAt .x) (tape a)) (.pair a b)

theorem family_added (m : Store Full Cell) (k : Kind) (a b : T)
    (actual : m (familySource k)=tape a) (rhs : m (pairAt .out)=tape b) (blank : m (pairAt .x)=[]) :
    (addFamily k).Exec m (withFamily m k a b) ((3*(tape a).length+4)+1+TreeTapePairCm.fee a) := by
  have c := copy (p:=familySource k) (q:=pairAt .x) (by nofun) actual blank
  have read : write m (pairAt .x) (tape a) (pairAt .out)=tape b :=
    (away m _ _ _ (by nofun)).trans rhs
  exact c.seq (pair_exec _ a b (at_write m _ _) read)

@[expose] def familyStage (m : Store Full Cell) (a b c main wide narrow : T) : Store Full Cell :=
  let p := MixedProbeBooksCm.input main wide narrow
  let z := write m (pairAt .out) (tape p)
  let w := withFamily z .narrow c p
  let y := withFamily w .wide b (.pair c p)
  let x := withFamily y .main a (.pair b (.pair c p))
  moved x (pairAt .out) packetAt (tape (CofinalMeasuredMixedInputsCm.input a b c main wide narrow))

theorem family_stage_packet (m : Store Full Cell) (a b c main wide narrow : T) :
    familyStage m a b c main wide narrow packetAt=
      tape (CofinalMeasuredMixedInputsCm.input a b c main wide narrow) := at_write _ _ _

theorem family_stage_aside (m : Store Full Cell) (a b c main wide narrow : T) (p : Full)
    (left : p≠pairAt .x) (right : p≠pairAt .out) (packet : p≠packetAt) :
    familyStage m a b c main wide narrow p=m p := by
  simp only [familyStage,withFamily,pairResult,moved,write,ite_eq_right left,ite_eq_right right,ite_eq_right packet]

theorem family_stage_clear (m : Store Full Cell) (a b c main wide narrow : T) :
    familyStage m a b c main wide narrow (pairAt .x)=[] ∧
    familyStage m a b c main wide narrow (pairAt .out)=[] := by
  constructor
  · simp only [familyStage,withFamily,pairResult,moved,write,
      ite_true,
      ite_eq_right (by nofun : pairAt .x≠packetAt),
      ite_eq_right (by nofun : pairAt .x≠pairAt .out)]
  · simp only [familyStage,moved,write,
      ite_true,
      ite_eq_right (by nofun : pairAt .out≠packetAt)]

theorem family_input (m : Store Full Cell) (a b c main wide narrow : T)
    (ma : m (familySource .main)=tape a) (wi : m (familySource .wide)=tape b)
    (na : m (familySource .narrow)=tape c)
    (books : m (residentAt (.inl .x))=tape (MixedProbeBooksCm.input main wide narrow))
    (left : m (pairAt .x)=[]) (right : m (pairAt .out)=[]) (packet : m packetAt=[]) :
    ∃ work,familyInputs.Exec m (familyStage m a b c main wide narrow) work := by
  let p := MixedProbeBooksCm.input main wide narrow
  let z := write m (pairAt .out) (tape p)
  let w := withFamily z .narrow c p
  let y := withFamily w .wide b (.pair c p)
  let x := withFamily y .main a (.pair b (.pair c p))
  have pair_other (s : Store Full Cell) (k : Kind) (u v : T) (i : Full)
      (left : i≠pairAt .x) (right : i≠pairAt .out) : withFamily s k u v i=s i := by
    exact (away _ _ _ _ right).trans ((away _ _ _ _ left).trans (away _ _ _ _ left))
  have pair_left (s : Store Full Cell) (k : Kind) (u v : T) : withFamily s k u v (pairAt .x)=[] :=
    (away _ _ _ _ (by nofun)).trans (at_write _ _ _)
  have pair_right (s : Store Full Cell) (k : Kind) (u v : T) : withFamily s k u v (pairAt .out)=tape (.pair u v) :=
    at_write _ _ _
  have start := copy (p:=residentAt (.inl .x)) (q:=pairAt .out) (by nofun) books right
  have nRead : z (familySource .narrow)=tape c := (away m _ _ _ (by nofun)).trans na
  have n := family_added z .narrow c p nRead (at_write m _ _) ((away m _ _ _ (by nofun)).trans left)
  have wRead : w (familySource .wide)=tape b :=
    (pair_other _ _ _ _ _ (by nofun) (by nofun)).trans ((away m _ _ _ (by nofun)).trans wi)
  have q := family_added w .wide b (.pair c p) wRead (pair_right _ _ _ _) (pair_left _ _ _ _)
  have mRead : y (familySource .main)=tape a := (pair_other _ _ _ _ _ (by nofun) (by nofun)).trans
    ((pair_other _ _ _ _ _ (by nofun) (by nofun)).trans ((away m _ _ _ (by nofun)).trans ma))
  have d := family_added y .main a (.pair b (.pair c p)) mRead (pair_right _ _ _ _) (pair_left _ _ _ _)
  have packetFree : x packetAt=[] := (pair_other _ _ _ _ _ (by nofun) (by nofun)).trans
    ((pair_other _ _ _ _ _ (by nofun) (by nofun)).trans ((pair_other _ _ _ _ _ (by nofun) (by nofun)).trans
      ((away m _ _ _ (by nofun)).trans packet)))
  have last := move (p:=pairAt .out) (q:=packetAt) (by nofun) (pair_right y .main a (.pair b (.pair c p))) packetFree
  exact ⟨_,(((start.seq n).seq q).seq d).seq last⟩

end CofinalMixedInstallBuffersCm

#print axioms CofinalMixedInstallBuffersCm.archive_reached
#print axioms CofinalMixedInstallBuffersCm.books_reached
#print axioms CofinalMixedInstallBuffersCm.family_input
