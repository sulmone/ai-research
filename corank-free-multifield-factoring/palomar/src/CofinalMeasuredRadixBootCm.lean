/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMeasuredRadixWidthCm
public import CofinalWinningRecoveryBootCm
public import CofinalWinningSurveyMountCm
public import MainStockErasureRequestsCm
public import TreeTapePairCm
public import BitTapeSweep
import all BitTapeSweep
import all CofinalCRTResidentContextsCm

public section

/-! Prepare the radix reader from a deterministic survey of copies of
the reached Main stock records. The original ledger, header and CRT
packet remain resident. -/
noncomputable section
namespace CofinalMeasuredRadixBootCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape state width)
open ExpandedRadixRecoveryCm (injection)
open CofinalPrepareReceiptsCm (Tape)
open CofinalWinningRecoveryBootCm (Port queryWidth queryZeros tableWidth regroupZeros)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9700000
set_option synthInstance.maxSize 178000

abbrev Scratch := WideMainDemandCm.Port ⊕ (Walk.Port ⊕ Once.Port)
abbrev Full := Port ⊕ Scratch
local instance : DecidableEq Full := Classical.decEq _
local instance : DecidableEq Port := Classical.decEq _

@[expose] def hostAt (p : Tape) : Full := .inl (.inl p)
@[expose] def packetAt : Full := .inl (.inr ())
@[expose] def previewAt (p : WideMainDemandCm.Port) : Full := .inr (.inl p)
@[expose] def head : WideMainDemandCm.Port := .inr (.inl (.inl .x))
@[expose] def rows : WideMainDemandCm.Port := .inl CappedPrivateDescendantBatchCm.descendantPort
private def oneAt (p : Once.Port) : Full := .inr (.inr (.inr p))
private def walkAt : Walk.Port→Full
  | .ctx=>hostAt queryWidth
  | .out=>hostAt queryZeros
  | p=>.inr (.inr (.inl p))
private def callAt : Pair.Port→Full
  | .x=>walkAt .ctx
  | .arg=>walkAt .tmp
  | .first=>walkAt .out
  | .second=>walkAt .flag

private def previewLink := injection previewAt (fun _ _ h=>Sum.inl.inj (Sum.inr.inj h))
private def pairLink := injection oneAt (fun _ _ h=>Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))
private def walkLink := injection walkAt (by
  intro i j h
  cases i <;> cases j <;> first | rfl | cases h)
private def callLink := injection callAt (by
  intro i j h
  cases i <;> cases j <;> first | rfl | cases h)
private def floorAt : ResidentTreeProjectionCm.Tape→Full
  | .inl p=>callAt p
  | .inr false=>packetAt
  | .inr true=>oneAt .out
private def floorLink := injection floorAt (by
  rintro (i|i) (j|j) h
  · cases i <;> cases j <;> first | rfl | cases h
  · cases i <;> cases j <;> cases h
  · cases i <;> cases j <;> cases h
  · cases i <;> cases j <;> cases h <;> rfl)

private def cloneHeader := Block.copy (hostAt CofinalWinningSurveyMountCm.maskAt) (previewAt head) (by nofun)
private def cloneRows := Block.copy (hostAt CofinalPrepareReceiptsCm.stockReceipt) (previewAt rows) (by nofun)
def survey := previewLink.subcall MainStockErasureRequestsCm.block
private def takeFloor := floorLink.subcall (ResidentTreeProjectionCm.block [false,true,false])
private def cloneMeasured := Block.copy (previewAt head) (oneAt .x) (by nofun)
private def pair := pairLink.subcall TreeTapePairCm.block
private def load := Block.move (oneAt .out) (walkAt .ctx) (by nofun)
private def arm := Order.Control.one (fun (_ : View Full Cell) p=>
  if p=walkAt .flag then .push (.bit true) else .stay)
private def measure := callLink.subcall (TreeIO.body CofinalMeasuredRadixWidthCm.program)
private def emit := walkLink.subcall Walk.emit
private def duplicateWidth := Block.copy (hostAt queryWidth) (hostAt tableWidth) (by nofun)
private def duplicateZeros := Block.copy (hostAt queryZeros) (hostAt regroupZeros) (by nofun)

def preview := (cloneHeader.seq cloneRows).seq survey

def setup := (((((((takeFloor.seq cloneMeasured).seq pair).seq load).seq arm).seq measure).seq emit).seq
  duplicateWidth).seq duplicateZeros

def install := preview.seq setup

private def keep : Full→Bool | .inl _=>true | .inr _=>false

def block : Block Port := BitTape.Mod.Mount.hide (install.seq (Sweep.program keep))

@[expose] def store (m : Store Port Cell) (s : Store WideMainDemandCm.Port Cell) (w : Store Walk.Port Cell) (p : Store Once.Port Cell) :
    Store Full Cell := Sum.elim m (Sum.elim s (Sum.elim w p))

@[expose] def receipt (bytes : List Cell) : Store WideMainDemandCm.Base Cell :=
  fun p=>if p=CappedPrivateDescendantBatchCm.descendantPort then bytes else []

private def startPreview (header bytes : List Cell) : Store WideMainDemandCm.Port Cell :=
  WideMainDemandCm.bank (receipt bytes) (WideDemandDictionaryCm.bank header [] [] []) []

theorem preview_reached {N : ℕ} (m : Store Port Cell) (lo firstLo firstHi limit : ℕ)
    (rs : List (CappedPrivateDescendantDemandCm.Record N))
    (readHeader : m (.inl CofinalWinningSurveyMountCm.maskAt)=
      tape (Survey.state (BandLowerDependenciesCm.bounds lo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0))
    (readRows : m (.inl CofinalPrepareReceiptsCm.stockReceipt)=
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) rs).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lo (FifthOwnRationalPopulation.rationalCutoff N)) ≤ limit)
    (count : rs.length.size ≤ limit)
    (fits : ∀ r∈rs,width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ limit ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys lo (FifthOwnRationalPopulation.rationalCutoff N) r) ≤ limit ∧
      HistoryDemandSurveyCm.mainFee lo (FifthOwnRationalPopulation.rationalCutoff N) r ≤ limit) :
    let info := WideMainDemandCm.info lo (FifthOwnRationalPopulation.rationalCutoff N) rs
    let requests := CappedPrivateDescendantDemandCm.requests lo (FifthOwnRationalPopulation.rationalCutoff N) rs
    let data := (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) rs).reverse
    let done := WideMainDemandCm.bank (receipt data)
      (WideDemandDictionaryCm.bank (tape info.h) [] [] (Survey.records requests 0)) []
    ∃ work,preview.Exec (Block.fill Scratch m) (store m done (fun _=>[]) (fun _=>[])) work := by
  intro info requests data done
  let header := tape (Survey.state (BandLowerDependenciesCm.bounds lo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0)
  let before := store m (startPreview header []) (fun _=>[]) (fun _=>[])
  let ready := store m (startPreview header data) (fun _=>[]) (fun _=>[])
  let after := store m done (fun _=>[]) (fun _=>[])
  have h : cloneHeader.Exec (Block.fill Scratch m) before (3*header.length+4) :=
    Block.copy_exec _ _ _ readHeader rfl rfl (by
      rintro (_|((p|((i|i)|u))|_)) off
      · rfl
      · simp [Block.fill,before,store,startPreview,receipt,WideMainDemandCm.bank]
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases i <;> rfl
      · cases u; rfl
      · simp [Block.fill,before,store])
  have r : cloneRows.Exec before ready (3*data.length+4) :=
    Block.copy_exec _ _ _ readRows
      (by simp [before,store,startPreview,receipt,WideMainDemandCm.bank,previewAt,rows])
      (by simp [ready,store,startPreview,receipt,WideMainDemandCm.bank,previewAt,rows]) (by
      rintro (_|((p|_)|_)) off
      · rfl
      · have apart : p≠CappedPrivateDescendantBatchCm.descendantPort := fun eq=>off (congrArg (fun q=>previewAt (.inl q)) eq)
        simp [before,ready,store,startPreview,WideMainDemandCm.bank,receipt,apart]
      · rfl
      · rfl)
  have scan := MainStockErasureRequestsCm.exec (receipt data) lo firstLo firstHi limit rs (ite_eq_left rfl) ctx count fits
  have actual := previewLink.subrun scan (m:=ready) (s:=after) (fun _=>rfl) (fun _=>rfl) (by
    rintro (_|(i|_)) off
    · rfl
    · cases (off.symm.trans (previewLink.forward i (previewAt i) rfl))
    · rfl)
  exact ⟨_,(h.seq r).seq actual⟩

theorem matched_width (N k : ℕ) (f : T) :
    RunBandPlanCm.follow [false,true,false] (CofinalCRTResidentContextsCm.output N N.size k f)=num N.size := by rfl

@[expose] def write (m : Store Port Cell) (p : Tape) (v : List Cell) : Store Port Cell :=
  fun i=>if i=.inl p then v else m i

private theorem here (m : Store Port Cell) (p : Tape) (v : List Cell) : write m p v (.inl p)=v := ite_eq_left rfl
private theorem away (m : Store Port Cell) (p : Tape) (i : Port) (v : List Cell) (apart : i≠.inl p) :
    write m p v i=m i := ite_eq_right apart

@[expose] def installed (m : Store Port Cell) (x : CofinalMeasuredRadixWidthCm.Input) : Store Port Cell :=
  let a := write m queryWidth (tape (num (CofinalMeasuredRadixWidthCm.chosen x)))
  let b := write a queryZeros (CofinalMeasuredRadixWidthCm.zeros x)
  let c := write b tableWidth (tape (num (CofinalMeasuredRadixWidthCm.chosen x)))
  write c regroupZeros (CofinalMeasuredRadixWidthCm.zeros x)

theorem setup_reached (m : Store Port Cell) (p : Store WideMainDemandCm.Port Cell)
    (x : CofinalMeasuredRadixWidthCm.Input) (packet : T)
    (source : m (.inr ())=tape packet) (projected : RunBandPlanCm.follow [false,true,false] packet=num x.modulusWidth)
    (measured : p head=tape x.survey.h)
    (freeWidth : m (.inl queryWidth)=[]) (freeZeros : m (.inl queryZeros)=[])
    (freeTable : m (.inl tableWidth)=[]) (freeCounter : m (.inl regroupZeros)=[]) :
    ∃ work,setup.Exec (store m p (fun _=>[]) (fun _=>[]))
      (store (installed m x) p (fun _=>[]) (fun _=>[])) work := by
  let input := CofinalMeasuredRadixWidthCm.input x
  let output := CofinalMeasuredRadixWidthCm.output x
  let bound := CofinalMeasuredRadixWidthCm.chosen x
  let zero := CofinalMeasuredRadixWidthCm.zeros x
  let fd := tape (num x.modulusWidth)
  let info := tape x.survey.h
  let u := write m queryWidth (tape input)
  let v := write m queryWidth (tape output)
  let w := write m queryWidth (tape (num bound))
  let z := write w queryZeros zero
  let t := write z tableWidth (tape (num bound))
  let last := installed m x
  let emptyWalk : Store Walk.Port Cell := fun _=>[]
  let flagged : Store Walk.Port Cell := Walk.bank [] [] [] [] [.bit true]
  let afterFloor := store m p emptyWalk (Once.bank [] fd)
  let pairReady := store m p emptyWalk (Once.bank info fd)
  let paired := store m p emptyWalk (Once.bank [] (tape input))
  let loaded := store u p emptyWalk (fun _=>[])
  let armed := store u p flagged (fun _=>[])
  let compiled := store v p emptyWalk (fun _=>[])
  let decoded := store z p emptyWalk (fun _=>[])
  have floorRun := ResidentTreeProjectionCm.run [false,true,false] packet
  rw [projected] at floorRun
  have a := floorLink.subrun floorRun (m:=store m p emptyWalk (fun _=>[])) (s:=afterFloor)
    (by
      rintro (i|b)
      · cases i <;> first | rfl | exact freeWidth.symm | exact freeZeros.symm
      · cases b <;> first | rfl | exact source.symm)
    (by
      rintro (i|b)
      · cases i <;> first | rfl | exact freeWidth.symm | exact freeZeros.symm
      · cases b <;> first | rfl | exact source.symm)
    (by
      rintro (_|(_|(_|i))) off
      · rfl
      · rfl
      · rfl
      · cases i <;> first | rfl | cases (off.symm.trans (floorLink.forward (.inr true) (oneAt .out) rfl)))
  have b : cloneMeasured.Exec afterFloor pairReady (3*info.length+4) :=
    Block.copy_exec _ _ _ measured rfl rfl (by
      rintro (_|(_|(_|i))) off
      · rfl
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim)
  have c := pairLink.subrun (TreeTapePairCm.exec x.survey.h (num x.modulusWidth)) (m:=pairReady) (s:=paired)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(_|(_|i))) off
      · rfl
      · rfl
      · rfl
      · cases (off.symm.trans (pairLink.forward i (oneAt i) rfl)))
  have d : load.Exec paired loaded (4*(tape input).length+7) :=
    Block.move_exec _ _ _ rfl freeWidth rfl (here _ _ _) (by
      rintro ((i|⟨⟩)|(_|(_|j))) off dest
      · exact (away m queryWidth (.inl i) _ (fun h=>dest (congrArg Sum.inl h))).symm
      · simp [paired,loaded,store,u,write]
      · rfl
      · rfl
      · cases j <;> first | rfl | exact (off rfl).elim)
  have e : arm.Exec loaded armed 1 := by
    apply Order.Control.exec
    rintro (_|(_|(i|_)))
    · simp [walkAt,loaded,armed,store,Cmd.act]
    · simp [walkAt,loaded,armed,store,Cmd.act]
    · cases i <;> simp [walkAt,loaded,armed,store,flagged,emptyWalk,Walk.bank,Cmd.act]
    · simp [walkAt,loaded,armed,store,Cmd.act]
  have f := callLink.subrun (CofinalMeasuredRadixWidthCm.measured x) (m:=armed) (s:=compiled)
    (by intro i; cases i <;> first | rfl | exact (here _ _ _).symm | exact ((away m _ _ _ (by nofun)).trans freeZeros).symm)
    (by intro i; cases i <;> first | rfl | exact (here _ _ _).symm | exact ((away m _ _ _ (by nofun)).trans freeZeros).symm)
    (by
      rintro ((i|⟨⟩)|(_|(j|_))) off
      · have apart : (.inl i : Port)≠.inl queryWidth := by
          intro same
          have eq := Sum.inl.inj same
          subst i
          cases (off.symm.trans (callLink.forward .x (walkAt .ctx) rfl))
        exact (away m _ _ _ apart).trans (away m _ _ _ apart).symm
      · simp [armed,compiled,store,u,v,write]
      · rfl
      · cases j <;> first | rfl | cases (off.symm.trans (callLink.forward .second (walkAt .flag) rfl))
      · rfl)
  have g := walkLink.subrun (CofinalMeasuredRadixWidthCm.decoded x) (m:=compiled) (s:=decoded)
    (by intro i; cases i <;> first | rfl | exact (here _ _ _).symm | exact ((away m _ _ _ (by nofun)).trans freeZeros).symm)
    (by intro i; cases i <;> first | rfl | exact (here _ _ _).symm |
        exact ((away w _ _ _ (by nofun)).trans (here _ _ _)).symm)
    (by
      rintro ((i|⟨⟩)|(_|(j|_))) off
      · have noWidth : (.inl i : Port)≠.inl queryWidth := by
          intro same
          have eq := Sum.inl.inj same
          subst i
          cases (off.symm.trans (walkLink.forward .ctx (walkAt .ctx) rfl))
        have noZeros : (.inl i : Port)≠.inl queryZeros := by
          intro same
          have eq := Sum.inl.inj same
          subst i
          cases (off.symm.trans (walkLink.forward .out (walkAt .out) rfl))
        exact (away m _ _ _ noWidth).trans ((away w _ _ _ noZeros).trans (away m _ _ _ noWidth)).symm
      · simp [compiled,decoded,store,v,z,w,write]
      · rfl
      · rfl
      · rfl)
  have writtenWidth : z (.inl queryWidth)=tape (num bound) :=
    (away w _ _ _ (by nofun)).trans (here _ _ _)
  have blankTable : z (.inl tableWidth)=[] :=
    (away w _ _ _ (by nofun)).trans ((away m _ _ _ (by nofun)).trans freeTable)
  have h : duplicateWidth.Exec decoded (store t p emptyWalk (fun _=>[])) (3*(tape (num bound)).length+4) :=
    Block.copy_exec _ _ _ writtenWidth blankTable (here _ _ _) (by
      rintro ((i|⟨⟩)|_) dis
      · exact (away z _ _ _ (fun eq=>dis (congrArg Sum.inl eq))).symm
      · simp [decoded,store,t,z,w,write]
      · rfl)
  have writtenZeros : t (.inl queryZeros)=zero := (away z _ _ _ (by nofun)).trans (here _ _ _)
  have blankCounter : t (.inl regroupZeros)=[] :=
    (away z _ _ _ (by nofun)).trans ((away w _ _ _ (by nofun)).trans ((away m _ _ _ (by nofun)).trans freeCounter))
  have i : duplicateZeros.Exec (store t p emptyWalk (fun _=>[])) (store last p emptyWalk (fun _=>[])) (3*zero.length+4) :=
    Block.copy_exec _ _ _ writtenZeros blankCounter (here _ _ _) (by
      rintro ((i|⟨⟩)|_) dis
      · exact (away t _ _ _ (fun eq=>dis (congrArg Sum.inl eq))).symm
      · simp [store,t,last,installed,z,w,write]
      · rfl)
  exact ⟨_,((((((((a.seq b).seq c).seq d).seq e).seq f).seq g).seq h).seq i)⟩

/-- The scratch survey and formatter are reclaimed after the measured
width and its zero template have been installed. -/
theorem hidden {m next : Store Port Cell} {out : Store Full Cell} {work room : ℕ}
    (ran : install.Exec (Block.fill Scratch m) out work)
    (publicStore : ∀ i,out (.inl i)=next i) (space : ∀ i,(out (.inr i)).length ≤ room) :
    block.Exec m next (work+1+(room+1)) := by
  have clean := Sweep.exec keep out room (by rintro (i|i) off; cases off; exact space i)
  have done : Sweep.retain keep out=Block.fill Scratch next := by
    funext i
    rcases i with (p|p)
    · exact publicStore p
    · rfl
  rw [done] at clean
  exact BitTape.Mod.Mount.hide_exec (ran.seq clean)

theorem reached {N : ℕ} (m : Store Port Cell) (lo firstLo firstHi limit k : ℕ) (f : T)
    (rs : List (CappedPrivateDescendantDemandCm.Record N))
    (packet : m (.inr ())=tape (CofinalCRTResidentContextsCm.output N N.size k f))
    (readHeader : m (.inl CofinalWinningSurveyMountCm.maskAt)=
      tape (Survey.state (BandLowerDependenciesCm.bounds lo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0))
    (readRows : m (.inl CofinalPrepareReceiptsCm.stockReceipt)=
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) rs).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lo (FifthOwnRationalPopulation.rationalCutoff N)) ≤ limit)
    (count : rs.length.size ≤ limit)
    (fits : ∀ r∈rs,width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ limit ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys lo (FifthOwnRationalPopulation.rationalCutoff N) r) ≤ limit ∧
      HistoryDemandSurveyCm.mainFee lo (FifthOwnRationalPopulation.rationalCutoff N) r ≤ limit)
    (freeWidth : m (.inl queryWidth)=[]) (freeZeros : m (.inl queryZeros)=[])
    (freeTable : m (.inl tableWidth)=[]) (freeCounter : m (.inl regroupZeros)=[]) :
    let info := WideMainDemandCm.info lo (FifthOwnRationalPopulation.rationalCutoff N) rs
    let x : CofinalMeasuredRadixWidthCm.Input := ⟨info,N.size⟩
    ∃ work,block.Exec m (installed m x) work := by
  intro info x
  let data := (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) rs).reverse
  let requests := CappedPrivateDescendantDemandCm.requests lo (FifthOwnRationalPopulation.rationalCutoff N) rs
  let queued := Survey.records requests 0
  let preserved := WideMainDemandCm.bank (receipt data) (WideDemandDictionaryCm.bank (tape info.h) [] [] queued) []
  obtain ⟨_,begin⟩ := preview_reached m lo firstLo firstHi limit rs readHeader readRows ctx count fits
  obtain ⟨_,ready⟩ := setup_reached m preserved x (CofinalCRTResidentContextsCm.output N N.size k f)
    packet (matched_width N k f) rfl freeWidth freeZeros freeTable freeCounter
  let room := max data.length (max (tape info.h).length queued.length)
  have capped : ∀ i,(store (installed m x) preserved (fun _=>[]) (fun _=>[]) (.inr i)).length ≤ room := by
    rintro ((i|((u|v)|⟨⟩))|(_|_))
    · change (receipt data i).length ≤ room
      by_cases matchRow : i=CappedPrivateDescendantBatchCm.descendantPort
      · simp only [receipt,matchRow,ite_true,room,le_max_left]
      · simp only [receipt,matchRow,ite_false,List.length_nil,Nat.zero_le]
    · cases u
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    · cases v <;> exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  exact ⟨_,hidden (begin.seq ready) (fun _=>rfl) capped⟩

end CofinalMeasuredRadixBootCm

#print axioms CofinalMeasuredRadixBootCm.preview_reached
#print axioms CofinalMeasuredRadixBootCm.hidden
#print axioms CofinalMeasuredRadixBootCm.reached
