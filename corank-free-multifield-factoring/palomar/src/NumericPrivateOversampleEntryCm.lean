/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateEntryCm
public import PrivateOversamplePortsCm
public import Batteries.Tactic.OpenPrivate
import all NumericPrivateEntryCm
public import PrivatePlanMountCm
import all PrivatePlanMountCm
import all NumericPrivatePlanMountCm
import all PrivateOversamplePortsCm

public section

/-! After the actual private array, recover its original query from the
preserved plan and use it to cap the same chronological archive. -/
noncomputable section
namespace NumericPrivateOversampleEntryCm

open BitTape BitXCode BitYCost
open KalaiClassLaw (Reduced)
open PrivateArrayQuotaMountCm (Query raw)
open NumericPrivateEntryCm (Tape bank completed)
open PrivateOversamplePortsCm (Fits ceiling stage_price)
open private station acquire cap idle from NumericPrivateEntryCm
open private collector from PrivatePlanMountCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 8300000

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def savedPort : Tape := .inl (.inl (.inr .x))
@[expose] def numericalPort : Tape := .inl (.inl (.inl PrivateArchiveCapMountCm.numerical))

private def queryPort : Pair.Port→Tape
  | .x => savedPort
  | .arg => .inr .argument
  | .first => numericalPort
  | .second => .inr .chronological

private def queryLink : Link Pair.Port Tape where
  toSlot i := some (queryPort i)
  fromSlot t :=
    if t=savedPort then some .x
    else if t=.inr .argument then some .arg
    else if t=numericalPort then some .first
    else if t=.inr .chronological then some .second
    else none
  forward := by
    intro i j equal
    cases equal
    cases i <;> simp [queryPort,savedPort,numericalPort,PrivateArchiveCapMountCm.numerical]
  backward := by
    intro j i equal
    split_ifs at equal with a b c d <;> cases equal <;> subst j <;> rfl

private def write (x : T) := T.app (.literal (.pair TreeIO.write .nil)) (.mk x (.literal .nil))

private def body : T :=
  let q := T.arg.fst.mk T.arg.snd.snd.snd.fst
  (write q).mk (.literal (num 0))

private def decodeSaved : T := .fst (.app (.literal (.pair TreeIO.parse .nil)) T.env.fst)

def queryCode : T := .app (.lam body) decodeSaved

@[expose] def queryVisits (q : Query) (knobs probe rest : T) :=
  40*(TreeIO.width (PrivatePlanInputCm.saved q knobs probe rest)+
    TreeIO.width (PrivateArrayQuotaMountCm.input q))+100

def queryPrice (q : Query) (knobs probe rest : T) :=
  let x := TreeIO.token (PrivatePlanInputCm.saved q knobs probe rest)
  Pair.cost x 0 (BitZGate.fuel queryCode x 0 (queryVisits q knobs probe rest))
    (TreeIO.token (PrivateArrayQuotaMountCm.input q)) 0

theorem query_counted (q : Query) (knobs probe rest : T) :
    let x := PrivatePlanInputCm.saved q knobs probe rest
    let next := PrivateArrayQuotaMountCm.input q
    Within queryCode (BitXCursor.Heap.inputCode (TreeIO.token x) 0 [])
      (.pair (num (TreeIO.token next)) (num 0)) (queryVisits q knobs probe rest) := by
  intro x next
  let e := BitXCursor.Heap.inputCode (TreeIO.token x) 0 []
  have source : Within T.env.fst e (num (TreeIO.token x)) 2 := Within.env.left
  rw [TreeIO.number] at source
  have read := TreeIO.reads x [] .nil
  rw [List.append_nil] at read
  have current := (Within.app Within.literal source read).left
  let ctx := TreeIO.frame body x e
  have r : Within .arg ctx x 2 := Within.arg
  have query : Within (T.arg.fst.mk T.arg.snd.snd.snd.fst) ctx next 10 := r.left.mk r.right.right.right.left
  have written := TreeIO.writes next [] .nil
  rw [List.append_nil] at written
  have packed := (Within.app Within.literal (query.mk Within.literal) written).mk
    (Within.literal (y:=num 0))
  rw [←TreeIO.number] at packed
  exact (Within.app Within.lam current packed).mono (by
    unfold queryVisits
    have first : TreeIO.width x=TreeIO.width (PrivatePlanInputCm.saved q knobs probe rest) := rfl
    have second : TreeIO.width next=TreeIO.width (PrivateArrayQuotaMountCm.input q) := rfl
    omega)

theorem query_exec (q : Query) (knobs probe rest : T) :
    let plan := TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)
    (Pair.block queryCode).Exec (Pair.setup plan [] [] [])
      (Pair.setup plan [] (TreeIO.tape (PrivateArrayQuotaMountCm.input q)) [])
      (queryPrice q knobs probe rest) := by
  intro plan
  have zero : Compact.bin 0=[] :=
    List.length_eq_zero_iff.mp ((Compact.bin_len 0).trans (by decide))
  have run := Pair.exec (query_counted q knobs probe rest)
  simpa only [Pair.input,Pair.output,TreeIO.bin_token,zero,queryPrice] using run

@[expose] def withNumerical (m : Store Tape Cell) (value : List Cell) : Store Tape Cell :=
  fun i=>if i=numericalPort then value else m i

def reload : Block Tape := (Block.clear numericalPort).seq (queryLink.subcall (Pair.block queryCode))

def reload_price (m : Store Tape Cell) (q : Query) (knobs probe rest : T) :=
  (m numericalPort).length+2+1+queryPrice q knobs probe rest

theorem reload_exec (m : Store Tape Cell) (q : Query) (knobs probe rest : T)
    (saved : m savedPort=TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest))
    (argBlank : m (.inr .argument)=[])
    (chronologyBlank : m (.inr .chronological)=[]) :
    reload.Exec m (withNumerical m (TreeIO.tape (PrivateArrayQuotaMountCm.input q)))
      (reload_price m q knobs probe rest) := by
  let empty := withNumerical m []
  let next := withNumerical m (TreeIO.tape (PrivateArrayQuotaMountCm.input q))
  have clear := Block.clear_exec (m:=m) (s:=empty) (a:=m numericalPort) numericalPort rfl
    (by simp [empty,withNumerical])
    (fun i outside=>by simp [empty,withNumerical,outside])
  have disjoint (i : Tape) (missing : queryLink.fromSlot i=none) : i≠numericalPort := by
    intro eq
    subst i
    have present := queryLink.forward .first numericalPort rfl
    rw [missing] at present
    cases present
  have saved_ne : savedPort ≠ numericalPort := by simp [savedPort, numericalPort]
  have arg_ne : (Sum.inr PrivateArchiveCapMountCm.Extra.argument : Tape) ≠ numericalPort := by
    simp [numericalPort]
  have chron_ne : (Sum.inr PrivateArchiveCapMountCm.Extra.chronological : Tape) ≠ numericalPort := by
    simp [numericalPort]
  have made := queryLink.subrun (query_exec q knobs probe rest) (m:=empty) (s:=next)
    (by
      intro i
      cases i with
      | x => simp [queryLink, queryPort, savedPort, numericalPort, empty, withNumerical, Pair.setup, Link.get]; exact saved.symm
      | arg => simp [queryLink, queryPort, savedPort, numericalPort, empty, withNumerical, Pair.setup, Link.get]; exact argBlank
      | first => simp [queryLink, queryPort, savedPort, numericalPort, empty, withNumerical, Pair.setup, Link.get]
      | second => simp [queryLink, queryPort, savedPort, numericalPort, empty, withNumerical, Pair.setup, Link.get]; exact chronologyBlank)
    (by
      intro i
      cases i with
      | x => simp [queryLink, queryPort, savedPort, numericalPort, next, withNumerical, Pair.setup, Link.get]; exact saved.symm
      | arg => simp [queryLink, queryPort, savedPort, numericalPort, next, withNumerical, Pair.setup, Link.get]; exact argBlank
      | first => simp [queryLink, queryPort, savedPort, numericalPort, next, withNumerical, Pair.setup, Link.get]
      | second => simp [queryLink, queryPort, savedPort, numericalPort, next, withNumerical, Pair.setup, Link.get]; exact chronologyBlank)
    (by
      intro i missing
      have outside := disjoint i missing
      simp [empty,next,withNumerical,outside])
  exact clear.seq made

def finish : Block Tape := reload.seq (cap.subcall PrivateOversamplePortsCm.stage)

def block :=
  ((station.subcall PrivateStationMountCm.block).draw.seq
    (acquire.drawSub NumericPrivatePlanMountCm.acquire)).seq
    (Draw.Block.choose completed finish.draw idle)

abbrev start := NumericPrivateEntryCm.start

@[expose] def archiveBank (archive : Store PrivateArchiveCapMountCm.Base Cell) (saved : List Cell)
    (publicState : Store Compact.Stack Cell) (extras : Store PrivateArchiveCapMountCm.Extra Cell) : Store Tape Cell :=
  bank (PrivateStationMountCm.bank (PrivatePlanMountCm.bank archive (Pair.setup saved [] [] [])) publicState) extras

private theorem reload_bank (archive : Store PrivateArchiveCapMountCm.Base Cell) (saved : List Cell)
    (publicState : Store Compact.Stack Cell) (extras : Store PrivateArchiveCapMountCm.Extra Cell) (numTape : List Cell) :
    withNumerical (archiveBank archive saved publicState extras) numTape=
      archiveBank (PrivateArchiveCapMountCm.live archive numTape (archive PrivateArchiveCapMountCm.ledger))
        saved publicState extras := by
  funext i
  rcases i with (((a | kept) | stack) | extra)
  · by_cases atNumeric : a=PrivateArchiveCapMountCm.numerical
    · subst a
      simp [withNumerical,numericalPort,archiveBank,bank,PrivatePlanMountCm.bank,
        PrivateStationMountCm.bank,PrivateArchiveCapMountCm.live]
    · by_cases atLedger : a=PrivateArchiveCapMountCm.ledger
      · simp [withNumerical,numericalPort,archiveBank,bank,PrivatePlanMountCm.bank,
          PrivateStationMountCm.bank,PrivateArchiveCapMountCm.live,atLedger]
      · simp [withNumerical,numericalPort,archiveBank,bank,PrivatePlanMountCm.bank,
          PrivateStationMountCm.bank,PrivateArchiveCapMountCm.live,atNumeric,atLedger]
  · cases kept <;> simp [withNumerical,numericalPort,archiveBank,bank,PrivatePlanMountCm.bank,PrivateStationMountCm.bank]
  · simp [withNumerical,numericalPort,archiveBank,bank,PrivateStationMountCm.bank]
  · simp [withNumerical,numericalPort,archiveBank,bank]

def bill (q : Fits) (knobs probe rest : T) (rows : List TenScreenPrivateParityCm.Row)
    (stationWork prepareWork collectWork : ℕ) :=
  ((stationWork+1+(prepareWork+1+collectWork))+1)+
    (((TreeIO.tape (PrivateArrayQuotaMountCm.output q.val)).length+2+1+
      queryPrice q.val knobs probe rest)+1+stage_price q rows+2)

def output (q : Fits) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (I : Reduced q.val.N) (last : Bool) (rows : List TenScreenPrivateParityCm.Row) : Store Tape Cell :=
  let c := ceiling q.val
  let archive := NumericFullPrivateAcquisitionCm.finish q.val (PrivatePlanInputCm.context (raw q.val))
    PrivatePlanInputCm.caps I last rows
  let ready := PrivateArchiveCapMountCm.live archive (TreeIO.tape (PrivateOversamplePortsCm.quotas q))
    (PrivateArchiveCapCm.stream (rows.take c)).reverse
  archiveBank ready (TreeIO.tape (PrivatePlanInputCm.saved q.val knobs probe rest)) publicState
    (fun i=>PrivateArchiveCapMountCm.bank ready (Compact.bin c)
      (Compact.bin (PrivateQuotaPortsCm.retained q.val))
      (Arena.tally (c-rows.length)) (PrivateArchiveCapCm.stream (rows.drop c)) (.inr i))


@[expose] def archivePort : Tape := .inl (.inl (.inl PrivateArchiveCapMountCm.ledger))

theorem archive_tape (q : Fits) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (I : Reduced q.val.N) (last : Bool) (rows : List TenScreenPrivateParityCm.Row)
    (count : rows.length ≤ ceiling q.val) :
    output q knobs probe rest publicState I last rows archivePort=(PrivateArchiveCapCm.stream rows).reverse := by
  unfold output archivePort archiveBank bank PrivateStationMountCm.bank PrivatePlanMountCm.bank
  simp [PrivateArchiveCapMountCm.live,PrivateArchiveCapMountCm.ledger,PrivateArchiveCapMountCm.numerical,
    List.take_of_length_le count]

theorem retained_threshold (q : Fits) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (I : Reduced q.val.N) (last : Bool) (rows : List TenScreenPrivateParityCm.Row) :
    output q knobs probe rest publicState I last rows (.inr .minimum)=
      Compact.bin (Wave3GPrivateTenRows32.target q.val.N (PrivateArrayQuotaMountCm.B q.val)) := by
  rw [←PrivateQuotaPortsCm.retained_eq]
  rfl

theorem reached (q : Fits) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (input : publicState .x=Compact.bin q.val.N)
    (I : Reduced q.val.N) (last : Bool) (rows : List TenScreenPrivateParityCm.Row)
    {coins : List Bool} {collectWork : ℕ}
    (collected : NumericFullPrivateAcquisitionCm.block.Exec
      (NumericFullPrivateAcquisitionCm.start q.val (raw q.val) (PrivatePlanInputCm.context (raw q.val)) PrivatePlanInputCm.caps)
      (NumericFullPrivateAcquisitionCm.finish q.val (PrivatePlanInputCm.context (raw q.val))
        PrivatePlanInputCm.caps I last rows) coins collectWork) :
    ∃ stationWork prepareWork, block.Exec (start q.val knobs probe rest publicState)
      (output q knobs probe rest publicState I last rows) coins
      (bill q knobs probe rest rows stationWork prepareWork collectWork) := by
  let archive := NumericFullPrivateAcquisitionCm.finish q.val (PrivatePlanInputCm.context (raw q.val))
    PrivatePlanInputCm.caps I last rows
  let common := TreeIO.tape (PrivatePlanInputCm.saved q.val knobs probe rest)
  let initial := NumericPrivatePlanMountCm.literal q.val knobs probe rest
  let empty : Store PrivateArchiveCapMountCm.Extra Cell := fun _=>[]
  let prepared := bank (PrivateStationMountCm.bank initial publicState) empty
  let current := archiveBank archive common publicState empty
  let final := output q knobs probe rest publicState I last rows
  let queryTape := TreeIO.tape (PrivateOversamplePortsCm.input q)
  let loadedArchive := PrivateArchiveCapMountCm.live archive queryTape (archive PrivateArchiveCapMountCm.ledger)
  let loaded := archiveBank loadedArchive common publicState empty
  obtain ⟨stationWork,initialized⟩ := PrivateStationFromPortsCm.install q.val.N initial publicState input rfl rfl rfl rfl
  have boot := station.subrun initialized (m:=start q.val knobs probe rest publicState) (s:=prepared)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  obtain ⟨prepareWork,setup⟩ := NumericPrivatePlanMountCm.ready q.val knobs probe rest
  have acquired := collector.drawRun collected
    (m:=PrivatePlanMountCm.bank (NumericFullPrivateAcquisitionCm.start q.val (raw q.val)
      (PrivatePlanInputCm.context (raw q.val)) PrivatePlanInputCm.caps) (Pair.setup common [] [] []))
    (s:=PrivatePlanMountCm.bank archive (Pair.setup common [] [] []))
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|b) h; cases h; cases b <;> rfl)
  have slot := acquire.drawRun (setup.draw.seq acquired) (m:=prepared) (s:=current)
    (fun _=>rfl) (fun _=>rfl) (by rintro ((_ | _) | _) h <;> first | rfl | cases h)
  have reload := reload_exec current q.val knobs probe rest rfl rfl rfl
  have loadedEq : withNumerical current (TreeIO.tape (PrivateArrayQuotaMountCm.input q.val)) = loaded := by
    dsimp only [current, loaded, loadedArchive, queryTape, PrivateOversamplePortsCm.input]
    exact reload_bank archive common publicState empty (TreeIO.tape (PrivateArrayQuotaMountCm.input q.val))
  rw [loadedEq] at reload
  have asked : loadedArchive PrivateArchiveCapMountCm.numerical=queryTape := rfl
  have stores : loadedArchive PrivateArchiveCapMountCm.ledger=(PrivateArchiveCapCm.stream rows).reverse := by
    change (ChronologicalPrivateSlotCm.privateStream rows).reverse = _
    simp [ChronologicalPrivateSlotCm.privateStream,PrivateArchiveCapCm.stream,
      PrivateArchiveCapCm.encode,BitTape.Packing.batch,List.flatMap_map]
  have trimmed := PrivateOversamplePortsCm.staged loadedArchive q rows asked stores
  have merge : PrivateArchiveCapMountCm.live loadedArchive (TreeIO.tape (PrivateOversamplePortsCm.quotas q))
      (PrivateArchiveCapCm.stream (rows.take (ceiling q.val))).reverse=
      PrivateArchiveCapMountCm.live archive (TreeIO.tape (PrivateOversamplePortsCm.quotas q))
        (PrivateArchiveCapCm.stream (rows.take (ceiling q.val))).reverse := by
    funext i
    by_cases numeric : i=PrivateArchiveCapMountCm.numerical
    · simp [PrivateArchiveCapMountCm.live,numeric]
    · by_cases onLedger : i=PrivateArchiveCapMountCm.ledger
      · simp [loadedArchive,PrivateArchiveCapMountCm.live,onLedger]
      · simp [loadedArchive,PrivateArchiveCapMountCm.live,onLedger,numeric]
  dsimp only at trimmed
  rw [merge] at trimmed
  have finishCap := cap.subrun trimmed (m:=loaded) (s:=final)
    (by rintro (_|i); rfl; cases i <;> rfl) (by rintro (_|i); rfl; cases i <;> rfl)
    (by
      rintro (((_ | b) | _) | _) h
      · cases h
      · cases b <;> rfl
      · rfl
      · cases h)
  have yes : completed (peek current)=true := by cases last <;> rfl
  have kept := Draw.Block.choose_yes (D:=idle) (cond:=completed) yes (reload.seq finishCap).draw
  have numLen : (current numericalPort).length = (TreeIO.tape (PrivateArrayQuotaMountCm.output q.val)).length := by
    dsimp only [current, archiveBank, bank, PrivateStationMountCm.bank, PrivatePlanMountCm.bank,
      numericalPort, PrivateArchiveCapMountCm.numerical]
    rfl
  exact ⟨stationWork,prepareWork,by
    simpa only [block,finish,bill,reload_price,NumericPrivatePlanMountCm.acquire,output,final,List.nil_append,List.append_nil,numLen] using (boot.draw.seq slot).seq kept⟩

end NumericPrivateOversampleEntryCm

#print axioms NumericPrivateOversampleEntryCm.query_exec
#print axioms NumericPrivateOversampleEntryCm.reload_exec
#print axioms NumericPrivateOversampleEntryCm.reached
#print axioms NumericPrivateOversampleEntryCm.archive_tape
#print axioms NumericPrivateOversampleEntryCm.retained_threshold
