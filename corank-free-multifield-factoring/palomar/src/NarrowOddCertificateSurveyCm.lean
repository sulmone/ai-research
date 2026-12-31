/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddLiveCommitCm
public import CorrectedArchiveLedgerAppendCm
public import BitTapePackSurvey
import all BitTapePackSurvey
import all NarrowOddCertificateCommitCm

public section

/-! Read the complete archive list from the committed certificate and mount
each actual archive on the installed compact probe book. -/
noncomputable section
namespace NarrowOddCertificateSurveyCm

open BitTape BitXCode BitYCost BitTape.Packing BitYFeasible
open BitTape.Packing.Walk (cells)
open TreeIO (width)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (record)
open BandArchiveRationalParityCm (Archive)
open CorrectedArchiveFrameCm (Request frame request)
open CorrectedArchiveBookMountCm (savedBook)
open BitYPrivate (listTree)

set_option autoImplicit false
set_option maxRecDepth 38500
set_option maxHeartbeats 8500000

structure Item where
  job : Request
  bound : ℕ
  fit : ∀ pe∈Wave3GCRTParityRow.entries (request job),
    (Wave3GCRTParityLabels.code pe.1).size≤bound

@[expose] def Item.raw (it : Item) := it.job.archive
@[expose] def Item.row (it : Item) : CorrectedPrivateSurveyCm.Public :=
  .archive (request it.job) it.bound it.fit

@[expose] def Item.input (it : Item) : T := .pair it.raw.tree (savedBook it.job)

@[expose] def Item.room (it : Item) := width (frame it.job)+CorrectedArchiveBookMountCm.visits it.job+50

private def appendCells (a b : T) :=
  T.app (.lam Packing.rev) ((T.app (.lam Packing.rev) (a.mk (.literal .nil))).mk b)

private theorem append_run {p q env : T} {a b : List Cell} {m n : ℕ}
    (left : Within p env (cells a) m) (right : Within q env (cells b) n) :
    Within (appendCells p q) env (cells (a++b)) (m+n+48*(a.length+1)+8) := by
  have rev := Within.app Within.lam (left.mk (Within.literal (y:=T.nil)))
    (Packing.rev_count a [] env)
  rw [List.append_nil] at rev
  have rev' := Packing.rev_count a.reverse b env
  rw [List.reverse_reverse,List.length_reverse] at rev'
  exact (Within.app Within.lam (rev.mk right) rev').mono (by omega)

private def oneRowExpr : T :=
  (T.app (.literal CorrectedArchiveBookMountCm.program) (T.arg.snd.mk T.arg.fst)).fst

private theorem oneRow_counted (it : Item) (env : T) :
    Within oneRowExpr (.pair it.input env) (frame it.job)
      (CorrectedArchiveBookMountCm.visits it.job + 10) := by
  have a : Within .arg (.pair it.input env) it.input 2 := .arg
  exact (((CorrectedArchiveBookMountCm.ready it.job).run Within.literal (a.right.mk a.left)).left).mono (by
    omega)

private def oneTapeExpr : T :=
  .app (.lam TreeIO.write) (oneRowExpr.mk (.literal .nil))

private def oneFrameBody : T :=
  appendCells oneTapeExpr (.literal (cells [.last]))

@[expose] def oneFee (it : Item) :=
  CorrectedArchiveBookMountCm.visits it.job + 88 * width (frame it.job) + 80

private theorem oneFrame_counted (it : Item) (env : T) :
    Within oneFrameBody (.pair it.input env) (cells (segment (frame it.job))) (oneFee it) := by
  have hRow := oneRow_counted it env
  have hW := TreeIO.writes (frame it.job) [] (.pair it.input env)
  rw [List.append_nil] at hW
  have hTape0 := Within.app Within.lam (hRow.mk (Within.literal (y := .nil))) hW
  have hCellsEq : T.bits (TreeIO.word (frame it.job)) = cells (TreeIO.tape (frame it.job)) := by
    simp only [TreeIO.tape, Walk.cells_bits]
  rw [hCellsEq] at hTape0
  have hSeg := append_run hTape0 (Within.literal (y := cells [.last]))
  have hLen : (TreeIO.tape (frame it.job)).length = width (frame it.job) := TreeIO.tape_len _
  rw [hLen] at hSeg
  exact hSeg.mono (by unfold oneFee; omega)

private def listBody : T :=
  let xs := T.arg.fst
  let book := T.arg.snd
  let archive := xs.fst
  let body : T := .app (.lam oneFrameBody) (archive.mk book)
  .branch xs (.literal .nil) (appendCells body (.app .self (xs.snd.mk book)))

@[expose] def archives (xs : List Item) := xs.map Item.raw
@[expose] def rows (xs : List Item) := xs.map Item.row
@[expose] def display (xs : List Item) := CorrectedArchiveLedgerAppendCm.stream (rows xs)

@[expose] def listFee : List Item→ℕ
  | [] => 5
  | x::xs => oneFee x+listFee xs+48*((segment (frame x.job)).length+1)+50

private theorem display_cons (a : Item) (xs : List Item) :
    display (a::xs)=segment (frame a.job)++display xs := by
  simp only [display,rows,CorrectedArchiveLedgerAppendCm.stream,batch,List.map_cons,List.flatMap_cons,
    Item.row,CorrectedArchiveFrameCm.survey_input a.job a.bound a.fit]

private theorem frames (book : T) (xs : List Item) (cap : T)
    (resident : ∀ x∈xs,book=savedBook x.job) :
    Within listBody (TreeIO.frame listBody (.pair (listTree Archive.tree (archives xs)) book) cap)
      (cells (display xs)) (listFee xs) := by
  induction xs with
  | nil => exact (Within.arg.left.no Within.literal).mono (by decide)
  | cons a tail ih =>
    let xs := listTree Archive.tree (archives tail)
    let e := TreeIO.frame listBody (.pair (.pair a.raw.tree xs) book) cap
    have x : Within .arg e (.pair (.pair a.raw.tree xs) book) 2 := .arg
    have packed : Within (T.arg.fst.fst.mk T.arg.snd) e a.input 8 := by
      have v := x.left.left.mk x.right
      simpa only [Item.input,resident a List.mem_cons_self] using v
    have head := Within.app Within.lam packed (oneFrame_counted a (.pair oneFrameBody e))
    have rest := Within.app Within.self (x.left.right.mk x.right)
      (ih (fun b h=>resident b (List.mem_cons_of_mem _ h)))
    rw [display_cons]
    exact (x.left.yes (append_run head rest)).mono (by simp only [listFee,oneFee]; omega)

def program : T :=
  .pair (((T.app (.lam listBody) (T.arg.fst.snd.mk T.arg.snd)).mk (.literal .nil)).mk
    (.literal (.bit false))) .nil

@[expose] def visits (xs : List Item) := listFee xs+18

theorem counted (certificate : Certificate) (book : T) (xs : List Item)
    (list : certificate.2=listTree Archive.tree (archives xs))
    (resident : ∀ x∈xs,book=savedBook x.job) :
    Call program (.pair (record certificate) book)
      (.pair (.pair (cells (display xs)) .nil) (.bit false)) (visits xs) := by
  apply Call.body
  let e := TreeIO.frame program.left (.pair (record certificate) book) .nil
  have a : Within .arg e (.pair (record certificate) book) 2 := .arg
  have data := a.left.right.mk a.right
  rw [list] at data
  have ran := Within.app Within.lam data (frames book xs e resident)
  exact ((ran.mk (Within.literal (y:=T.nil))).mk (Within.literal (y:=.bit false))).mono
    (by unfold visits; omega)

theorem archive_provenance (source : Archive) (selected : List Archive) (xs : List Item)
    (same : archives xs=source::selected) :
    (NarrowOddCertificateCommitCm.certificate source selected).2 =
      listTree Archive.tree (archives xs) := by
  rw [same]
  rfl

theorem display_append (xs : List Item) (old : List CorrectedPrivateSurveyCm.Public) :
    display xs++CorrectedArchiveLedgerAppendCm.stream old =
      CorrectedArchiveLedgerAppendCm.stream (rows xs++old) := by
  simp only [display,CorrectedArchiveLedgerAppendCm.stream,batch,List.map_append,List.flatMap_append]

end NarrowOddCertificateSurveyCm

#print axioms NarrowOddCertificateSurveyCm.counted
#print axioms NarrowOddCertificateSurveyCm.archive_provenance
