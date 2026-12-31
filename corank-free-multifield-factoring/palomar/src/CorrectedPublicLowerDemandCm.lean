/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandDemandTargetMountCm
public import Batteries.Tactic.OpenPrivate
public import BandLowerDependenciesCm
import all BandLowerDependenciesCm

public section

/-! Recover the lower-band rational requests directly from actual
corrected public frames. Their archive branch retains the original
factor report beside the separately encoded algebraic entries. -/
noncomputable section
namespace CorrectedPublicLowerDemandCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (tape width)
open BitYPrivate (listTree)
open CorrectedPrivateSurveyCm (Public input)
open BandLowerDependenciesCm (Archived bounds bank Tape update)
open private surveyLink headerLink emitLink from BandLowerDependenciesCm

set_option maxHeartbeats 2900000
set_option maxRecDepth 28000

@[expose] def frame (r : Public) : T := input (.inr r)

@[expose] def arch (r : Wave3GCRTParityRow.Request) : Archived :=
  ⟨r.archive.metadata, r.archive.rational, r.archive.algebraic⟩

@[expose] def labels (lower upper : ℕ) : Public → List ℕ
  | .archive r _ _ => (arch r).labels lower upper
  | .terminal _ _ _ => []

@[expose] def quote (lower upper : ℕ) : Public → ℕ
  | .archive r _ _ => BandLowerDependenciesCm.quote lower upper (arch r) + 20
  | .terminal _ _ _ => 20

private def body : T :=
  let archive := T.arg.snd.snd.snd.fst
  let request := T.mk T.arg.fst archive
  .branch T.arg.snd.snd.fst (.app (.literal BandLowerDependenciesCm.project) request) (.literal .nil)

def program : T := .pair body .nil

theorem project (lower upper : ℕ) (r : Public) :
    Call program (.pair (bounds lower upper) (frame r)) (listTree num (labels lower upper r))
      (quote lower upper r) := by
  apply Call.body
  let env := TreeIO.frame body (.pair (bounds lower upper) (frame r)) .nil
  have a : Within .arg env (.pair (bounds lower upper) (frame r)) 2 := Within.arg
  cases r with
  | archive r w fit =>
    have raw : Within T.arg.snd.snd.snd.fst env (arch r).tree 6 := a.right.right.right.left
    have projected := (BandLowerDependenciesCm.project_run lower upper (arch r)).run
      Within.literal (a.left.mk raw)
    exact (a.right.right.left.no (b := T.literal .nil) projected).mono (by
      change _ ≤ BandLowerDependenciesCm.quote lower upper (arch r) + 20
      omega)
  | terminal r w fit =>
    exact (a.right.right.left.yes Within.literal).mono (by change _ ≤ 20; decide)

@[expose] def requests (lower upper : ℕ) (publicRows : List Public) := publicRows.map (labels lower upper)

@[expose] def info (lower upper : ℕ) (publicRows : List Public) : Survey.Before.Info :=
  ⟨publicRows.length, Survey.largest (requests lower upper publicRows), bounds lower upper⟩

def survey := Wire.walk (Survey.solver program).code

theorem surveyed (lower upper : ℕ) (rs : List Public) (limit : ℕ)
    (contextFits : width (bounds lower upper) ≤ limit) (countFits : rs.length.size ≤ limit)
    (localFits : ∀ r ∈ rs, width (frame r) ≤ limit ∧ Survey.wr (labels lower upper r) ≤ limit ∧
      quote lower upper r ≤ limit) :
    survey.Exec (Once.bank (tape (Survey.state (bounds lower upper) 0 0)) (batch frame rs))
      (Once.bank (tape (info lower upper rs).h) (Survey.records (requests lower upper rs) 0))
      (Walk.price (Survey.solver program).code ((Survey.solver program).fee (Survey.cap limit)) rs.length) := by
  have run := Survey.run (p := program) (i := 0) (d := 0) frame (labels lower upper) rs contextFits
    (by simpa only [Nat.zero_add] using countFits) (Nat.zero_le _) (fun r h =>
      ⟨(localFits r h).1, (localFits r h).2.1, quote lower upper r, (localFits r h).2.2, project lower upper r⟩)
  rw [Nat.zero_add, Nat.zero_max] at run
  exact Wire.walk_run run

def block :=
  ((surveyLink.subcall survey).seq (headerLink.subcall (Survey.Before.block false))).seq
    (emitLink.subcall (Wire.walk Emit.fast.code))

def price (lower upper : ℕ) (rs : List Public) (limit : ℕ) :=
  Walk.price (Survey.solver program).code ((Survey.solver program).fee (Survey.cap limit)) rs.length + 1 +
    Survey.Before.cost false (info lower upper rs).size + 1 +
    Walk.price Emit.fast.code (Emit.fast.fee (Emit.cap (info lower upper rs).u)) rs.length

theorem release (b : Store AnchorBandBody.Tape Cell) (lower upper : ℕ) (rs : List Public) (limit : ℕ)
    (contextFits : width (bounds lower upper) ≤ limit) (countFits : rs.length.size ≤ limit)
    (localFits : ∀ r ∈ rs, width (frame r) ≤ limit ∧ Survey.wr (labels lower upper r) ≤ limit ∧
      quote lower upper r ≤ limit) :
    let next := requests lower upper rs
    let w := AnchorBandBody.codeWidth next
    block.Exec (bank b (tape (Survey.state (bounds lower upper) 0 0)) [] (batch frame rs))
      (bank b (tape (info lower upper rs).h) (tape (num w)) (Emit.stream w next 0))
      (price lower upper rs limit) := by
  intro next w
  let context := tape (info lower upper rs).h
  let tags := Survey.records next 0
  let demands := Emit.stream w next 0
  let start := bank b (tape (Survey.state (bounds lower upper) 0 0)) [] (batch frame rs)
  let counted := bank b context [] tags
  let headed := bank b context (tape (num w)) tags
  let done := bank b context (tape (num w)) demands
  have a := surveyLink.subrun (surveyed lower upper rs limit contextFits countFits localFits)
    (m := start) (s := counted) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((p | _) | _) h
      · cases p <;> first | rfl | cases h
      · rfl
      · cases h)
  have count : next.length = rs.length := List.length_map _
  have n : (info lower upper rs).u = w := by
    change Emit.space rs.length (Survey.largest next) = Emit.space next.length (Survey.largest next)
    exact congrArg (fun k => Emit.space k (Survey.largest next)) count.symm
  have sized : (Survey.Before.block false).Exec (Once.bank context []) (Once.bank context (tape (num w)))
      (Survey.Before.cost false (info lower upper rs).size) := by
    simpa only [context, Survey.Before.out, Bool.false_eq_true, ite_false, n] using
      Survey.Before.exec false (info lower upper rs) le_rfl
  have b := headerLink.subrun sized (m := counted) (s := headed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro ((p | _) | _) h <;> first | rfl | cases h)
  have raw : Walk.Rounds Emit.fast.code (Emit.fast.fee (Emit.cap w)) tags (num w) demands (num w) rs.length :=
    count ▸ Emit.compiled next
  have c := emitLink.subrun (Wire.walk_run raw) (m := headed) (s := done)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((p | _) | _) h
      · cases p <;> first | rfl | cases h
      · cases h
      · rfl)
  unfold block price
  rw [n]
  exact (a.seq b).seq c

theorem chronological (rs : List Public) :
    batch frame rs = CorrectedArchiveLedgerAppendCm.stream rs := by
  simp [batch, frame, CorrectedArchiveLedgerAppendCm.stream, List.flatMap_map]

end CorrectedPublicLowerDemandCm

#print axioms CorrectedPublicLowerDemandCm.project
#print axioms CorrectedPublicLowerDemandCm.release
