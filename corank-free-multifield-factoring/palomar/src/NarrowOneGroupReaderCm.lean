/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowAlgebraicReaderReachedCm
public import NarrowPaidGroupCensusCm

@[expose] public section

/-! The ordered grouped reader first reads the physical rational census,
clips its accepted ranks, and uses those exact stored carriers in the
actual algebraic field traversal. -/
noncomputable section
namespace NarrowOneGroupReaderCm

open BitTape BitXCode
open FairStoppedSuffix (Reader)
open FairStoppedSuffix.Reader (execute_bind)
open NarrowAddressRunsCm (Group)
open NarrowCensusFieldsScreenCm (Field Carrier)
open NarrowGroupedStripRationalSoundCm (CertifiedPaid encoded)
open NarrowCarrierRankWalkCm (fuel)
open NarrowPaidGroupCensusCm (Rational Read)
open NarrowUniformPaidScanCm (FieldRoom)
open FifthOwnRationalPopulation (rationalCutoff)

set_option autoImplicit false
open scoped Classical
set_option maxRecDepth 35500
set_option maxHeartbeats 6900000

structure Ready {N : ℕ} (entry : T) (cap L C : ℕ) (g : Group N) where
  context : T
  field : ℕ
  same : g.head.ctx=.pair (num field) context
  ready : Trial.Ok entry (.pair (num field) context) g.head.request L
  stock : g.head.request.params.y ≤ rationalCutoff N
  counts : (fuel g.head.request.s).size ≤ C
  slots : cap.size ≤ C
  fields : List (Field entry g.head.request)
  templates : fields.map Field.template=g.raw
  widths : ∀ f∈fields,FieldRoom L f

variable {N : ℕ} {entry : T} {cap L C : ℕ} {g : Group N} {bulk : Bool}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

def carriers {field : ℕ} {answers : List (Option (T×T))}
    (checked : CertifiedPaid g.head.request bulk field 0 answers) (cap : ℕ) :
    List (Carrier g.head.request) :=
  (NarrowGroupedStripCarriersCm.receipt (NarrowGroupedStripClipCm.typed (encoded checked) cap)).choose

def finish (a : Ready entry cap L C g) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (bulk : Bool) (answers : List (Option (T×T))) : Reader (List (List T)) :=
  if checked : CertifiedPaid g.head.request bulk a.field 0 answers then
    NarrowAlgebraicReaderReachedCm.allFields rh grh (carriers checked cap) a.fields
  else .done []

def reader (a : Ready entry cap L C g) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (bulk : Bool) : Reader (List (List T)) :=
  (NarrowRationalReaderReachedCm.census rh grh g.head.request bulk a.field 0 (fuel g.head.request.s)).bind
    (finish a rh grh bulk)

theorem reached (a : Ready entry cap L C g) {word tail : List Bool} {ys : List (List T)} {w : Stream}
    (fair : Draw.Covers w 0 word) (read : (reader a rh grh bulk).read word=some (ys,tail)) :
    ∃ first last,word=(first++last)++tail ∧ Nonempty (Read entry bulk cap L C rh grh g w first last ys) := by
  simp only [reader,execute_bind] at read
  cases rational : (NarrowRationalReaderReachedCm.census rh grh g.head.request bulk a.field 0
      (fuel g.head.request.s)).read word with
  | none => simp [rational] at read
  | some result =>
    obtain ⟨answers,rest⟩ := result
    simp only [rational] at read
    obtain ⟨first,eq,len,actual⟩ := NarrowRationalReaderReachedCm.observed (by simp) rational
    rw [eq] at fair
    obtain ⟨firstCovered,restCovered⟩ := Draw.covers_append.mp fair
    have after : Draw.Covers (Fair.drop first.length w) 0 rest :=
      (Fair.covers_drop _ _ _ _).mpr (by simpa only [Nat.add_zero,Nat.zero_add] using restCovered)
    let source : Rational entry bulk cap L C rh grh g w first :=
      ⟨a.context,a.field,answers,a.same,a.ready,a.stock,a.counts,a.slots,len,firstCovered,actual⟩
    have scan := NarrowPaidRationalCensusCm.full a.ready a.stock a.counts a.slots len actual
    have accepted := (NarrowGroupedStripRationalTranscriptCm.Scan.project a.ready scan).2
    simp only [finish,dif_pos accepted] at read
    have exactRead : (NarrowAlgebraicReaderReachedCm.allFields rh grh source.paid.paid a.fields).read rest=
        some (ys,tail) := read
    obtain ⟨last,remain,ran⟩ := NarrowAlgebraicReaderReachedCm.batch_reached after exactRead
    exact ⟨first,last,by rw [eq,remain,List.append_assoc],⟨⟨source,a.fields,a.templates,a.widths,ran⟩⟩⟩

end NarrowOneGroupReaderCm

#print axioms NarrowOneGroupReaderCm.reached
