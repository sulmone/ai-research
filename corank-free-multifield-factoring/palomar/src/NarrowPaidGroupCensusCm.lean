/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowPaidRationalCensusCm
public import NarrowUniformGroupWorkCm

@[expose] public section

/-! Wire the fully priced rational census into the literal algebraic
batch and into the retained grouped queue. Every group reads its actual
remaining fair suffix and keeps its original field templates. -/
noncomputable section
namespace NarrowPaidGroupCensusCm

open BitTape BitXCode
open NarrowAddressRunsCm (Group joined requests)
open NarrowCensusFieldsScreenCm (Field)
open NarrowGroupedStripGenerateCm (census)
open NarrowGroupedStripTranscriptCm (Census clearCap)
open NarrowCarrierRankWalkCm (fuel rawBudget)
open NarrowUniformPaidScanCm (FieldRoom Batch)
open NarrowUniformGroupWorkCm (ReadGroup)
open NarrowActualCensusChargesCm (perField)
open NarrowRationalCarrierWidthCm (room)
open NarrowRationalCallbackFareCm (fare)
open FifthOwnRationalPopulation (rationalCutoff)

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 7000000

variable {N : ℕ} {entry : T} {bulk : Bool} {cap L C : ℕ}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

structure Rational (entry : T) (bulk : Bool) (cap L C : ℕ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (g : Group N) (w : Stream) (first : List Bool) where
  context : T
  field : ℕ
  answers : List (Option (T×T))
  same : g.head.ctx=.pair (num field) context
  ready : Trial.Ok entry (.pair (num field) context) g.head.request L
  stock : g.head.request.params.y ≤ rationalCutoff N
  counts : (fuel g.head.request.s).size ≤ C
  slots : cap.size ≤ C
  full : answers.length=fuel g.head.request.s
  fair : Draw.Covers w 0 first
  read : NarrowPaidRationalCensusCm.ReadCensus rh grh g.head.request bulk field 0 answers first

def Rational.paid {g : Group N} {w : Stream} {first : List Bool}
    (r : Rational entry bulk cap L C rh grh g w first) : Census entry bulk cap g w first :=
  census g entry r.context bulk r.field L (fare entry bulk N L C) cap w r.same r.ready
    (NarrowPaidRationalCensusCm.full r.ready r.stock r.counts r.slots r.full r.read) r.full r.fair

structure Read (entry : T) (bulk : Bool) (cap L C : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (g : Group N) (w : Stream) (first last : List Bool) (ys : List (List T)) where
  rational : Rational entry bulk cap L C rh grh g w first
  fields : List (Field entry g.head.request)
  templates : fields.map Field.template=g.raw
  widths : ∀ f∈fields,FieldRoom L f
  algebraic : Batch entry g.head.request rh grh rational.paid.paid fields ys (Fair.drop first.length w) last

def Read.group {g : Group N} {w : Stream} {first last : List Bool} {ys : List (List T)}
    (a : Read entry bulk cap L C rh grh g w first last ys) : ReadGroup entry bulk cap L rh grh g w first last ys :=
  let r := a.rational
  ⟨r.context,r.field,L,fare entry bulk N L C,r.answers,r.same,r.ready,
    NarrowPaidRationalCensusCm.full r.ready r.stock r.counts r.slots r.full r.read,
    r.full,r.fair,le_rfl,a.fields,a.templates,a.widths,a.algebraic⟩

inductive Actual (entry : T) (bulk : Bool) (cap L C rawRoom : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    List (Group N)→List Cell→Stream→List Bool→ℕ→Prop
  | done (w : Stream) : Actual entry bulk cap L C rawRoom rh grh [] [] w [] 0
  | next {g : Group N} {gs : List (Group N)} {ys : List (List T)} {out : List Cell}
      {w : Stream} {first last later : List Bool} {wire : ℕ}
      (head : Read entry bulk cap L C rh grh g w first last ys)
      (raw : rawBudget g.head.request.s.V g.head.request.s.q ≤ rawRoom)
      (tail : Actual entry bulk cap L C rawRoom rh grh gs out (Fair.drop (first++last).length w) later wire) :
      Actual entry bulk cap L C rawRoom rh grh (g::gs) (out++NarrowCensusFieldsCm.archives ys) w ((first++last)++later)
        (NarrowReachedGroupBillsCm.opening g.head.ctx g.head.request cap g.raw
          (clearCap g cap head.rational.paid.answers ys (requests cap gs))+wire)

theorem projected {rawRoom : ℕ} {gs : List (Group N)} {out : List Cell} {w : Stream} {bits : List Bool}
    {wire : ℕ} (seen : Actual entry bulk cap L C rawRoom rh grh gs out w bits wire) :
    ∃ rational,NarrowUniformGroupWorkCm.Trace entry bulk cap L rh grh gs out w bits rational wire ∧
      rational ≤ gs.length*(rawRoom*(fare entry bulk N L C+2)) := by
  induction seen with
  | done w => exact ⟨0,.done w,by simp⟩
  | @next g gs ys out w first last later wire head raw tail ih =>
    obtain ⟨paid,rest,charged⟩ := ih
    have rank : fuel g.head.request.s ≤ rawRoom := (min_le_right _ _).trans raw
    have firstCost := Nat.mul_le_mul_right (fare entry bulk N L C+2) rank
    refine ⟨_,.next head.group rest,?_⟩
    rw [List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add firstCost charged).trans_eq (Nat.add_comm _ _)

theorem reached {rawRoom : ℕ} {gs : List (Group N)} {out prior : List Cell} {w : Stream} {bits : List Bool}
    {wire : ℕ} (seen : Actual entry bulk cap L C rawRoom rh grh gs out w bits wire) :
    ∃ work,(NarrowGroupQueueCm.block entry bulk).Exec
      (NarrowGroupQueueCm.start (requests cap gs) prior)
      (NarrowGroupQueueCm.start [] (out++prior)) bits (work+1) ∧ Draw.Covers w 0 bits ∧
      work ≤ gs.length*(rawRoom*(fare entry bulk N L C+2))+wire+
        (joined gs).length*perField cap (room N L) L (NarrowUniformCarrierFareCm.fare entry N L (room N L)) := by
  obtain ⟨rational,trace,bound⟩ := projected seen
  obtain ⟨work,paid,price⟩ := NarrowUniformGroupWorkCm.projected trace
  obtain ⟨ran,cover⟩ := NarrowGroupedStripQueueCm.reached prior paid
  exact ⟨work,ran,cover,price.trans (Nat.add_le_add_right (Nat.add_le_add_right bound _) _)⟩

end NarrowPaidGroupCensusCm

#print axioms NarrowPaidGroupCensusCm.projected
#print axioms NarrowPaidGroupCensusCm.reached
