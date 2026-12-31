/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripAlgebraicTranscriptCm
public import NarrowGroupedStripGenerateCm

@[expose] public section

/-! Assemble per-field reached algebraic reads into the typed grouped
queue, using the exact clipped census from the reached rational scan. -/
noncomputable section
namespace NarrowGroupedStripBatchCm

open BitTape BitXCode
open NarrowCensusFieldsScreenCm (Carrier Field Batch)
open NarrowGroupedStripAlgebraicTranscriptCm (Scan)
open NarrowGroupedStripTranscriptCm (Census Screens TypedTrace)
open BitYSource.Rank (Request)

set_option maxRecDepth 27500
set_option maxHeartbeats 3900000

inductive Read {N : ℕ} (e : T) (R : Request N) (paid : List (Carrier R))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    List (Field e R)→List (List T)→Stream→List Bool→Prop
  | done (w : Stream) : Read e R paid rh grh [] [] w []
  | next {f : Field e R} {rest : List (Field e R)} {ys : List T} {groups : List (List T)}
      {w : Stream} {used later : List Bool}
      (pass : Scan f rh grh paid ys w used)
      (tail : Read e R paid rh grh rest groups (Fair.drop used.length w) later) :
      Read e R paid rh grh (f::rest) (ys::groups) w (used++later)

theorem project {N : ℕ} {e : T} {R : Request N} {paid : List (Carrier R)}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {fields : List (Field e R)}
    {ys : List (List T)} {w : Stream} {coins : List Bool}
    (actual : Read e R paid rh grh fields ys w coins) :
    Batch e R paid fields ys w coins := by
  induction actual with
  | done w => exact .done w
  | next pass tail ih => exact .next (NarrowGroupedStripAlgebraicTranscriptCm.project pass) ih

theorem prepend {N : ℕ} {e : T} {bulk : Bool} {cap : ℕ} {g : NarrowAddressRunsCm.Group N}
    {gs : List (NarrowAddressRunsCm.Group N)} {w : Stream} {first last later : List Bool}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    (census : Census e bulk cap g w first) (fields : List (Field e g.head.request))
    (wire : fields.map Field.template=g.raw) {ys : List (List T)} {out : List Cell}
    (actual : Read e g.head.request census.paid rh grh fields ys (Fair.drop first.length w) last)
    (tail : TypedTrace e bulk cap gs out (Fair.drop (first++last).length w) later) :
    TypedTrace e bulk cap (g::gs) (out++NarrowCensusFieldsCm.archives ys) w ((first++last)++later) :=
  .next census ⟨fields,wire,project actual⟩ tail

end NarrowGroupedStripBatchCm

#print axioms NarrowGroupedStripBatchCm.prepend
