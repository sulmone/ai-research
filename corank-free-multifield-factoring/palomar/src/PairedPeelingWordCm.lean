/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedPeelingSubstitutionCm
public import Wave3GCRTParityLabels

@[expose] public section

/-! The source and bulk archives form a word for the original target.
Both atoms remain in recovery. Their matching unit ideal incidences
cancel in the combined parity row. -/
noncomputable section
namespace PairedPeelingWordCm

open BandArchiveRationalParityCm (Archive)
open FifthSignedSourceWord (RationalKey)
open PrintedPublicMatrixLayout (entriesValue)
open SignedPeelingSubstitutionCm (Key Entry value)

def word (a : Archive) : List (Entry Archive) :=
  (Wave3GCRTArchiveCorrection.entries a).map (fun e => (Sum.inl e.1, e.2)) ++ [(Sum.inr a, 1)]

def pair (source bulk : Archive) := word source ++ word bulk

private theorem local_value {G : Type} [CommGroup G] (read : Key Archive → G) (a : Archive) :
    value read (word a) =
      entriesValue (fun k => read (.inl k)) (Wave3GCRTArchiveCorrection.entries a) * read (.inr a) := by
  simp [word, value, entriesValue, List.map_append, List.prod_append, List.map_map, Function.comp_def]

private theorem pair_value {G : Type} [CommGroup G] (read : Key Archive → G) (a b : Archive) :
    value read (pair a b) = value read (word a) * value read (word b) := by
  simp [pair, value, List.map_append, List.prod_append]

def residue (N Q r : ℕ) (a : Archive) : ZMod N :=
  (a.point.1 : ZMod N)-(a.point.2 : ZMod N)*PublicAnchorGuards.point N r Q

/-- Both real archives use their original divided reports. The paired
replacement has value q, with no host-computed relation. -/
theorem replacement_value {N Q r : ℕ} (source bulk : Archive) (sourceCut bulkCut : ℕ)
    (sourceMode : source.bulk = false) (bulkMode : bulk.bulk = true)
    (field : source.field = bulk.field)
    (sourceOrder : Q*source.point.1 ≤ r*source.point.2)
    (bulkOrder : Q*bulk.point.1 ≤ r*bulk.point.2)
    (prime : source.parent.Prime) (parent : source.parent ∣ BandCandidateCm.rational Q r source.point)
    (sourceChecked : FifthPrintedGateWiring.accepts sourceCut
      ((BandCandidateCm.rational Q r source.point)/source.parent) source.rational.factors)
    (bulkChecked : FifthPrintedGateWiring.accepts bulkCut (BandCandidateCm.rational Q r bulk.point) bulk.rational.factors)
    (denominator : IsUnit (Q : ZMod N)) (target : IsUnit (source.parent : ZMod N))
    (sourceUnit : IsUnit (SmallPart.value source.rational.factors : ZMod N))
    (bulkUnit : IsUnit (SmallPart.value bulk.rational.factors : ZMod N))
    (read : Key Archive → (ZMod N)ˣ)
    (sign : (read (.inl .sign) : ZMod N) = -1)
    (denom : (read (.inl (.denominator source.field)) : ZMod N) = Q)
    (sourcePrimes : ∀ e ∈ source.rational.factors, (read (.inl (.prime e.1)) : ZMod N) = e.1)
    (bulkPrimes : ∀ e ∈ bulk.rational.factors, (read (.inl (.prime e.1)) : ZMod N) = e.1)
    (sourceAtom : (read (.inr source) : ZMod N) = residue N Q r source)
    (bulkAtom : (read (.inr bulk) : ZMod N) = residue N Q r bulk)
    (parentValue : (read (.inl (.prime source.parent)) : ZMod N) = source.parent) :
    value read (pair source bulk) = read (.inl (.prime source.parent)) := by
  apply Units.val_injective
  simp only [pair_value, local_value, Units.val_mul, sourceAtom, bulkAtom, parentValue]
  have head := Wave3GCRTArchiveCorrection.ordinary_word source sourceCut sourceMode sourceOrder prime parent
    sourceChecked denominator target sourceUnit (fun k => read (.inl k)) sign denom sourcePrimes
  have next := Wave3GCRTArchiveCorrection.bulk_word bulk bulkCut bulkMode bulkOrder bulkChecked
    denominator bulkUnit (fun k => read (.inl k)) sign (field ▸ denom) bulkPrimes
  simp only [residue, head, next, mul_one]

theorem shell_even (key : Wave3GCRTParityLabels.Column)
    (source bulk : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column))
    (sourceOnce : SparseParityRuns.weight Wave3GCRTParityLabels.code key source = 1)
    (bulkOnce : SparseParityRuns.weight Wave3GCRTParityLabels.code key bulk = 1) :
    SparseParityRuns.weight Wave3GCRTParityLabels.code key (source ++ bulk) = 0 := by
  rw [Wave3GCRTParityLabels.weight_append, sourceOnce, bulkOnce]
  decide

end PairedPeelingWordCm

#print axioms PairedPeelingWordCm.replacement_value
#print axioms PairedPeelingWordCm.shell_even
