/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MixedExpandedFlagsCm
public import ReachedSignedEndpointCm
public import CorrectedArchiveFrameCm
public import PairedBandTargetQueueCm
import all ReachedSignedEndpointCm
import all ExpandedSignedParityCm

@[expose] public section

/-! The expanded matrix keeps rational and algebraic labels disjoint.
Its validated reply makes the selected signed exponents even. -/
noncomputable section
namespace SelectedPeeledParityCm

open BitTape
open FifthSignedSourceWord (RationalKey)
open Wave3GCRTParityLabels (Column code rational isAlgebraic)
open PhysicalSignedPeelingCm (Row StampedAtom)
open ExpandedSignedSplitCm (rationalPart)
open PrintedPublicMatrixLayout (exponentVector exponentCoordinate)
open SelectedRationalRootsCm (selectedEntries)
open SparseSequentialProducts (coordinates)
open ExpandedLedgerSurveyCm (Record rows)
open private chosenMap chosenIndices from ReachedSignedEndpointCm
open scoped Classical BigOperators

set_option maxRecDepth 28000
set_option maxHeartbeats 5200000

def ArchiveOnly : CorrectedPrivateSurveyCm.Public → Prop
  | .archive req _ _ => ∀ e ∈ req.other, isAlgebraic e.1
  | .terminal .. => True

theorem paired_only {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {w ws old new report tags coins work}
    (trace : PairedBandTargetQueueCm.Trace s is w ws old new report tags coins work)
    (valid : ∀ r ∈ old, ArchiveOnly r) : ∀ r ∈ new, ArchiveOnly r := by
  induction trace with
  | done => exact valid
  | next hit _ _ ih =>
    apply ih
    cases hit with
    | hit src bulk unread q shell same matched sw bw sf bf sb bb ran =>
      intro r seen
      rcases List.mem_append.mp seen with prior | added
      · exact valid r prior
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at added
        rcases added with rfl | rfl
        · exact CorrectedArchiveFrameCm.archive_only src
        · exact CorrectedArchiveFrameCm.archive_only bulk
    | exhausted ran => exact valid

theorem flags_only {c : MixedExpandedFlagsCm.Resident} {atoms flags used}
    (trace : MixedExpandedFlagsCm.Trace c atoms flags used)
    (known : ∀ r ∈ c.archive, ArchiveOnly r) : ∀ e ∈ flags, isAlgebraic e.1 := by
  induction trace with
  | done => simp
  | main before field ready tail ih =>
    intro e seen
    exact (List.mem_append.mp seen).elim MainExpandedAtomParityCm.only (ih e)
  | wide after later field ready tail ih =>
    intro e seen
    exact (List.mem_append.mp seen).elim MainExpandedAtomParityCm.only (ih e)
  | narrow ready tail ih =>
    intro e seen
    rcases List.mem_append.mp seen with now | later
    · have row := known _ (List.mem_of_getElem? ready.archived)
      unfold MixedExpandedFlagsCm.Narrow.flags PairedArchiveParityOrdinalCm.flags at now
      split at now
      · cases now
      · exact row e now
    · exact ih e later

theorem row_exact (r : Row StampedAtom) (original : BitXCode.T) (keep : Bool)
    (other : List (SparseParityRuns.Entry Column)) (only : ∀ e ∈ other, isAlgebraic e.1)
    (k : RationalKey) :
    code (rational k) ∈ ExpandedRelationParityCm.codes
      (ExpandedSignedParityCm.expanded r original keep (MainExpandedFlagsCm.terms other)
        (fun _ x => MainExpandedFlagsCm.terms_positive _ x)) ↔
        (exponentVector (rationalPart r.entries) k : ZMod 2) ≠ 0 := by
  have positive := (Wave3GCRTParityLabels.code_positive (rational k)).ne'
  let result := ExpandedSignedParityCm.expanded r original keep (MainExpandedFlagsCm.terms other)
    (fun _ x => MainExpandedFlagsCm.terms_positive _ x)
  have exactKey : code (rational k) ∈ ExpandedRelationParityCm.keys result ↔
      (exponentVector (rationalPart r.entries) k : ZMod 2) ≠ 0 := by
    rw [ExpandedRelationParityCm.keys, SparseParityRuns.mem_flags _ Function.injective_id]
    change SparseParityRuns.weight id (code (rational k))
      (ExpandedSignedParityCm.rationalTerms (rationalPart r.entries) ++ MainExpandedFlagsCm.terms other) ≠ 0 ↔ _
    have separate : SparseParityRuns.weight id (code (rational k))
        (MainExpandedFlagsCm.terms other) = 0 := by
      simpa only [SparseParityRuns.weight, MainExpandedFlagsCm.terms, List.map_map, Function.comp_def, id_eq]
        using Wave3GCRTParityLabels.other_weight_zero k other only
    simp only [SparseParityRuns.weight, List.map_append, List.sum_append] at separate ⊢
    rw [separate, add_zero]
    change SparseParityRuns.weight id (code (rational k)) (ExpandedSignedParityCm.rationalTerms (rationalPart r.entries)) ≠ 0 ↔ _
    rw [ExpandedSignedParityCm.rational_weight]
  cases keep
  · exact exactKey
  · change code (rational k) ∈ 0 :: ExpandedRelationParityCm.keys result ↔ _
    rwa [List.mem_cons, or_iff_right positive]

theorem kernel (rs : List Record) (source : Fin (rows rs).length → Row StampedAtom)
    (dep : Fin (rows rs).length → ZMod 2) (null : (PrivateLedgerColumnCm.matrix (rows rs)).transpose.mulVec dep = 0)
    (exactRows : ∀ i key, code (rational key) ∈ (rows rs).get i ↔
      (exponentVector (rationalPart (source i).entries) key : ZMod 2) ≠ 0) :
    ∀ k, Even (exponentVector (selectedEntries ((List.finRange (rows rs).length).map
      (fun i => rationalPart (source i).entries)) (some (coordinates dep))) k) := by
  intro k
  let choose := (Finset.univ : Finset (Fin (rows rs).length)).filter (fun i => dep i=1)
  let e := fun i => exponentVector (rationalPart (source i).entries) k
  have indicator : (fun i => if i ∈ choose then (1:ZMod 2) else 0) = dep := by
    funext i
    rcases BitYSparseCode.bits_cases (dep i) with off | on
    · simp [choose,off]
    · simp [choose,on]
  have paid := Wave3GCRTParityMatrix.kernel_even (rows rs) k e (fun i => exactRows i k) choose (by rwa [indicator])
  rw [selectedEntries, chosenMap]
  change Even (exponentVector ((Pick.chosen (List.finRange (rows rs).length) (coordinates dep)).map
    (fun i => rationalPart (source i).entries)).flatten k)
  rw [chosenIndices]
  let xs := (List.finRange (rows rs).length).filter (fun i => decide (dep i=1))
  have sum (ys : List (Fin (rows rs).length)) :
      exponentVector (ys.map (fun i => rationalPart (source i).entries)).flatten k = (ys.map e).sum := by
    simp only [exponentCoordinate, FifthRationalLedger.exponent, e]
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons, ih]
  rw [sum, ← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
  have same : xs.toFinset = choose := by
    ext i
    simp [xs,choose]
  change Even (∑ i ∈ xs.toFinset, e i)
  rwa [same]

end SelectedPeeledParityCm

#print axioms SelectedPeeledParityCm.paired_only
#print axioms SelectedPeeledParityCm.flags_only
#print axioms SelectedPeeledParityCm.kernel
