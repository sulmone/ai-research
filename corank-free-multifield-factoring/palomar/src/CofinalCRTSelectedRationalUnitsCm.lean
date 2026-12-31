/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalCRTPeeledAtomSupportCm
import all ReachedSignedEndpointCm

@[expose] public section

/-! The selected rational evaluation sees only signed rational keys
of rows picked by the exact solver reply. -/
noncomputable section
namespace CofinalCRTSelectedRationalUnitsCm

open BitTape
open NativeMixedLedger (Family FieldSlot)
open PrivateMixedDriverTailCm (Ledger)
open FifthSignedSourceWord (RationalKey)
open SelectedRationalRootsCm (chosen)
open ExpandedSignedSplitCm (rationalPart)
open ReachedSignedEvaluatorCm (signed)
open PrivateMixedRationalTailCm (picked)
open private chosenMap from ReachedSignedEndpointCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 8000000

theorem source {N : ℕ} (l : Ledger N) (reply : Pick.Answer) (key : RationalKey) (power : ℤ)
    (seen : (key,power)∈signed (picked l.signed reply)) :
    ∃ r∈chosen l.retained reply,(Sum.inl key,power)∈(PrivateMixedLedgersCm.result r).entries := by
  obtain ⟨slot,selectedRow,onRow⟩ := List.mem_flatMap.mp seen
  unfold picked ReachedSignedEvaluatorCm.picked ReachedSignedRationalArchiveCm.rows
    PrivateMixedDriverTailCm.Ledger.signed at selectedRow
  rw [List.map_map,chosenMap] at selectedRow
  obtain ⟨r,present,rfl⟩ := List.mem_map.mp selectedRow
  change (key,power)∈rationalPart (PrivateMixedLedgersCm.result r).entries at onRow
  obtain ⟨entry,found,decoded⟩ := List.mem_filterMap.mp onRow
  obtain ⟨symbol,exponent⟩ := entry
  cases symbol with
  | inl label =>
    have eq : (label,exponent)=(key,power) := Option.some.inj decoded
    cases eq
    exact ⟨r,present,found⟩
  | inr atom => cases decoded

theorem assembled {N k : ℕ} [NeZero N] (F : Family N k) (l : Ledger N) (reply : Pick.Answer)
    (unitQ : ∀ j : FieldSlot k,IsUnit ((F.proposal j).Q:ZMod N))
    (prime : ∀ r∈chosen l.retained reply,∀ p e,(Sum.inl (.prime p),e)∈
      (PrivateMixedLedgersCm.result r).entries → p.Prime)
    (cutoff : ℕ) (bounded : ∀ r∈chosen l.retained reply,∀ p e,(Sum.inl (.prime p),e)∈
      (PrivateMixedLedgersCm.result r).entries → p≤cutoff)
    (rough : ∀ p : ℕ,p.Prime→p≤cutoff→¬p∣N) :
    ∀ e∈signed (picked l.signed reply),IsUnit (F.keyResidue e.1) := by
  rintro ⟨label,power⟩ seen
  cases label with
  | sign => exact isUnit_one.neg
  | prime p =>
    obtain ⟨r,present,found⟩ := source l reply (.prime p) power seen
    have pp := prime r present p power found
    exact (ZMod.isUnit_iff_coprime p N).mpr
      (pp.coprime_iff_not_dvd.mpr (rough p pp (bounded r present p power found)))
  | denominator j =>
    change IsUnit (F.denominator j:ZMod N)
    unfold NativeMixedLedger.Family.denominator
    split
    · exact unitQ none
    · split
      · exact unitQ (some ⟨j-1,by assumption⟩)
      · simp

end CofinalCRTSelectedRationalUnitsCm

#print axioms CofinalCRTSelectedRationalUnitsCm.source
#print axioms CofinalCRTSelectedRationalUnitsCm.assembled
