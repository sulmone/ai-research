/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalReachedMainSourceCm
public import FreshAddressTapeCm

@[expose] public section

/-! The Main root's unit and geometric premises come from the existing
fresh address guard and the actual chronological accepted endpoint. -/
noncomputable section
namespace CofinalReachedMainUnitInputsCm

open BitTape Finset
open FifthIncoming
open RoughRationalPacketPrefix (Bits readFirst readBits)
open PhysicalRationalBits (primeWord offsetWord)
open PhysicalRationalAffine (affine_sound)
open GuardedPublicDependency (guardUnit)
open KalaiClassLaw (Reduced)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6500000

private theorem candidate_found {k n q : ℕ} (candidate : Bits k→Option ℕ)
    {word tail : List Bool} (found : readFirst candidate n word = some (some q,tail)) :
    ∃ a,candidate a = some q := by
  induction n generalizing word with
  | zero => cases found
  | succ n ih =>
    rw [readFirst] at found
    cases h : readBits k word with
    | none => simp only [h,Option.bind_none] at found; cases found
    | some data =>
      obtain ⟨a,rest⟩ := data
      simp only [h,Option.bind_some] at found
      cases out : candidate a with
      | none => exact ih (by simpa only [out] using found)
      | some p =>
        simp only [out,Option.some.injEq,Prod.mk.injEq] at found
        exact ⟨a,out.trans (congrArg some found.1)⟩

theorem address {N M Q r : ℕ} [NeZero N] (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {word tail : List Bool} (seen : (FreshAddressTapeCm.reader N M).read word = some (.row (Q,r),tail)) :
    Q∈fieldPrimes M ∧ r∈offsets M ∧ IsUnit (Q:ZMod N) := by
  rw [FreshAddressTapeCm.reader,RoughRationalPacketPrefix.read_eq] at seen
  unfold RoughRationalPacketPrefix.run at seen
  cases raw : readFirst (primeWord NativeLiteralPrimeTest.test M) (N.size^3) word with
  | none => simp only [raw,Option.bind_none] at seen; cases seen
  | some step =>
    obtain ⟨address,rest⟩ := step
    cases address with
    | none => simp only [raw,Option.bind_some] at seen; cases seen
    | some p =>
      simp only [raw,Option.bind_some] at seen
      obtain ⟨bits,prime⟩ := candidate_found _ raw
      have field : p∈fieldPrimes M := by
        unfold primeWord at prime
        cases shaped : PhysicalRationalAffine.affine (3*M/4) M
            (NativeProbeFairBits.decode _ bits) with
        | none => rw [shaped] at prime; cases prime
        | some value =>
          rw [shaped] at prime
          by_cases rank : NativeLiteralPrimeTest.test value = true
          · simp only [Option.filter,rank,ite_true,Option.some.injEq] at prime
            subst value
            exact mem_filter.mpr ⟨affine_sound _ _ _ shaped,
              (NativeLiteralPrimeTest.correct rh grh p).mp rank⟩
          · simp [Option.filter,rank] at prime
      cases unit : guardUnit (p:ZMod N) with
      | error failed =>
        rw [unit] at seen
        cases failed <;> cases seen
      | ok good =>
        rw [unit] at seen
        cases suffix : readFirst (offsetWord M) (N.size^2) rest with
        | none => simp only [suffix,Option.map_none] at seen; cases seen
        | some next =>
          obtain ⟨ord,leftover⟩ := next
          cases ord with
          | none => simp only [suffix,Option.map_some] at seen; cases seen
          | some shift =>
            obtain ⟨off,read⟩ := candidate_found _ suffix
            have offset : shift∈offsets M := affine_sound _ _ _ read
            simp only [suffix,Option.map_some] at seen
            cases seen
            exact ⟨field,offset,good.property ▸ good.val.isUnit⟩

theorem endpoint {N : ℕ} {I J : Reduced N} {row : PrivateChronological.Row N}
    (accepted : BitTape.Private.Endpoint.result I J=.accepted row) :
    PrivateChronological.guard N row.endpoint.a=none := by
  unfold BitTape.Private.Endpoint.result PrivateChronological.step PrivateChronological.stepCore at accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · cases accepted
      assumption

end CofinalReachedMainUnitInputsCm

#print axioms CofinalReachedMainUnitInputsCm.address
#print axioms CofinalReachedMainUnitInputsCm.endpoint
