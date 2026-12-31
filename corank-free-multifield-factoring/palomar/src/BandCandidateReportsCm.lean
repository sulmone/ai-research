/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandCandidateCm
import all BandPointCm

@[expose] public section

/-! The emitted job trees are fed to the actual Brown report readers.
Only the report reads and their already established mathematical guards
are premises of the reached screen compositions. -/
noncomputable section
namespace BandCandidateReportsCm

open BitTape BitXCode
open TreeIO (state)
open BitYSource.Rank (Request)
open BitPrivatePointInput (acceptTest)
open FifthPrintedGateWiring (Report)

variable {N : ℕ}

noncomputable def rationalJob (bulk : Bool) (R : Request N) (v : ℕ × ℕ) : BandParentCm.Job :=
  ⟨⟨false, N, R.params.base, R.params.y, BandCandidateCm.rational R.s.Q R.s.r v⟩,
    if bulk then 1 else R.s.q⟩

noncomputable def algebraicJob (R : Request N) (v : ℕ × ℕ) : BandScreenCm.Request :=
  ⟨R.params.fast, N, R.params.base, R.params.Y, BitPrivateInternalInput.norm R.F v⟩

noncomputable def anchorJob (R : Request N) (v : ℕ × ℕ) : ModularAnchorCm.Anchor :=
  ⟨⟨algebraicJob R v, R.s.q⟩, v.1, v.2, R.s.slope⟩

noncomputable def input (R : BandScreenCm.Request) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :=
  BitYSource.read rh grh R.fast R.N R.base R.cutoff R.cofactor

theorem source_parent (R : Request N) {v : ℕ × ℕ} (s : ZMod R.s.q)
    (qpos : 0 < R.s.q) (unit : IsUnit (R.s.Q : ZMod R.s.q))
    (slope : s = (R.s.r : ZMod R.s.q) * (R.s.Q : ZMod R.s.q)⁻¹)
    (inside : v ∈ FifthChildRationalPopulation.rawBox R.s.q R.s.M R.s.V R.s.Q R.s.r s) :
    (rationalJob false R v).valid = true := by
  obtain ⟨_, positive, _, _, congruent, _⟩ := Finset.mem_filter.mp inside
  apply (BandParentCm.Job.valid_iff _).mpr
  refine ⟨qpos, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  change ((R.s.r * v.2 - R.s.Q * v.1 : ℕ) : ZMod R.s.q) = 0
  rw [Nat.cast_sub positive.le, Nat.cast_mul, Nat.cast_mul, congruent, ← mul_assoc, slope]
  have denom : (R.s.Q : ZMod R.s.q) * ((R.s.r : ZMod R.s.q) * (R.s.Q : ZMod R.s.q)⁻¹) =
      (R.s.r : ZMod R.s.q) := by
    rw [mul_left_comm, ZMod.mul_inv_of_unit _ unit, mul_one]
  rw [denom, sub_self]

theorem bulk_parent (R : Request N) {v : ℕ × ℕ} (s : ZMod R.s.q)
    (representative : s.val = R.s.slope) (prime : R.s.q.Prime)
    (inside : v ∈ FifthChildRationalPopulation.rawBox R.s.q R.s.M R.s.V R.s.Q R.s.r s)
    (root : FieldIncidences.isRoot R.F R.s.q R.s.slope) :
    (anchorJob R v).matched = true ∧ (anchorJob R v).job.valid = true := by
  let _ : Fact R.s.q.Prime := ⟨prime⟩
  obtain ⟨_, _, _, _, congruent, denominator⟩ := Finset.mem_filter.mp inside
  have same : ((v.1 : ZMod R.s.q) = (v.2 * R.s.slope : ℕ)) := by
    rw [Nat.cast_mul, ← representative, ZMod.natCast_zmod_val, mul_comm]
    exact congruent
  have natural : v.1 % R.s.q = v.2 * R.s.slope % R.s.q := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val same
  have qpos := prime.pos
  have slope_eq : FieldIncidences.slope R.s.q v = R.s.slope := by
    have unit : IsUnit (v.2 : ZMod R.s.q) :=
      (ZMod.isUnit_iff_coprime v.2 R.s.q).mpr (prime.coprime_iff_not_dvd.mpr denominator).symm
    unfold FieldIncidences.slope
    rw [congruent, mul_assoc, ZMod.mul_inv_of_unit _ unit, mul_one, representative]
  have dvd := (FieldIncidences.rootAtSlope R.F v (prime.coprime_iff_not_dvd.mpr denominator).symm).mpr
    (slope_eq.symm ▸ root)
  refine ⟨?_, (BandParentCm.Job.valid_iff _).mpr ⟨qpos, ?_⟩⟩
  · simp only [anchorJob, ModularAnchorCm.Anchor.matched, Bool.and_eq_true]
    exact ⟨decide_eq_true qpos, decide_eq_true natural⟩
  · simpa only [anchorJob, algebraicJob, BitPrivateInternalInput.norm_eq] using dvd

private theorem unmarked (R : Request N) (v : ℕ × ℕ) : (rationalJob true R v).valid = true :=
  ((rationalJob true R v).valid_iff).mpr ⟨by change 0 < (1 : ℕ); decide, one_dvd _⟩

/-- Two actual report reads suffice for the source screen. Each is
called on its exact cofactor and retains the chronological bit suffix. -/
theorem source_reports (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (R : Request N) (v : ℕ × ℕ) (valid : (rationalJob false R v).valid = true)
    {bits rest tail : List Bool} {rat alg : Report}
    (rr : input (rationalJob false R v).quotient rh grh bits = some (rat, rest))
    (aa : input (algebraicJob R v) rh grh rest = some (alg, tail))
    (pass : acceptTest (rationalJob false R v).quotient.cutoff (rationalJob false R v).quotient.cofactor rat.factors = true) :
    ∃ used work, bits = used ++ tail ∧
      BandPointCm.source.Exec (state (BandCandidateCm.splitJobs false R v) true)
        (state (.pair (BandScreenCm.result (rationalJob false R v).quotient rat)
          (BandScreenCm.result (algebraicJob R v) alg)) false) used work := by
  obtain ⟨u, first, ratRun⟩ := BandParentCm.reached rh grh (rationalJob false R v) valid rr
  obtain ⟨w, second, algRun⟩ := BandScreenCm.reached rh grh (algebraicJob R v) aa
  have marked : BandScreenCm.result (rationalJob false R v).quotient rat =
      .pair (.bit true) (ScreenReport.output rat) := by
    unfold BandScreenCm.result
    rw [pass]
  rw [marked] at ratRun ⊢
  exact ⟨u ++ w, _, by rw [first, second, List.append_assoc],
    BandPointCm.both_reached _ ratRun algRun⟩

/-- The bulk screen uses an ordinary rational report, the modular-root
guard, and a report on the full quotient by the marked algebraic prime. -/
theorem bulk_reports (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (R : Request N) (v : ℕ × ℕ) (matched : (anchorJob R v).matched = true)
    (valid : (anchorJob R v).job.valid = true)
    {bits rest tail : List Bool} {rat alg : Report}
    (rr : input (rationalJob true R v).quotient rh grh bits = some (rat, rest))
    (aa : input (anchorJob R v).job.quotient rh grh rest = some (alg, tail))
    (pass : acceptTest (rationalJob true R v).quotient.cutoff (rationalJob true R v).quotient.cofactor rat.factors = true) :
    ∃ used work, bits = used ++ tail ∧
      BandPointCm.anchor.Exec (state (BandCandidateCm.splitJobs true R v) true)
        (state (.pair (BandScreenCm.result (rationalJob true R v).quotient rat)
          (BandScreenCm.result (anchorJob R v).job.quotient alg)) false) used work := by
  obtain ⟨u, first, ratRun⟩ := BandParentCm.reached rh grh (rationalJob true R v) (unmarked R v) rr
  obtain ⟨w, second, algRun⟩ := BandParentCm.reached rh grh (anchorJob R v).job valid aa
  have marked : BandScreenCm.result (rationalJob true R v).quotient rat =
      .pair (.bit true) (ScreenReport.output rat) := by
    unfold BandScreenCm.result
    rw [pass]
  rw [marked] at ratRun ⊢
  have guarding := ModularAnchorCm.forwards (anchorJob R v) matched algRun
  exact ⟨u ++ w, _, by rw [first, second, List.append_assoc],
    BandPointCm.both_reached _ ratRun guarding⟩

theorem rational_rejects (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (bulk : Bool) (R : Request N) (v : ℕ × ℕ) (valid : (rationalJob bulk R v).valid = true)
    {bits tail : List Bool} {rat : Report}
    (rr : input (rationalJob bulk R v).quotient rh grh bits = some (rat, tail))
    (reject : acceptTest (rationalJob bulk R v).quotient.cutoff (rationalJob bulk R v).quotient.cofactor rat.factors = false) :
    ∃ used work, bits = used ++ tail ∧
      (BandCandidateCm.screen bulk).Exec (state (BandCandidateCm.splitJobs bulk R v) true)
        (state (BandScreenCm.result (rationalJob bulk R v).quotient rat) false) used work := by
  obtain ⟨used, split, ran⟩ := BandParentCm.reached rh grh (rationalJob bulk R v) valid rr
  have marked : BandScreenCm.result (rationalJob bulk R v).quotient rat =
      .pair (.bit false) (ScreenReport.output rat) := by
    unfold BandScreenCm.result
    rw [reject]
  rw [marked] at ran ⊢
  cases bulk
  · exact ⟨used, _, split, BandPointCm.rational_rejects _ ran⟩
  · exact ⟨used, _, split, BandPointCm.rational_rejects _ ran⟩

end BandCandidateReportsCm

#print axioms BandCandidateReportsCm.source_parent
#print axioms BandCandidateReportsCm.bulk_parent
#print axioms BandCandidateReportsCm.source_reports
#print axioms BandCandidateReportsCm.bulk_reports
#print axioms BandCandidateReportsCm.rational_rejects
