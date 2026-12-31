/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenReportSafetyCm
public import RoughFieldProbeComposition
public import Wave3FReaderFair
import all RoughFieldProbeComposition
import all ConfigurablePrivateSupplyCm

@[expose] public section

/-! The ten paid screens are a single stopped reader. The uniform
per-residual report bound gives a rejection bound on that very reader
for each represented norm, even though later cofactors are adaptive. -/
noncomputable section
namespace TenScreenReaderRiskCm

open FairStoppedSuffix (Reader)
open Filter
open MainPrivateScreenReports (State)
open ConfigurablePrivateScreensCm (Window advance)
open ConfigurablePrivateSupplyCm (Filled window_pass)
open ConfigurablePrivateScreenReaderCm (reader reportReader)
open TenScreenReportSafetyCm (fail debit report_risk)
open TenScreenNumericCm (window)
open TenScreenNumericSupplyCm (represented_supply)
open KalaiClassLaw (Reduced)
open Wave3GPrivateTenMask (Mask represented)
open private ConfigurablePrivateSupplyCm.rough_advance ConfigurablePrivateSupplyCm.exhausted
  from ConfigurablePrivateSupplyCm

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {N a : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

def rejected (out : Option (State a)) : ℝ := if out.isSome then 0 else 1

private theorem reject_le_one (r : Reader (Option (State a))) :
    r.mean rejected ≤ 1 := by
  rw [← Reader.mean_const r 1]
  apply RoughFieldProbeComposition.mean_mono_reached
  intro out _
  cases out <;> simp [rejected]

private theorem last_finishes (s : State a) (j : Window) (report : SmallPart.Tree s.remaining)
    (safe : SmallPart.safe j.target report)
    (allBelow : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ j.target) :
    (advance s j.target report).remaining = 1 :=
  ConfigurablePrivateSupplyCm.exhausted (ConfigurablePrivateSupplyCm.rough_advance s j report safe)
    allBelow

theorem scan_risk (windows : List Window) (s : State a) (last : Window)
    (isLast : windows.getLast? = some last)
    (filled : ∀ j ∈ windows, Filled a j)
    (allBelow : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ last.target)
    (ε : ℝ) (eps : 0 ≤ ε)
    (safeReports : ∀ j ∈ windows, ∀ s' : State a,
      (reportReader rh grh N j s').mean (fail j.target) ≤ ε) :
    (reader rh grh N windows s).mean rejected ≤ (windows.length : ℝ) * ε := by
  induction windows generalizing s with
  | nil => cases isLast
  | cons j rest ih =>
    rw [reader, Reader.mean_bind]
    let r := reportReader rh grh N j s
    let bound := (rest.length : ℝ) * ε
    have boundPos : 0 ≤ bound := by unfold bound; positivity
    have paid := safeReports j List.mem_cons_self s
    have head (report : SmallPart.Tree s.remaining) :
        (if j.passed (advance s j.target report) then reader rh grh N rest (advance s j.target report)
          else Reader.done none).mean rejected ≤ fail j.target report + bound := by
      by_cases safe : SmallPart.safe j.target report
      · have pass := window_pass s j report safe (filled j List.mem_cons_self)
        rw [ite_eq_left pass, fail, ite_eq_left safe, zero_add]
        cases rest with
        | nil =>
          have same : j = last := Option.some.inj isLast
          subst last
          have complete := last_finishes s j report safe allBelow
          simp [reader, complete, Reader.mean, rejected, bound]
        | cons t ts =>
          have lastRest : (t :: ts).getLast? = some last := by simpa using isLast
          exact ih (advance s j.target report) lastRest
            (fun w mem => filled w (List.mem_cons_of_mem _ mem))
            (fun w mem => safeReports w (List.mem_cons_of_mem _ mem))
      · rw [fail, ite_eq_right safe]
        exact (reject_le_one _).trans (le_add_of_nonneg_right boundPos)
    calc
      _ ≤ r.mean (fun report => fail j.target report + bound) :=
        RoughFieldProbeComposition.mean_mono_reached _ _ _ (fun report _ => head report)
      _ = r.mean (fail j.target) + bound := by rw [Reader.mean_add, Reader.mean_const]
      _ ≤ (ε + bound) := add_le_add paid le_rfl
      _ = _ := by simp [bound, List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- For each represented norm the actual ten-screen reader loses at most
ten times the uniform dyadic report error. -/
theorem represented_scan_risk (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fibres : GuardedCantorRecognition.PublishedFibres)
    {c : ℝ} (confidence : 0 < c) (models : FastEllipticTargetOnly.TargetTriples c) :
    ∀ᶠ N : ℕ in atTop, ∀ (mask : Mask N) (z : Reduced N), z ∈ represented mask →
      ∀ s : State z.a, (reader rh grh N (List.ofFn (window N)) s).mean rejected ≤ 10 * debit N := by
  filter_upwards [represented_supply, report_risk rh grh fibres confidence models] with N supply reports
  intro mask z found s
  have good := supply mask z found
  have last : (List.ofFn (window N)).getLast? = some (window N (9 : Fin 10)) := by
    simp [List.getLast?_eq_getElem?]
  have paid : ∀ j ∈ List.ofFn (window N), ∀ s' : State z.a,
      (reportReader rh grh N j s').mean (fail j.target) ≤ debit N := by
    intro j seen s'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp seen
    exact reports mask z found i s'
  have filled : ∀ j ∈ List.ofFn (window N), Filled z.a j := by
    intro j seen
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp seen
    exact good.filled i
  have risk := scan_risk _ s _ last filled good.bounded (debit N) (by unfold debit; positivity) paid
  simpa using risk

/-- The reader bound applies to the measurable failure event on the
original fair stream used by the physical controller. -/
theorem represented_stream_risk (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fibres : GuardedCantorRecognition.PublishedFibres)
    {c : ℝ} (confidence : 0 < c) (models : FastEllipticTargetOnly.TargetTriples c) :
    ∀ᶠ N : ℕ in atTop, ∀ (mask : Mask N) (z : Reduced N), z ∈ represented mask →
      ∀ s : State z.a, BitZFair.law.real (Wave3FReaderFair.event
        (reader rh grh N (List.ofFn (window N)) s) (fun out => !out.isSome)) ≤ 10 * debit N := by
  filter_upwards [represented_scan_risk rh grh fibres confidence models] with N bound
  intro mask z found s
  rw [Wave3FReaderFair.fair_probability]
  have exactPay : (fun out : Option (State z.a) => if !out.isSome then (1 : ℝ) else 0) = rejected := by
    funext out
    cases out <;> rfl
  rw [exactPay]
  exact bound mask z found s

end TenScreenReaderRiskCm

#print axioms TenScreenReaderRiskCm.represented_scan_risk
#print axioms TenScreenReaderRiskCm.represented_stream_risk
