/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenReaderRiskCm
public import BitGenusVerifiedHandoff
public import BitEllipticCMTrace
import all BitGenusVerifiedHandoff
import all BitEllipticCMTrace

@[expose] public section

/-! Specialize the configurable ten-screen risk to Brown's verified
genus-two fibres and ordinary elliptic target model. -/
noncomputable section
namespace TenScreenVerifiedRiskCm

open Filter
open FairStoppedSuffix (Reader)
open MainPrivateScreenReports (State)
open TenScreenNumericCm (window)
open ConfigurablePrivateScreenReaderCm (accepted reader)
open Wave3GPrivateTenMask (Mask represented)
open KalaiClassLaw (Reduced)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

private theorem accepted_event {a N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (windows : Fin 10 → ConfigurablePrivateScreensCm.Window) (s : State a) :
    accepted rh grh N windows s =
      Wave3FReaderFair.event (reader rh grh N (List.ofFn windows) s) Option.isSome := by
  ext w
  let run := reader rh grh N (List.ofFn windows) s
  let coins := BitZFair.readPrefix run.depth w
  obtain ⟨out, tail, read⟩ := Wave3FReaderFair.ready run coins
    (by simp [coins, BitZFair.readPrefix])
  change (∃ o t, run.read coins = some (some o, t)) ↔
    ((run.read coins).map (fun a => a.1.isSome)).getD false = true
  rw [read]
  cases out <;> simp

/-- On the same fair stream read by the mounted controller, the ten
screens accept any represented norm with all but dyadic error under
RH and character GRH. -/
theorem represented_acceptance (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (mask : Mask N) (z : Reduced N), z ∈ represented mask →
      ∀ s : State z.a,
        1 - 10 * TenScreenReportSafetyCm.debit N ≤
          BitZFair.law.real (accepted rh grh N (window N) s) := by
  let fibres := CantorPointCountFibres.publishedFibres (BitGenusVerifiedHandoff.pointCount rh grh)
  let models := BitVeluFamilyCompositeSource.target grh BitEllipticCMTrace.existence
  filter_upwards [TenScreenReaderRiskCm.represented_scan_risk rh grh fibres
    EllipticEpsteinTarget.triplePrice_pos models] with N bound
  intro mask z found s
  let r := reader rh grh N (List.ofFn (window N)) s
  rw [accepted_event, Wave3FReaderFair.fair_probability]
  have pay : (fun o : Option (State z.a) =>
      (if o.isSome then (1 : ℝ) else 0) + TenScreenReaderRiskCm.rejected o) = fun _ => 1 := by
    funext o
    cases o <;> simp [TenScreenReaderRiskCm.rejected]
  have normalization :
      r.mean (fun o => if o.isSome then 1 else 0) + r.mean TenScreenReaderRiskCm.rejected = 1 := by
    rw [← Reader.mean_add, pay, Reader.mean_const]
  have loss : r.mean TenScreenReaderRiskCm.rejected ≤ 10 * TenScreenReportSafetyCm.debit N :=
    bound mask z found s
  change _ ≤ r.mean _
  linarith only [normalization, loss]

end TenScreenVerifiedRiskCm

#print axioms TenScreenVerifiedRiskCm.represented_acceptance
