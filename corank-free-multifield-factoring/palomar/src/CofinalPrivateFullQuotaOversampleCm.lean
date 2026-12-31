/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateScreenCaptureCm
public import TenScreenVisitChargeCm

@[expose] public section

/-! The full ten-window quota bounds the number of actual accepted
private rows on the same raw class array. -/
noncomputable section
namespace CofinalPrivateFullQuotaOversampleCm

open BitTape Filter Finset Real IntegerInputScales
open FifthOwnRationalPopulation (timeTop)
open SmallFactorStreamedTrials (thenRead ret)
open BitTape.ScreenReport (readGate)
open MainPrivateScreenReports (State initial)
open ConfigurablePrivateScreensCm (Window scan advance)
open TenScreenNumericCm (window)
open Wave3GPrivateTenCenteredPrefix (quotaForms)
open Wave3GPrivateTenCenteredPrefixMass (prefix_physical)
open Wave3GPrivateTenCenteredVisit (raw rawRate)
open KalaiClassLaw (Reduced cap)
open KalaiCompositeRow (Classes classEquiv)
open MainPrivateStoppedClassLaw KalaiPhysicalPrivateRow MainPrivateArrayTails
open CofinalIdealPrivatePrefixCm (screens)
open CofinalPrivateHistoryPlanCm (History)
open NumericPrivatePlanLawCm (screen)
open FairStoppedSuffix (Reader)
open MainPrivateCounterReserve (debit)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 8000000

def ceiling (N : ℕ) (B ζ : ℚ) := LatePrivateCutoffs.units (B+ζ/2) N

theorem scan_passed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N a : ℕ) :
    ∀ (windows : List Window) (start : State a) (bits : List Bool) {finish : State a} {tail : List Bool},
      scan rh grh N windows start bits=some (some finish,tail) →
      ∀ j∈windows, ∃ checked : State a, j.passed checked=true := by
  intro windows
  induction windows with
  | nil => simp
  | cons first rest ih =>
    intro start bits finish tail reached j member
    rw [scan,thenRead] at reached
    cases gate : readGate rh grh true (first.job N start.remaining) start.remaining_pos bits with
    | none => simp [gate] at reached
    | some packet =>
      obtain ⟨report,remaining⟩ := packet
      let checked := advance start first.target report
      by_cases yes : first.passed checked=true
      · have kept : scan rh grh N rest checked remaining=some (some finish,tail) := by
          simpa only [gate,checked,ite_eq_left yes] using reached
        rcases List.mem_cons.mp member with same | later
        · exact ⟨checked,same.symm ▸ yes⟩
        · exact ih checked remaining kept j later
      · simp only [gate,checked,ite_eq_right yes,ret] at reached
        cases reached

theorem screen_quota (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ}
    (pos : 0 < N) (row : PrivateChronological.Row N) (positive : 0 < row.endpoint.a)
    {bits tail : List Bool} {reply : State row.endpoint.a}
    (accepted : (screen rh grh row positive).read bits=some (some reply,tail))
    (z : Reduced N) (same : row.endpoint.a=z.a) :
    z∈quotaForms N univ := by
  rw [screen,ConfigurablePrivateScreenReaderCm.scan_eq] at accepted
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro i _
  obtain ⟨checked,passed⟩ := scan_passed rh grh N row.endpoint.a
    (List.ofFn (window N)) (initial row.endpoint.a positive) bits accepted (window N i)
    (List.mem_ofFn.mpr ⟨i,rfl⟩)
  rw [←same]
  exact TenScreenVisitChargeCm.pass_quota pos i checked passed

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

def predicted {n : ℕ} (I : Reduced (u*v)) (draws : Fin n→Reduced (u*v)) : ℕ :=
  MainPrivateQuotaRun.count (fun z=>z∈quotaForms (u*v) univ)
    (fun i=>NumericPrivateVisitNormCm.norm (u:=u) (v:=v) I (draws i))

theorem completed_count (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0 < u*v)
    (I : Reduced (u*v)) {n : ℕ} (draws : Fin n→Reduced (u*v))
    (start finish : History) {bits suffix : List Bool}
    (completed : (screens rh grh I draws start).read bits=
      some (.complete finish,suffix)) :
    finish.rows.length ≤ start.rows.length + predicted I draws := by
  induction n generalizing start bits with
  | zero =>
    change some (CofinalIdealPrivatePrefixCm.Result.complete start,bits)=some (.complete finish,suffix) at completed
    cases completed
    simp [predicted,MainPrivateQuotaRun.count]
  | succ n ih =>
    cases result : BitTape.Private.Endpoint.result I (draws 0) with
    | factor d => simp only [screens,result,Reader.read] at completed; cases completed
    | accepted row =>
      by_cases positive : 0 < row.endpoint.a
      · simp only [screens,result,dite_eq_left positive,Reader.execute_bind] at completed
        cases found : (screen rh grh row positive).read bits with
        | none => simp only [found] at completed; cases completed
        | some received =>
          obtain ⟨reply,middle⟩ := received
          rw [found] at completed
          have rest := ih (fun i=>draws i.succ) (start.record row reply) completed
          have first : reply.toList.length ≤ debit
              (NumericPrivateVisitNormCm.norm (u:=u) (v:=v) I (draws 0)∈quotaForms (u*v) univ) := by
            cases reply with
            | none => simp [debit]
            | some report =>
              have norm := congrArg PrivateCanonicalProduct.PairCode.a
                (NumericPrivateVisitNormCm.endpoint I (draws 0) row result)
              have h := screen_quota rh grh pos row positive found _ norm
              simp [debit,h]
          have nrows : (start.record row reply).rows.length=start.rows.length+reply.toList.length := by
            cases reply <;> simp [CofinalPrivateHistoryPlanCm.History.record]
          unfold predicted MainPrivateQuotaRun.count at rest ⊢
          rw [Fin.sum_univ_succ]
          rw [nrows] at rest
          simp only at rest ⊢
          omega
      · simp only [screens,result,dite_eq_right positive,Reader.read] at completed; cases completed

theorem charged_count {n : ℕ} (I : Classes u v) (draws : Fin n→Classes u v) :
    predicted (classEquiv.symm I) (fun i=>classEquiv.symm (draws i)) =
      MainPrivateQuotaRun.count (fun T : Classes u v=>classEquiv.symm (I*T^2)∈quotaForms (u*v) univ) draws := by
  simp only [predicted,NumericPrivateVisitNormCm.norm,MainPrivateQuotaRun.count,Equiv.apply_symm_apply]

theorem count_tail (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {B ζ : ℚ} (bp : (0:ℝ) < B) (zp : (0:ℝ) < ζ) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u*v=N →
      ∀ (I : Classes u v) (k : ℕ) (hK : cap (u*v) ≤ 2^k),
      physicalEventMass hK (fun t : Fin (raw (u*v) B ζ)→Classes u v=>
        ceiling (u*v) B ζ < MainPrivateQuotaRun.count
          (fun T : Classes u v=>classEquiv.symm (I*T^2)∈quotaForms (u*v) univ) t)
      ≤ exp (-(5*(ζ:ℝ)/32*H N)) := by
  let ε : ℝ := (ζ:ℝ)/32
  have ep : 0 < ε := by positivity
  have rawPos : (0:ℝ) < rawRate B ζ := by unfold rawRate; push_cast; linarith only [bp,zp]
  have capPos : (0:ℝ) < ((B+ζ/2:ℚ):ℝ) := by push_cast; positivity
  have boundRaw := (LatePrivateCutoffs.units_limit rawPos).eventually
    (gt_mem_nhds (show (rawRate B ζ:ℝ) < (rawRate B ζ:ℝ)+ε by linarith only [ep]))
  have boundCeiling := (LatePrivateCutoffs.units_limit capPos).eventually
    (lt_mem_nhds (show ((B+ζ/2:ℚ):ℝ)-ε < ((B+ζ/2:ℚ):ℝ) by linarith only [ep]))
  filter_upwards [boundRaw,boundCeiling,prefix_physical rh grh ep,timeTop.eventually_gt_atTop 0]
    with N rawUpper capLower quota H0
  intro odd rough U V hu hv same I k hK
  subst N
  let N := U*V
  let p := fun T : Classes U V=>classEquiv.symm (I*T^2)∈quotaForms N univ
  let S := singleMass hK p
  let C := ceiling N B ζ
  have rp : 0 < (raw N B ζ:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have cp : 0 < (C:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have rawPay : (raw N B ζ:ℝ) ≤ exp (((rawRate B ζ:ℝ)+ε)*H N) :=
    (log_le_iff_le_exp rp).mp ((div_lt_iff₀ H0).mp rawUpper).le
  have capPay : exp ((((B+ζ/2:ℚ):ℝ)-ε)*H N) ≤ (C:ℝ) :=
    (exp_le_exp.mpr ((lt_div_iff₀ H0).mp capLower).le).trans_eq (exp_log cp)
  have massPay : S ≤ exp ((-(10:ℝ)*(92/1155)+ε)*H N) := by
    simpa only [S,p,N,card_univ,Fintype.card_fin,Nat.cast_ofNat]
      using quota odd rough U V rfl (univ : Finset (Fin 10)) I k hK
  have S0 : 0 ≤ S := by
    unfold S singleMass
    exact sum_nonneg (fun t _ => by split; exact MainPrivateJointSign.pointWeight_nonneg hK t; exact le_rfl)
  apply (too_many hK p C).trans
  calc
    _ ≤ (exp (((rawRate B ζ:ℝ)+ε)*H N)*exp ((-(10:ℝ)*(92/1155)+ε)*H N))/
        exp ((((B+ζ/2:ℚ):ℝ)-ε)*H N) := by
      apply div_le_div₀ (by positivity) (mul_le_mul rawPay massPay S0 (by positivity)) (by positivity)
      linarith only [capPay]
    _ = _ := by
      rw [←exp_add,←exp_sub]
      congr 1
      unfold rawRate ε
      push_cast
      ring

end CofinalPrivateFullQuotaOversampleCm

#print axioms CofinalPrivateFullQuotaOversampleCm.completed_count
#print axioms CofinalPrivateFullQuotaOversampleCm.charged_count
#print axioms CofinalPrivateFullQuotaOversampleCm.count_tail
