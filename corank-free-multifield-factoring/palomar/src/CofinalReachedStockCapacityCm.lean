/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNarrowPairCapacityCm
public import CofinalMainPrivateRowsCm

@[expose] public section

/-! The measured radix boot inherits bounds from the same capped
private visits, chronological Main replies and completed certificates
used by the physical continuation. -/

noncomputable section
namespace CofinalReachedStockCapacityCm

open BitTape BitXCode BitTape.Packing
open BitYBackend (Cost Rate)
open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rationalCutoff timeTop)
open LatePrivateCutoffs (units units_limit)
open CappedPrivateDescendantDemandCm (Record)
open CofinalStockTicketCapacityCm
open PrivateRadixQueriesCm (keys primeKey)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8300000
set_option synthInstance.maxSize 175000

private theorem units_rate {X : ℕ→Type} (B : ℚ) (positive : 0<(B:ℝ)) :
    Rate (X:=X) (B:ℝ) (fun N _=>units B N) := by
  refine ⟨positive.le,fun ε epos=>?_⟩
  have upper : (B:ℝ)<(B:ℝ)+ε := lt_add_of_pos_right _ epos
  filter_upwards [(units_limit positive).eventually (Iio_mem_nhds upper),
    timeTop.eventually_gt_atTop 0] with N below scale
  intro _
  have pos : (0:ℝ)<units B N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have le := exp_le_exp.mpr ((div_lt_iff₀ scale).mp below).le
  rwa [exp_log pos] at le

theorem cap_count {N : ℕ} {I : KalaiClassLaw.Reduced N}
    (q : PrivateArrayQuotaMountCm.Query)
    (rows : List (CappedPrivateDescendantSlotCm.Row N))
    (visits : List (ScheduledPrivateTraceCm.Visit I)) (rs : List (Record N)) (i : ℕ)
    (cap : rows.map CofinalMainPrivateRowsCm.augmented=
      (NumericFullPrivateTraceCm.rows visits).take (PrivateArrayQuotaMountCm.target q))
    (main : rs.map Prod.fst=List.range' i rows.length) :
    rs.length≤PrivateArrayQuotaMountCm.target q := by
  have same := congrArg List.length main
  simp only [List.length_map,List.length_range'] at same
  have cut := congrArg List.length cap
  simp only [List.length_map,List.length_take] at cut
  rw [same,cut]
  omega

theorem capped_count_rate {X : ℕ→Type} (B : ℚ) (positive : 0<(B:ℝ))
    (quota : ∀ N,X N→PrivateArrayQuotaMountCm.Query) (rs : ∀ N,X N→List (Record N))
    (original : ∀ N x,(quota N x).N=N)
    (base : ∀ N x,PrivateArrayQuotaMountCm.B (quota N x)=B)
    (capped : ∀ N x,(rs N x).length≤PrivateArrayQuotaMountCm.target (quota N x)) :
    Rate (B:ℝ) (fun N x=>(rs N x).length) := by
  apply ((Rate.c (X:=X) 64).left (units_rate B positive)).mono
  apply Eventually.of_forall
  intro N x
  have h := capped N x
  rw [PrivateArrayQuotaMountCm.target_eq,Wave3GPrivateTenRows32.target,original N x,base N x] at h
  have factor : 2*(32*units B N)=64*units B N := by omega
  exact factor ▸ h

theorem narrow_bound {base top : ℕ} {jobs : List CorrectedRuntimeBandQueueCm.Job}
    {pairs : List ReachedNarrowPairRuleFramesCm.Pair}
    (scheduled : CofinalNarrowPairCapacityCm.Scheduled base top jobs pairs)
    {c : PrivateCompletionMaskCm.Certificate}
    (mem : c∈pairs.map ReachedNarrowPairRuleFramesCm.Pair.record) : c.1≤top := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  have seen : p.source.parent∈CofinalNarrowPairCapacityCm.parents pairs := List.mem_map.mpr ⟨p,hp,rfl⟩
  exact ((CofinalNarrowPairCapacityCm.distinct scheduled).2 _ seen).2

theorem combined_certificates {N base top field i lower : ℕ}
    {jobs : List CorrectedRuntimeBandQueueCm.Job} {pairs : List ReachedNarrowPairRuleFramesCm.Pair}
    (main : List (Record N)) (outs : List (MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word))
    (scheduled : CofinalNarrowPairCapacityCm.Scheduled base top jobs pairs)
    (below : top≤rationalCutoff N) (limit : ℕ)
    (widths : ∀ c∈pairs.map ReachedNarrowPairRuleFramesCm.Pair.record ++
        WideReachedQueueArchiveCm.certificates (WideReachedQueueArchiveCm.items field i
          (WideMainDemandCm.primes lower (rationalCutoff N) main) outs),
      TreeIO.width (PrivateCompletionDictionaryCm.record c)≤limit) :
    ∀ c∈pairs.map ReachedNarrowPairRuleFramesCm.Pair.record ++
        WideReachedQueueArchiveCm.certificates (WideReachedQueueArchiveCm.items field i
          (WideMainDemandCm.primes lower (rationalCutoff N) main) outs),
      c.1≤rationalCutoff N ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c)≤limit := by
  intro c mem
  refine ⟨?_,widths c mem⟩
  rcases List.mem_append.mp mem with narrow|wide
  · exact (narrow_bound scheduled narrow).trans below
  · exact wide_certificate_upper main outs wide

theorem measured_caps {X : ℕ→Type} {a b : ℝ} {M : Cost X}
    (rs : ∀ N,X N→List (Record N)) (lower : ∀ N,X N→ℕ)
    (count : Rate a (fun N x=>(rs N x).length)) (room : Rate b M)
    (numeric : ∀ᶠ N : ℕ in atTop,∀ x,N.size≤M N x)
    (localFit : ∀ᶠ N : ℕ in atTop,∀ x,∀ r∈rs N x,
      Survey.wr (HistoryDemandSurveyCm.mainKeys (lower N x) (rationalCutoff N) r)≤M N x) :
    ∀ᶠ N : ℕ in atTop,∀ x,
      let rows := WideMainDemandCm.demand (lower N x) (rationalCutoff N) (rs N x)
      let w := CofinalMeasuredRadixWidthCm.chosen
        ⟨WideMainDemandCm.info (lower N x) (rationalCutoff N) (rs N x),N.size⟩
      Survey.largest rows≤w ∧ w≤M N x ∧
      (∀ v∈keys rows 0,v<2^w) ∧ (keys rows 0).length≤2^w ∧
      (∀ certs : List PrivateCompletionMaskCm.Certificate,
        (∀ c∈certs,c.1≤rationalCutoff N ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c)≤M N x) →
        ∀ c∈certs,primeKey c.1<2^w ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c)≤M N x) := by
  let rows := fun N x => WideMainDemandCm.demand (lower N x) (rationalCutoff N) (rs N x)
  have same (N : ℕ) (x : X N) : (rows N x).length=(rs N x).length := List.length_map _
  have count' : Rate a (fun N x=>(rows N x).length) := count.mono (Eventually.of_forall
    (fun N x=>(same N x).le))
  have paid : ∀ᶠ N : ℕ in atTop,∀ x,∀ row∈rows N x,Survey.wr row≤M N x :=
    localFit.mono (fun N fit x row mem=>by
      obtain ⟨r,inRows,rfl⟩ := List.mem_map.mp mem
      exact fit x r inRows)
  filter_upwards [population_capacity rows count' room paid,numeric,paid,stock_key_capacity]
    with N caps size fits stock
  intro x
  let w := CofinalMeasuredRadixWidthCm.chosen
    ⟨WideMainDemandCm.info (lower N x) (rationalCutoff N) (rs N x),N.size⟩
  let info := WideMainDemandCm.info (lower N x) (rationalCutoff N) (rs N x)
  have tags : ∀ row∈rows N x,∀ p∈row,p≤rationalCutoff N := by
    intro row mem p tag
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
    exact main_key_upper tag
  have cap : ((rows N x).map List.length).sum+(rows N x).length≤N := by
    rw [←CofinalRadixCapacityCm.ticket_count _ 0]
    exact (caps x).2
  have finished (certs : List PrivateCompletionMaskCm.Certificate)
      (available : ∀ c∈certs,c.1≤rationalCutoff N ∧
        TreeIO.width (PrivateCompletionDictionaryCm.record c)≤M N x) :=
    CofinalRadixCapacityCm.measured_fit N (M N x) (rationalCutoff N) (rows N x) certs info rfl
      (Survey.largest_le.mpr (fits x)) (size x) stock (caps x).1 cap tags available
  have none := finished [] (by simp)
  exact ⟨none.1,none.2.1,none.2.2.1,none.2.2.2.1,fun certs h=>(finished certs h).2.2.2.2⟩

end CofinalReachedStockCapacityCm

#print axioms CofinalReachedStockCapacityCm.cap_count
#print axioms CofinalReachedStockCapacityCm.capped_count_rate
#print axioms CofinalReachedStockCapacityCm.narrow_bound
#print axioms CofinalReachedStockCapacityCm.combined_certificates
#print axioms CofinalReachedStockCapacityCm.measured_caps
