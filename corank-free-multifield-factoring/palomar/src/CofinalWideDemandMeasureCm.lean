/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideMainDemandCm
public import Batteries.Tactic.OpenPrivate
public import HistoryDemandSurveyCm

@[expose] public section

/-! The original numbered Main receipts pay the wide request dictionary.
Measured frame room and chronological row count bound actual demand
length, address width, and the full tape preparation charge. -/
noncomputable section
namespace CofinalWideDemandMeasureCm

open BitTape BitXCode BitYBackend Filter BitTape.Packing
open TreeIO (width)
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee mainCode)
open BandLowerDependenciesCm (bounds)

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5700000

private theorem frames_le {A : Type} (f : A → T) (rows : List A) (M : ℕ)
    (fits : ∀ r ∈ rows, width (f r) ≤ M) :
    (batch f rows).length ≤ rows.length*(M+1) := Packing.batch_length f rows fits

theorem distinct_le (requests : List (List ℕ)) :
    (BandDemandTargetMountCm.keys requests).length ≤ requests.flatten.length := by
  have count := Rank.order_le (Emit.fits requests)
  simpa only [Rank.order,Emit.pairs_snd,Emit.pairs_length,BandDemandTargetMountCm.keys,AnchorBandBody.keys] using count

theorem measured {N : ℕ} (lo hi firstLo firstHi M : ℕ) (rows : List (Record N))
    (ctx : width (bounds lo hi) ≤ M) (count : rows.length.size ≤ M)
    (fits : ∀ r ∈ rows,width (mainFrame firstLo firstHi r) ≤ M ∧ Survey.wr (mainKeys lo hi r) ≤ M) :
    let requests := WideMainDemandCm.demand lo hi rows
    let info := WideMainDemandCm.info lo hi rows
    (batch (mainFrame firstLo firstHi) rows).length ≤ rows.length*(M+1) ∧
    (Emit.pairs requests 0).length ≤ rows.length*M ∧
    (WideMainDemandCm.primes lo hi rows).length ≤ rows.length*M ∧
    info.u ≤ 2*M+1 ∧ info.size ≤ 12*M+5 := by
  intro requests info
  have largest : Survey.largest requests ≤ M := Survey.largest_le.mpr (by
    intro keys member
    obtain ⟨row,seen,rfl⟩ := List.mem_map.mp member
    exact (fits row seen).2)
  have total := Emit.pair_limit requests
  have len : requests.length=rows.length := List.length_map _
  rw [len] at total
  have slots := total.trans (Nat.mul_le_mul_left rows.length largest)
  have frame := frames_le (mainFrame firstLo firstHi) rows M (fun r mem => (fits r mem).1)
  have reportWidth := Survey.hsize ctx count largest
  have widthBudget : info.u ≤ 2*M+1 := by
    change rows.length.size + Survey.largest requests + 1 ≤ _
    omega
  have header : width info.h ≤ 9*M+4 := reportWidth
  refine ⟨frame,by simpa only [Emit.pairs_length] using slots,
    (distinct_le requests).trans slots,widthBudget,?_⟩
  change width info.h + Survey.largest requests + info.u ≤ _
  omega

theorem rates {X : ℕ → Type} {a : ℝ} (rows : ∀ N, X N → List (Record N))
    (lo hi firstLo firstHi M : Cost X)
    (count : Rate a (fun N z=>(rows N z).length)) (frame : Rate 0 M)
    (room : ∀ᶠ N : ℕ in atTop, ∀ z,
      width (bounds (lo N z) (hi N z)) ≤ M N z ∧ (rows N z).length.size ≤ M N z ∧
      ∀ r ∈ rows N z, width (mainFrame (firstLo N z) (firstHi N z) r) ≤ M N z ∧
        Survey.wr (mainKeys (lo N z) (hi N z) r) ≤ M N z) :
    Rate a (fun N z=>(WideMainDemandCm.primes (lo N z) (hi N z) (rows N z)).length) ∧
    Rate 0 (fun N z=>(WideMainDemandCm.info (lo N z) (hi N z) (rows N z)).u) ∧
    Rate a (fun N z=>WideMainDemandCm.fee (lo N z) (hi N z) (firstLo N z) (firstHi N z) (M N z) (rows N z)) := by
  let c := Rate.c (X:=X)
  have measurements := room.mono fun N paid z =>
    measured (lo N z) (hi N z) (firstLo N z) (firstHi N z) (M N z) (rows N z)
      (paid z).1 (paid z).2.1 (paid z).2.2
  have countFrames := (count.right (frame.add (.c 1))).mono (measurements.mono fun N p z => (p z).1)
  have occurrences := (count.right frame).mono (measurements.mono fun N p z => (p z).2.1)
  have distinct := (count.right frame).mono (measurements.mono fun N p z => (p z).2.2.1)
  have address := (((c 2).left frame).add (.c 1)).mono (measurements.mono fun N p z => (p z).2.2.2.1)
  have header := (((c 12).left frame).add (.c 5)).mono (measurements.mono fun N p z => (p z).2.2.2.2)
  have surveyCap : Rate 0 (fun N z=>Survey.cap (M N z)) := ((c 30).left frame).add (.c 30)
  have main := Walk.price_rate (Survey.solver mainCode).code ((Survey.solver mainCode).fee_rate surveyCap) count
  have driverCap := (c 20).left ((address.add (.c 1)).pow 2)
  have emitted := Walk.price_rate Emit.fast.code (Emit.fast.fee_rate driverCap) count
  have dict := Demand.Dictionary.rate address occurrences
  have carried := ((c 12).left address).add (.c 24)
  have emittedWidth := ((c 5).left address).add (.c 7)
  have terminal := (((distinct.right carried).add ((c 1).widen count.sign)).add (distinct.right emittedWidth)).add
    ((c 1).widen count.sign)
  have copies := ((c 4).left countFrames).add ((c 8).widen count.sign)
  have dictionary := (((((Survey.Before.rate false header).widen count.sign).add emitted).add
    ((Survey.Before.rate true header).widen count.sign)).add dict).add terminal |>.add ((c 4).widen count.sign)
  have total := (copies.add main).add dictionary
  refine ⟨distinct,address,total.mono (Eventually.of_forall fun N z=>?_ )⟩
  dsimp only [WideMainDemandCm.fee,WideDemandDictionaryCm.fee,HistoryDemandSurveyCm.mainPrice,
    TerminalKeyFramesCm.price,WideMainDemandCm.demand,WideMainDemandCm.primes,Emit.cap]
  simp only [List.length_map]
  omega

end CofinalWideDemandMeasureCm

#print axioms CofinalWideDemandMeasureCm.measured
#print axioms CofinalWideDemandMeasureCm.rates
