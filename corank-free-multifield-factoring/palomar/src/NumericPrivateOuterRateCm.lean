/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivatePaidEntryCm
public import NumericPrivateLocalWidthCm
public import NumericPrivateClassRateCm
public import TenScreenNumericPriceCm
public import BitTapePairCost
public import Batteries.Tactic.OpenPrivate
import all BitTapePairCost
import all PrivateQuotaPortsCm
import all TenScreenNumericCm
import all NumericFullPrivateTraceCm
import all NumericPrivateArchiveBillCm
import all NumericPrivateStationBillCm

@[expose] public section

/-! Polynomial charges for the literal station, quota ports and both
plan decoders. Only the binary source lengths enter these charges. -/
noncomputable section
namespace NumericPrivateOuterRateCm

open BitTape BitXCode Filter BitYBackend
open BitYFeasible (Small)
open PrivateArrayQuotaMountCm (Query raw target)
open private packed fast extract from PrivateQuotaPortsCm
open private scheduleFast from TenScreenNumericCm
open private rows_cons from NumericFullPrivateTraceCm

set_option maxRecDepth 35000
set_option maxHeartbeats 7300000

structure Data where
  q : Query
  knobs : T
  probe : T
  rest : T
  padding : ℕ
  limit : ℕ

def Data.plan (d : Data) := PlannedPrivateEntryCm.plan d.q d.knobs d.probe d.rest
def Data.index (d : Data) := NumericPrivatePlanBillCm.Decode.packedIndex d.plan d.padding d.limit

def Data.base (d : Data) : ℕ :=
  PrivateArrayQuotaMountCm.room d.q + (raw d.q).size + (target d.q).size +
    TreeIO.width d.plan + d.index.size

private theorem nSmall : Small Data.base (fun d => d.q.N.size) :=
  Small.scale.mono (fun d => by unfold Data.base PrivateArrayQuotaMountCm.room; omega)
private theorem rawSmall : Small Data.base (fun d => (raw d.q).size) :=
  Small.scale.mono (fun d => by unfold Data.base; omega)
private theorem targetSmall : Small Data.base (fun d => (target d.q).size) :=
  Small.scale.mono (fun d => by unfold Data.base; omega)
private theorem querySmall : Small Data.base (fun d => PrivateArrayQuotaMountCm.room d.q) :=
  Small.scale.mono (fun d => by unfold Data.base; omega)
private theorem planSmall : Small Data.base (fun d => TreeIO.width d.plan) :=
  Small.scale.mono (fun d => by unfold Data.base; omega)
private theorem indexSmall : Small Data.base (fun d => d.index.size) :=
  Small.scale.mono (fun d => by unfold Data.base; omega)

private theorem tokenSmall {S : Type} {w : S → ℕ} {t : S → T}
    (data : Small w (fun s => TreeIO.width (t s))) :
    Small w (fun s => (TreeIO.token (t s)).size) := by
  simpa only [TreeIO.size] using data

private theorem numSmall {S : Type} {w x : S → ℕ} (data : Small w (fun s => (x s).size)) :
    Small w (fun s => TreeIO.width (num (x s))) :=
  (((Small.const 4).mul data).add (.const 1)).mono (fun _ => Genus.width_num _)

private theorem pairWidthSmall {S : Type} {w : S → ℕ} {a b : S → T}
    (left : Small w (fun s => TreeIO.width (a s))) (right : Small w (fun s => TreeIO.width (b s))) :
    Small w (fun s => TreeIO.width (.pair (a s) (b s))) :=
  ((left.add right).add (.const 1)).mono (fun _ => (TreeIO.pair_width _ _).le)

private theorem pairBillSmall {S : Type} {w N k visits a b : S → ℕ} (code : T)
    (nBits : Small w (fun s => (N s).size)) (kBits : Small w (fun s => (k s).size))
    (visit : Small w visits) (aBits : Small w (fun s => (a s).size)) (bBits : Small w (fun s => (b s).size)) :
    Small w (fun s => Pair.cost (N s) (k s) (BitZGate.fuel code (N s) (k s) (visits s)) (a s) (b s)) := by
  have packed : Small w (fun s => (BitYBatch.pack (k s) 0).size) := by
    simp only [BitYBatch.size_pack,Nat.size_zero,Nat.add_zero]
    exact ((Small.const 2).mul kBits).add (.const 2)
  have steps := ((((((Small.const (BitXCursor.Heap.mountOps code).length).add
    ((Small.const 9).mul nBits)).add ((Small.const 11).mul kBits)).add (.const 15)).add (.const 12)).add
    (.const 8)).add (((Small.const 93).mul visit).add (.const 6))
  exact Pair.price_small nBits packed steps aBits bBits

private theorem scheduleSmall : Small Data.base (fun d => TreeIO.width (TenScreenNumericCm.schedule d.q.N)) := by
  obtain ⟨exp,bound⟩ := TenScreenNumericPriceCm.schedule_width
  exact ⟨exp,fun d => (bound d.q.N).trans (Nat.pow_le_pow_left (by change d.q.N.size+2 ≤ d.base+2; unfold Data.base PrivateArrayQuotaMountCm.room; omega) exp)⟩

theorem station_small : Small Data.base (fun d => NumericPrivateStationBillCm.price d.q.N) := by
  let cost := ((nSmall.add (.const 2)).pow (BitYSeed.exp scheduleFast)).add (.const 2)
  have visit := ((((Small.const 40).mul (numSmall nSmall)).add ((Small.const 40).mul scheduleSmall)).add cost).add (.const 40)
  have call := pairBillSmall (k:=fun _=>0) PrivateStationPortsCm.code nSmall (.const _) visit
    (tokenSmall (numSmall nSmall)) (tokenSmall scheduleSmall)
  exact call.add (.const 2)

private theorem savedSmall : Small Data.base (fun d =>
    TreeIO.width (PrivatePlanInputCm.saved d.q d.knobs d.probe d.rest)) :=
  pairWidthSmall (numSmall nSmall) planSmall

private theorem queryWidthSmall : Small Data.base (fun d => TreeIO.width (PrivateArrayQuotaMountCm.input d.q)) := by
  apply (((Small.const 4).mul querySmall).add (.const 9)).mono
  intro d
  have n := Genus.width_num d.q.N
  have b := Genus.width_num d.q.bNum
  have e := Genus.width_num d.q.bDen
  have s := Genus.width_num d.q.slackNum
  have t := Genus.width_num d.q.slackDen
  simp only [PrivateArrayQuotaMountCm.input,PrivateArrayQuotaMountCm.room,TreeIO.pair_width]
  omega

private theorem requestSmall : Small Data.base (fun d => TreeIO.width (NumericPrivatePlanInputCm.request d.q)) := by
  apply ((((Small.const 8).mul rawSmall).add ((Small.const 4).mul nSmall)).add (.const 4120)).mono
  intro d
  have key := Genus.width_num (raw d.q)
  have n := Genus.width_num d.q.N
  have ctx := NumericPrivateLocalWidthCm.context_width (raw d.q)
  have cap : TreeIO.width (BitTape.Private.Capture.config PrivatePlanInputCm.caps) ≤ 4096 := by decide
  simp only [NumericPrivatePlanInputCm.request,PrivateSharedBootCm.input,TreeIO.pair_width]
  omega

theorem query_small : Small Data.base (fun d => NumericPrivatePlanBillCm.readyPrice d.q d.knobs d.probe d.rest) := by
  have baseCost := (Small.const 2).mul ((querySmall.add (.const 2)).pow (BitYSeed.exp PrivateArrayQuotaMountCm.fast))
  have widths := (savedSmall.add requestSmall).add queryWidthSmall
  have visit := ((baseCost.add ((Small.const 40).mul widths)).add (.const 200))
  have call := pairBillSmall (k:=fun _=>0) NumericPrivatePlanInputCm.code (tokenSmall savedSmall) (.const _) visit
    (tokenSmall requestSmall) (tokenSmall queryWidthSmall)
  exact call.add (.const 2)

theorem plan_small : Small Data.base (fun d => NumericPrivatePlanBillCm.Decode.price d.q.N d.plan d.padding d.limit) := by
  have selected : Small Data.base (fun d => (EnumeratedScheduleCm.index d.plan d.padding).size) :=
    indexSmall.mono (fun d => by unfold Data.index NumericPrivatePlanBillCm.Decode.packedIndex; rw [BitYBatch.size_pack]; omega)
  have saved := pairWidthSmall (numSmall nSmall) planSmall
  have visit := (((((Small.const 16).mul (selected.add (.const 1))).add
    ((Small.const 16).mul (planSmall.add (.const 1)))).add ((Small.const 40).mul planSmall)).add
    ((Small.const 40).mul saved)).add (.const 90)
  have call := pairBillSmall (b:=fun _=>1) EnumeratedScheduleCm.code nSmall indexSmall visit
    (tokenSmall saved) (.const _)
  exact ((((((Small.const 3).mul indexSmall).add (.const 4)).add (.const 1)).add call).add (.const 1)).add
    (.const ((Compact.bin 1).length+2))

theorem quota_small : Small Data.base (fun d => NumericPrivateArchiveBillCm.quotaPrice d.q) := by
  have query : Small Data.base (fun d => TreeIO.width (PrivateArrayQuotaMountCm.output d.q)) :=
    pairWidthSmall (numSmall rawSmall) (numSmall targetSmall)
  have retained : Small Data.base (fun d => (PrivateQuotaPortsCm.retained d.q).size) :=
    targetSmall.mono (fun d => Nat.size_le_size (Nat.div_le_self _ _))
  have quotas : Small Data.base (fun d => TreeIO.width (PrivateQuotaPortsCm.quotas d.q)) :=
    pairWidthSmall (numSmall targetSmall) (numSmall retained)
  have fee := (((rawSmall.add targetSmall).add (.const 1)).add (.const 2)).pow (BitYSeed.exp fast)
  have encode := TreeIO.small (b := fun _ => false) packed query quotas (fee.add (.const 2))
  have visit := ((Small.const 40).mul quotas).add (.const 15)
  have decode := pairBillSmall (k:=fun _=>0) extract (tokenSmall quotas) (.const _) visit targetSmall retained
  exact (((Small.const (1+1)).add encode).add (.const 1)).add decode

def deterministic (d : Data) : ℕ :=
  NumericPrivateStationBillCm.price d.q.N + NumericPrivatePlanBillCm.readyPrice d.q d.knobs d.probe d.rest +
    NumericPrivatePlanBillCm.Decode.price d.q.N d.plan d.padding d.limit + NumericPrivateArchiveBillCm.quotaPrice d.q

theorem deterministic_rate {X : ℕ → Type} (input : ∀ N, X N → Data)
    (width : Rate 0 (fun N x => (input N x).base)) :
    Rate 0 (fun N x => deterministic (input N x)) := by
  have size : Small Data.base deterministic :=
    ((station_small.add query_small).add plan_small).add quota_small
  obtain ⟨d,bound⟩ := size
  exact ((width.add (Rate.c 2)).pow d).mono (Eventually.of_forall fun N x => bound (input N x))

def recordBound (N : ℕ) : ℕ :=
  (12*N.size+44) + ((8*N.size+4)*N.size+1) +
    (1+(N.size+1)*(4*(2*N.size+2)+2)) + 7

theorem record_bound {N : ℕ} {I : KalaiClassLaw.Reduced N} (pos : 0 < N)
    (v : ScheduledPrivateTraceCm.Visit I)
    (s : MainPrivateScreenReports.State v.row.endpoint.a) :
    (BitTape.Packing.segment (PrivateArchiveCapCm.encode (ScheduledFullPrivateSlotCm.row v.row s))).length ≤
      recordBound N := by
  have row := NumericPrivateLocalWidthCm.parity_report_width pos v.endpoint s v.fits
  have marker : TreeIO.width (.bit false) ≤ 3 := by decide
  simp only [BitTape.Packing.segment,List.length_append,TreeIO.tape_len,List.length_cons,List.length_nil,
    PrivateArchiveCapCm.encode,CorrectedPrivateSurveyCm.input,TreeIO.pair_width,recordBound]
  omega

theorem archive_length {N : ℕ} {I : KalaiClassLaw.Reduced N} (pos : 0 < N)
    (visits : List (ScheduledPrivateTraceCm.Visit I)) :
    (PrivateArchiveCapCm.stream (NumericFullPrivateTraceCm.rows visits)).length ≤ visits.length*recordBound N := by
  induction visits with
  | nil => simp [PrivateArchiveCapCm.stream,BitTape.Packing.batch,NumericFullPrivateTraceCm.rows,
      ScheduledPrivateTraceCm.kept]
  | cons v visits ih =>
    rw [rows_cons,List.length_cons,Nat.succ_mul]
    cases h : v.response with
    | none =>
      simp only [NumericFullPrivateTraceCm.kept,h,Option.map_none,Option.toList_none,List.nil_append]
      exact ih.trans (Nat.le_add_right _ _)
    | some s =>
      have rest := record_bound pos v s
      simp only [NumericFullPrivateTraceCm.kept,h,Option.map_some,Option.toList_some,List.singleton_append,
        PrivateArchiveCapCm.stream,BitTape.Packing.batch,List.flatMap_cons,List.length_append] at ih ⊢
      exact (Nat.add_le_add rest ih).trans_eq (Nat.add_comm _ _)

end NumericPrivateOuterRateCm

#print axioms NumericPrivateOuterRateCm.station_small
#print axioms NumericPrivateOuterRateCm.query_small
#print axioms NumericPrivateOuterRateCm.plan_small
#print axioms NumericPrivateOuterRateCm.quota_small
#print axioms NumericPrivateOuterRateCm.deterministic_rate
#print axioms NumericPrivateOuterRateCm.archive_length
