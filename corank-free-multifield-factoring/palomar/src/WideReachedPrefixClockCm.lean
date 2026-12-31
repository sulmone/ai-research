/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueEnvelopeCm
public import WideReachedExportRateCm

@[expose] public section

/-! Replace the finite-reader cost maxima of the physical wide prefix
with uniform measured bounds per actual requested target. -/
noncomputable section
namespace WideReachedPrefixClockCm

open BitTape
open CappedPrivateDescendantDemandCm (Record)
open RelaxedDispatchCm (Mount)
open WideReachedQueueBookCm (reader)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open WideReachedQueueArchiveCm (Item items)
open WideReachedQueueCapCm (administrative maximum)
open WideReachedQueueEnvelopeCm (maximum_le_of_reads)

set_option maxRecDepth 24500
set_option maxHeartbeats 3900000

variable {N : ℕ}

theorem items_length (occurrence i : ℕ) (ps : List ℕ) (out : List (Outcome N Word))
    (same : out.length=ps.length) : (items occurrence i ps out).length=ps.length := by
  induction ps generalizing i out with
  | nil => rfl
  | cons p ps ih =>
    cases out with
    | nil => simp at same
    | cons o os =>
      have tail : os.length=ps.length := Nat.succ.inj same
      simp only [items,List.length_cons,ih (i+1) os tail]

theorem sum_bound (c : Mount N) (adr occurrence B U : ℕ) (ps : List ℕ) (i : ℕ)
    (top : (i+ps.length).size≤B)
    (once : ∀ p∈ps,∀ j,j.size≤B → (j+1).size≤B →
      maximum (WideReachedQueueCapCm.overhead c adr occurrence j p) (RelaxedTerminalReaderCm.rootReader c p)≤U) :
    administrative c adr occurrence i ps≤ps.length*U := by
  induction ps generalizing i with
  | nil => simp [administrative]
  | cons p ps ih =>
    have step : ((i+1)+ps.length).size≤B := by
      rw [show (i+1)+ps.length=i+(p::ps).length by simp only [List.length_cons]; omega]
      exact top
    have head := once p List.mem_cons_self i
      ((Nat.size_le_size (Nat.le_add_right _ _)).trans top)
      ((Nat.size_le_size (Nat.le_add_right _ _)).trans step)
    have tail := ih (i+1) step (fun q hq=>once q (List.mem_cons_of_mem _ hq))
    rw [administrative,List.length_cons,Nat.succ_mul]
    omega

theorem export_once {W : ℕ} {c : Mount N} (ready : c.Ready W) (algCost B occurrence : ℕ)
    (reports : ∀ R,c.field.Active R → RelaxedDescentCm.reportUnit c W*LateInternalGatePrices.genus R.child≤algCost)
    (range : W≤B) (positive : 2≤B) (field : occurrence.size≤B)
    (area : RelaxedDescentCm.area c W (RelaxedDescentCm.depth c)≤B)
    (ps : List ℕ) (fits : ∀ p∈ps,p.size≤W) (i : ℕ) (index : (i+ps.length).size≤B) :
    maximum (fun os=>WideReachedMainExportCm.exportFee (items occurrence i ps os) (WideReachedArchiveRoomsCm.room B))
      (reader c ps)≤WideReachedExportRateCm.exportCap N (WideReachedArchiveRoomsCm.room B) ps.length := by
  apply maximum_le_of_reads
  intro out coins left read
  have room := WideReachedArchiveRoomsCm.reached ready algCost B occurrence reports range positive field area
    ps fits i index read
  have pay := WideReachedExportRateCm.export_le (items occurrence i ps out) _ (fun x hx=>room x hx .cert)
  rwa [items_length occurrence i ps out (WideReachedQueueExecCm.read_length c ps read)] at pay

def cap (c : Mount N) (W algCost lo hi firstLo firstHi B K d : ℕ) (main : List (Record N)) :=
  let n := (WideMainDemandCm.primes lo hi main).length
  let adr := (WideMainDemandCm.info lo hi main).u
  WideMainDemandCm.fee lo hi firstLo firstHi K main+1+
    (n*RelaxedDescentCm.price c W algCost+n*(WideReachedQueueEnvelopeCm.scale adr B+2)^d+1)+1+
    WideReachedExportRateCm.exportCap N (WideReachedArchiveRoomsCm.room B) n

theorem uniform : ∃ d : ℕ,∀ {N W : ℕ} {c : Mount N} (_ready : c.Ready W)
    (algCost occurrence ordinal lo hi firstLo firstHi B K : ℕ) (main : List (Record N))
    (_reports : ∀ R,c.field.Active R → RelaxedDescentCm.reportUnit c W*LateInternalGatePrices.genus R.child≤algCost)
    (_fits : ∀ p∈WideMainDemandCm.primes lo hi main,p.size≤W) (_range : W≤B) (_positive : 2≤B)
    (_field : occurrence.size≤B) (_index : (ordinal+(WideMainDemandCm.primes lo hi main).length).size≤B)
    (_area : RelaxedDescentCm.area c W (RelaxedDescentCm.depth c)≤B),
    WideReachedMainExportCm.cap c W algCost occurrence ordinal lo hi firstLo firstHi
      (WideReachedArchiveRoomsCm.room B) K main≤ cap c W algCost lo hi firstLo firstHi B K d main := by
  obtain ⟨d,once⟩ := WideReachedQueueEnvelopeCm.uniform
  refine ⟨d,?_⟩
  intro N W c ready algCost occurrence ordinal lo hi firstLo firstHi B K main reports fits range positive field index area
  let ps := WideMainDemandCm.primes lo hi main
  let adr := (WideMainDemandCm.info lo hi main).u
  have stage := sum_bound c adr occurrence B ((WideReachedQueueEnvelopeCm.scale adr B+2)^d) ps ordinal index
    (fun p hp j ji succ=>once ready algCost adr occurrence j p B reports (fits p hp) range positive field ji succ area)
  have exported := export_once ready algCost B occurrence reports range positive field area ps fits ordinal index
  dsimp only [cap,WideReachedMainExportCm.cap]
  dsimp only [ps,adr] at stage exported
  omega

end WideReachedPrefixClockCm

#print axioms WideReachedPrefixClockCm.uniform
