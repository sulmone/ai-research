/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddNativeLocalRateCm
public import NarrowScheduledCapsCm
public import Batteries.Tactic.OpenPrivate
import all BandShellRequestsCm

@[expose] public section

/-! The actual multiarchive lookup returns at most one ordinary reply
per numbered ticket. Charge the reached source queue without a product
of source count and total shared bulk archive count. -/
noncomputable section
namespace NarrowOddTicketChargeCm

open Filter BitTape BitXCode BitYBackend
open BandShellRequestsCm (Request labels)
open BandArchiveRationalParityCm (Archive)
open NarrowSourceRepliesCm (localReplies)
open NarrowOddSourceQueueCm (Trace Entry)
open TreeIO (word)
open private primeLength from BandShellRequestsCm

set_option autoImplicit false
set_option maxRecDepth 34500
set_option maxHeartbeats 5600000

theorem local_count {w i : ℕ} {es : List Entry} {s : Request} {hits : List Archive}
    (actual : (localReplies w es i s).map Prod.snd=hits.map (word ∘ Archive.tree)) :
    hits.length ≤ s.archive.algebraic.factors.length := by
  have seen : (localReplies w es i s).length=hits.length := by
    simpa only [List.length_map] using congrArg List.length actual
  have attached := List.length_filterMap_le (fun edge : ℕ×ℕ =>
    (SparseSequentialJoin.lookup edge.1 (BulkMarkedRadixCm.table w es)).map (fun v=>(edge.2,v)))
    ((BulkMarkedRadixCm.keys (labels s)).zipIdx i)
  have tickets : (localReplies w es i s).length ≤ (labels s).length := by
    simpa only [localReplies,SparseSequentialJoin.attach,List.length_zipIdx,BulkMarkedRadixCm.keys,List.length_map] using attached
  rw [←seen]
  have primes := primeLength s.lower s.upper s.archive.algebraic.factors
  exact tickets.trans (by simpa only [labels,List.length_map,BandShellRequestsCm.selected] using primes)

theorem measured_hits {X : ℕ→Type} (s : ∀ N,X N→Request) (hits : ∀ N,X N→List Archive)
    (entries : ∀ N,X N→List Entry) (address start : Cost X)
    (factors : Rate 0 (fun N x=>(s N x).archive.algebraic.factors.length))
    (reached : ∀ᶠ N : ℕ in atTop,∀ x,
      (localReplies (address N x) (entries N x) (start N x) (s N x)).map Prod.snd=
        (hits N x).map (word ∘ Archive.tree)) : Rate 0 (fun N x=>(hits N x).length) :=
  factors.mono (reached.mono fun N actual x=>local_count (actual x))

theorem queue_bound {w b M W S B i work envelope : ℕ} {es : List Entry} {ss : List Request} {hss : List (List Archive)}
    (trace : Trace w b M W S B es i ss hss work)
    (room : ∀ pair∈ss.zip hss,NarrowOddSourceLapCm.price w b M W S B pair.1 pair.2 ≤ envelope) :
    work ≤ ss.length*(envelope+2)+1 := by
  induction trace with
  | stop => simp
  | @step i s ss hs hss later actual fits tail ih =>
    have cost : NarrowOddSourceLapCm.price w b M W S B s hs ≤ envelope := room (s,hs) List.mem_cons_self
    have rest := ih (fun a has=>room a (List.mem_cons_of_mem _ has))
    simp only [List.length_cons,Nat.succ_mul]
    omega

theorem queue_rate {X : ℕ→Type} {a : ℝ} (requests : ∀ N,X N→List Request) (actual envelope : Cost X)
    (count : Rate a (fun N x=>(requests N x).length)) (each : Rate 0 envelope)
    (paid : ∀ᶠ N : ℕ in atTop,∀ x,actual N x ≤ (requests N x).length*(envelope N x+2)+1) :
    Rate a actual :=
  ((count.right (each.add (Rate.c 2))).add ((Rate.c 1).widen count.sign)).mono paid

theorem retained_rate {X : ℕ→Type} {B : ℝ} {η : ℚ} {requests source bulk : Cost X}
    (base : Coppersmith.b_copp<B) (positive : 0<(η:ℝ)) (pool : (η:ℝ) ≤ Coppersmith.eta_copp)
    (targets : Rate B requests) (sourceFare : Rate 0 source) (bulkFare : Rate 0 bulk) :
    Rate (2*B-7/100) (fun N x=>
      (8*N.size)*(requests N x*(LatePrivateCutoffs.units η N*(NarrowScheduledCapsCm.sourceCap N*source N x)))+
      (8*N.size)*(LatePrivateCutoffs.units η N*(NarrowScheduledCapsCm.bulkCap N*bulk N x))) :=
  (NarrowScheduledCapsCm.retained_work base positive pool targets sourceFare).add
    (NarrowScheduledCapsCm.retained_bulk_work base positive pool bulkFare)

end NarrowOddTicketChargeCm

#print axioms NarrowOddTicketChargeCm.local_count
#print axioms NarrowOddTicketChargeCm.queue_bound
#print axioms NarrowOddTicketChargeCm.retained_rate
