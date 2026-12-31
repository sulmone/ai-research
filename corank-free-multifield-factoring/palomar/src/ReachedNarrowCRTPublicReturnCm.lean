/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTPublicCm
public import BitTapeFairCylinder
import all BitTapeFairCylinder

@[expose] public section

/-! The actual rational reply and field packets are common on matching
public callback transcripts and a common unread fair suffix. -/
noncomputable section
namespace ReachedNarrowCRTPublicReturnCm

open BitTape BitXCode BitTape.PreHit.Main
open NativeMixedLedger (Family)
open PrivateMixedDriverTailCm (Ledger chosen)
open SelectedSignedFieldPacketCm (Recipe)
open ExpandedLedgerSurveyCm (Record rows)
open DescendantExpandedSparseCm (sparseAnswer sparsePacket sparseCoins)
open ReachedNarrowCRTPublicCm (Common publicResult)
open MainInternalChildLoop (Outcome)
open scoped Classical

set_option maxRecDepth 39000
set_option maxHeartbeats 6800000
set_option synthInstance.maxSize 130000

theorem sparse_replay (rs : List Record) {n : ℕ}
    (positive : 0<n) (fit : n≤(rows rs).length)
    (left right : Stream) (i j : ℕ) (same : Draw.Covers right j (sparseCoins rs n left i)) :
    sparseAnswer rs positive fit left i=sparseAnswer rs positive fit right j := by
  let packet := sparsePacket rs n left i
  have exactPacket : sparsePacket rs n right j=packet := (Packet.covers_write right j packet).mp same
  unfold sparseAnswer
  rw [exactPacket]

theorem sparse_suffix (rs : List Record) {n : ℕ}
    (positive : 0<n) (fit : n≤(rows rs).length)
    (left right : Stream) (i j : ℕ) (same : Fair.drop i left=Fair.drop j right) :
    sparseAnswer rs positive fit left i=sparseAnswer rs positive fit right j := by
  apply sparse_replay rs positive fit left right i j
  let packet := sparsePacket rs n left i
  have covered : Draw.Covers left i (LiteralSparsePacket.write packet) :=
    (Packet.covers_write left i packet).mpr rfl
  have a := (Fair.covers_drop i 0 left (LiteralSparsePacket.write packet)).mpr (by simpa only [Nat.add_zero] using covered)
  rw [same] at a
  simpa only [Nat.add_zero,sparseCoins,packet] using (Fair.covers_drop j 0 right (LiteralSparsePacket.write packet)).mp a

/-- Equality is needed only on the solver's actual sampled packet. -/
theorem same_sparse_replay {N : ℕ} {l r : Ledger N} (same : Common l r)
    (positiveA : 0<l.count) (positiveB : 0<r.count)
    (left right : Stream) (i j : ℕ)
    (fair : Draw.Covers right j (sparseCoins l.records l.count left i)) :
    sparseAnswer l.records positiveA l.countFits left i=sparseAnswer r.records positiveB r.countFits right j := by
  have inv := ReachedNarrowCRTPublicCm.inventory same
  have packet : sparseCoins l.records l.count left i=sparseCoins r.records r.count left i := by
    unfold sparseCoins sparsePacket
    rw [inv.2.1,inv.2.2.2]
  exact (ReachedNarrowCRTPublicCm.same_sparse same positiveA positiveB left i).trans
    (sparse_replay r.records positiveB r.countFits left right i j (packet ▸ fair))

theorem same_sparse {N : ℕ} {l r : Ledger N} (same : Common l r)
    (positiveA : 0<l.count) (positiveB : 0<r.count)
    (left right : Stream) (i j : ℕ) (fair : Fair.drop i left=Fair.drop j right) :
    sparseAnswer l.records positiveA l.countFits left i=sparseAnswer r.records positiveB r.countFits right j :=
  (ReachedNarrowCRTPublicCm.same_sparse same positiveA positiveB left i).trans
    (sparse_suffix r.records positiveB r.countFits left right i j fair)

theorem same_ports {N k : ℕ} {l r : Ledger N} (same : Common l r)
    (p : PrivateMixedRationalTailCm.Caps) (F : Family N k) (recipes : List (Recipe N))
    (a b : Pick.Answer) (reply : a=b) :
    (PrivateMixedRationalTailCm.eval p F l.signed a).1=(PrivateMixedRationalTailCm.eval p F r.signed b).1 ∧
      PrivateMixedRecoveryQueueCm.packets recipes l.signed a=PrivateMixedRecoveryQueueCm.packets recipes r.signed b := by
  rw [(ReachedNarrowCRTPublicCm.inventory same).1,reply]
  exact ⟨rfl,rfl⟩

theorem same_root {N k : ℕ} [NeZero N] {l r : Ledger N} (same : Common l r)
    (p : PrivateMixedRationalTailCm.Caps) (F : Family N k) (budget : ℕ) (recipes : List (Recipe N))
    (positiveA : 0<l.count) (positiveB : 0<r.count)
    (left right : Stream) (i j : ℕ) (fair : Fair.drop i left=Fair.drop j right) :
    publicResult l p F budget recipes (sparseAnswer l.records positiveA l.countFits left i)=
      publicResult r p F budget recipes (sparseAnswer r.records positiveB r.countFits right j) := by
  unfold publicResult
  rw [(ReachedNarrowCRTPublicCm.inventory same).1,same_sparse same positiveA positiveB left right i j fair]

theorem guard {N k : ℕ} [NeZero N] {F : Family N k} {f : T}
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps) (budget q : ℕ) (positive : 0<q)
    (seed : ZMod N) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (fair : Stream) (cursor : ℕ) (quota : q≤l.count)
    (reply : Pick.Answer)
    (read : sparseAnswer l.records (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor=reply)
    (present : reply.isSome=true) (pub : ZMod N)
    (publicRoot : publicResult l p F budget (ResidentRecipeRecoveryMountCm.ready slots) reply=.row pub) :
    (chosen l p budget q positive seed slots fair cursor).answer =
      Compare.Guard.answer budget (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply) pub := by
  unfold publicResult at publicRoot
  cases result : (PrivateMixedRationalTailCm.eval p F l.signed reply).1 with
  | failed => rw [result] at publicRoot; cases publicRoot
  | factor d ok => rw [result] at publicRoot; cases publicRoot
  | row a =>
    rw [result] at publicRoot
    simp only [chosen,dite_eq_left quota,read,present,ite_true,PrivateMixedDriverTailCm.Exit.answer,
      PrivateMixedRecoveryTailCm.result,result,publicRoot,MultiFieldFactorCm.result,LedgerOrderedAnswerCm.result]

end ReachedNarrowCRTPublicReturnCm

#print axioms ReachedNarrowCRTPublicReturnCm.sparse_suffix
#print axioms ReachedNarrowCRTPublicReturnCm.same_ports
#print axioms ReachedNarrowCRTPublicReturnCm.same_root
#print axioms ReachedNarrowCRTPublicReturnCm.guard
