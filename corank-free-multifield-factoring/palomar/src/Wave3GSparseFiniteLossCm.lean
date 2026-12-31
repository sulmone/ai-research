/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAuxOneSlotAndProbeCm
public import CofinalFormedSparseQuotaCm
public import DescendantSparseProbabilityCm
public import PrivatePrefixSparseCm
public import BitTapeFairPacket
public import DescendantExpandedSparseCm
public import Wave3GConstantBatch
public import CofinalIdealWinningFloorCm
import all BitTapeFairPacket

@[expose] public section

noncomputable section
namespace Wave3GSparseFiniteLossCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8500000

open BitTape
open BitTape.Fair
open ExpandedLedgerSurveyCm (Record rows)
open SparseSolverField (width)
open SparseFiniteSolver (events)
open PrivateVirtualUniform (indicator prob prob_card)
open CofinalIdealWinningFloorCm (Word readEvent read_mass)

/-! ## 1. Streams from finite bit lists -/

def streamOfBits (bs : List Bool) : BitTape.Stream := fun i => bs.getD i false

def sparsePacketLen (rs : List ExpandedLedgerSurveyCm.Record) (retained : ℕ) : ℕ :=
  let r := (ExpandedLedgerSurveyCm.rows rs).length
  let c := (LatePublicSparseErasure.keys id (ExpandedLedgerSurveyCm.rows rs)).length
  retained.log2 + (3 * r + c) * SparseSolverField.width r

/-! ## 2. The stream of a finite list covers that list -/

theorem covers_streamOfBits (bs : List Bool) :
    BitTape.Draw.Covers (streamOfBits bs) 0 bs := by
  induction bs with
  | nil => trivial
  | cons b rest ih =>
    have htail : Fair.drop 1 (streamOfBits (b :: rest)) = streamOfBits rest := by
      funext i
      change (b :: rest).getD (1 + i) false = rest.getD i false
      rw [Nat.add_comm 1 i]
      rfl
    have hrest : BitTape.Draw.Covers (Fair.drop 1 (streamOfBits (b :: rest))) 0 rest := by
      rw [htail]
      exact ih
    exact ⟨rfl, by simpa only [Nat.add_zero] using
      (BitTape.Fair.covers_drop 1 0 (streamOfBits (b :: rest)) rest).mp hrest⟩

/-! ## 3. Exact finite-reader sparse failure bound -/

theorem sparse_exactBits_loss (rs : List ExpandedLedgerSurveyCm.Record) {retained : ℕ}
    (quota : CofinalFormedSparseQuotaCm.Quota rs retained) :
    ((Wave3GAuxOneSlotAndProbeCm.exactBits (sparsePacketLen rs retained)).bind fun bs =>
      .done (DescendantExpandedSparseCm.sparseAnswer rs quota.positive quota.fits
        (streamOfBits bs) 0 = none)).mean PrivateVirtualUniform.indicator ≤ (1 / 10 : ℝ) := by
  let len := sparsePacketLen rs retained
  let r := (ExpandedLedgerSurveyCm.rows rs).length
  let c := (LatePublicSparseErasure.keys id (ExpandedLedgerSurveyCm.rows rs)).length
  let m := Fintype.card (DescendantSparseProbabilityCm.Row rs)
  let cc := Fintype.card (DescendantSparseProbabilityCm.Column rs)
  let k := SparseSolverField.width m
  have hm : m = r := by simp [m, r]
  have hcc : cc = c := by simp [cc, c]
  have hlen : len = retained.log2 + (3 * m + cc) * k := by
    dsimp only [len, sparsePacketLen, k]
    rw [hm, hcc]
  have hprob_direct : ((Wave3GAuxOneSlotAndProbeCm.exactBits len).bind fun bs =>
      .done (DescendantExpandedSparseCm.sparseAnswer rs quota.positive quota.fits
        (streamOfBits bs) 0 = none)).mean PrivateVirtualUniform.indicator =
      PrivateVirtualUniform.prob (fun w : Word len =>
        DescendantExpandedSparseCm.sparseAnswer rs quota.positive quota.fits
          (streamOfBits (List.ofFn w)) 0 = none) := by
    let R := (Wave3GAuxOneSlotAndProbeCm.exactBits len).bind fun bs =>
      FairStoppedSuffix.Reader.done (DescendantExpandedSparseCm.sparseAnswer rs quota.positive quota.fits
        (streamOfBits bs) 0 = none)
    have bind_done_d : ∀ (s : FairStoppedSuffix.Reader (List Bool)) (g : List Bool → Prop),
        (s.bind fun x => .done (g x)).depth = s.depth := by
      intro s g
      induction s with
      | done x => rfl
      | draw l r' ihl ihr => simp [FairStoppedSuffix.Reader.bind, FairStoppedSuffix.Reader.depth, ihl, ihr]
    have hd : R.depth ≤ len :=
      (bind_done_d (Wave3GAuxOneSlotAndProbeCm.exactBits len) _).trans_le
        (Wave3GAuxOneSlotAndProbeCm.exactBits_depth len).le
    have hrm := CofinalIdealWinningFloorCm.read_mass R (fun p => p) len hd
    change R.mean PrivateVirtualUniform.indicator = _
    have hid : (fun a : Prop => PrivateVirtualUniform.indicator a) = PrivateVirtualUniform.indicator := rfl
    rw [← hid, ← hrm]
    apply congrArg PrivateVirtualUniform.prob
    funext w
    have hread' := Wave3GAuxOneSlotAndProbeCm.exactBits_read len (List.ofFn w) (by simp)
    have htake : (List.ofFn w).take len = List.ofFn w := List.take_of_length_le (by simp)
    have hdrop : (List.ofFn w).drop len = [] := List.drop_eq_nil_of_le (by simp)
    rw [htake, hdrop] at hread'
    have hRread : R.read (List.ofFn w) =
        some (DescendantExpandedSparseCm.sparseAnswer rs quota.positive quota.fits
          (streamOfBits (List.ofFn w)) 0 = none, []) := by
      dsimp only [R]
      rw [FairStoppedSuffix.Reader.execute_bind, hread']
      rfl
    exact propext ⟨fun ⟨a, _, hr, ha⟩ => by
      have heq := (Prod.mk.inj (Option.some.inj (hRread.symm.trans hr))).1
      exact heq ▸ ha,
      fun h => ⟨_, [], hRread, h⟩⟩
  rw [hprob_direct]
  let encodeWord : BitTape.Packet.Data retained.log2 m cc k → Word len :=
    fun a i => (LiteralSparsePacket.write a).getD i.val false
  let decodeWord : Word len → BitTape.Packet.Data retained.log2 m cc k :=
    fun w => BitTape.Packet.sample retained.log2 m cc k (streamOfBits (List.ofFn w)) 0
  have hwrite_len : ∀ a : BitTape.Packet.Data retained.log2 m cc k,
      (LiteralSparsePacket.write a).length = len := by
    intro a
    rw [LiteralSparsePacket.write_length, hlen]
  have hofFn_encode : ∀ a : BitTape.Packet.Data retained.log2 m cc k,
      List.ofFn (encodeWord a) = LiteralSparsePacket.write a := by
    intro a
    apply List.ext_getElem
    · simp [hwrite_len a]
    · intro i hi₁ hi₂
      simp [encodeWord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
  have hdecode_encode : ∀ a : BitTape.Packet.Data retained.log2 m cc k,
      decodeWord (encodeWord a) = a := by
    intro a
    have hcov : BitTape.Draw.Covers (streamOfBits (List.ofFn (encodeWord a))) 0
        (LiteralSparsePacket.write a) := by
      rw [hofFn_encode a]
      exact covers_streamOfBits (LiteralSparsePacket.write a)
    exact (BitTape.Packet.covers_write (streamOfBits (List.ofFn (encodeWord a))) 0 a).mp hcov
  have hencode_inj : Function.Injective encodeWord := by
    intro a b h
    have := congrArg decodeWord h
    rwa [hdecode_encode a, hdecode_encode b] at this
  have hcard_data : Fintype.card (BitTape.Packet.Data retained.log2 m cc k) = 2 ^ len := by
    rw [Fintype.card_congr (LiteralSparseFair.fair retained.log2 m cc k), ← hlen,
      ← Fintype.card_congr (LiteralSparseFair.rawEquiv len), KalaiExactCoin.word_card]
  have hcard_word : Fintype.card (Word len) = 2 ^ len := by
    simp [Word, Fintype.card_fin, Fintype.card_bool]
  have hcard_eq : Fintype.card (BitTape.Packet.Data retained.log2 m cc k) =
      Fintype.card (Word len) := by
    rw [hcard_data, hcard_word]
  have hbij : Function.Bijective encodeWord :=
    (Fintype.bijective_iff_injective_and_card encodeWord).mpr ⟨hencode_inj, hcard_eq⟩
  let eqv : Word len ≃ BitTape.Packet.Data retained.log2 m cc k :=
    (Equiv.ofBijective encodeWord hbij).symm
  have heqv_encode : ∀ a, eqv (encodeWord a) = a :=
    (Equiv.ofBijective encodeWord hbij).symm_apply_apply
  have hdecode_eq : ∀ w : Word len, decodeWord w = eqv w := by
    intro w
    obtain ⟨a, rfl⟩ := hbij.2 w
    rw [hdecode_encode a, heqv_encode a]
  let E : BitTape.Packet.Data retained.log2 m cc k → Prop :=
    fun t => PrivatePrefixSparseCm.missed (DescendantSparseProbabilityCm.pattern rs)
      quota.positive quota.fits 0 t.1 t.2
  have hevent : ∀ w : Word len,
      (DescendantExpandedSparseCm.sparseAnswer rs quota.positive quota.fits
        (streamOfBits (List.ofFn w)) 0 = none) ↔ E (decodeWord w) := by
    intro w
    let ans := DescendantExpandedSparseCm.sparseAnswer rs quota.positive quota.fits
      (streamOfBits (List.ofFn w)) 0
    change ans = none ↔ [Cell.bit ans.isSome] = [.bit false]
    cases ans <;> simp
  have hprob_eq : PrivateVirtualUniform.prob (fun w : Word len =>
      DescendantExpandedSparseCm.sparseAnswer rs quota.positive quota.fits
        (streamOfBits (List.ofFn w)) 0 = none) =
      PrivateVirtualUniform.prob E := by
    have h1 : (fun w : Word len =>
        DescendantExpandedSparseCm.sparseAnswer rs quota.positive quota.fits
          (streamOfBits (List.ofFn w)) 0 = none) = fun w => E (eqv w) := by
      funext w
      rw [propext (hevent w), hdecode_eq w]
    rw [h1]
    exact PrivateVirtualUniform.prob_equiv eqv E
  have hfair : PrivateVirtualUniform.prob E =
      BitZFair.law.real (BitTape.Fair.event 0 E) := by
    rw [BitTape.Fair.probability, PrivateVirtualUniform.prob_card, hcard_data, hlen]
    push_cast
    rfl
  rw [hprob_eq, hfair]
  have hsurplus : 32 * Fintype.card (DescendantSparseProbabilityCm.Column rs) ≤ retained := by
    simpa only [Fintype.card_fin, DescendantSparseProbabilityCm.Column,
      CofinalFormedSparseQuotaCm.ranked] using quota.surplus
  exact PrivatePrefixSparseCm.at_most_tenth (DescendantSparseProbabilityCm.pattern rs)
    quota.positive quota.fits quota.two 0 0 hsurplus

/-! ## 4. Phase price agreement -/

theorem sparse_phasePrice : (1 / 10 : ℝ) = Wave3GConstantBatch.phasePrice .sparse := by
  norm_num [Wave3GConstantBatch.phasePrice]

end Wave3GSparseFiniteLossCm

#print axioms Wave3GSparseFiniteLossCm.covers_streamOfBits
#print axioms Wave3GSparseFiniteLossCm.sparse_exactBits_loss
#print axioms Wave3GSparseFiniteLossCm.sparse_phasePrice
