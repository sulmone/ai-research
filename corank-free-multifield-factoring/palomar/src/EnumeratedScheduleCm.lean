/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapeClockCm
public import FreshSetupBootCm
public import Batteries.Tactic.OpenPrivate
public import BitTapeOpenBootCode
import all BitTapeOpenBootCode

public section

/-! One decoder reads every finite numerical schedule. Padding gives a
fixed plan arbitrarily late indices for the Coppersmith cutoff. -/
noncomputable section
namespace EnumeratedScheduleCm

open BitTape BitTape.Compact BitXCode BitYCost Filter
open BitXHeap (value encode)
open private untag_counted from BitTapeOpenBootCode
set_option maxRecDepth 30000
set_option maxHeartbeats 4800000

@[expose] def index (plan : T) (padding : ℕ) := BitYBatch.pack (TreeIO.token plan) padding

theorem padded (plan : T) (padding : ℕ) : padding ≤ index plan padding := by
  have valueEq : value (encode padding.size padding) = padding :=
    BitXHeap.value_encode (Nat.lt_size_self padding)
  let front := BitYBatch.tagged (encode (TreeIO.token plan).size (TreeIO.token plan)) ++ [false]
  have repr : BitYBatch.packedWord (TreeIO.token plan) padding =
      front ++ (encode padding.size padding ++ [true]) := by
    simp [BitYBatch.packedWord, front, List.append_assoc]
  rw [index, BitYBatch.pack, repr, BitXHeap.value_append front]
  rw [BitXHeap.value_append (encode padding.size padding), valueEq]
  have one : 1 ≤ (2 : ℕ)^front.length := Nat.one_le_pow _ _ (by decide)
  have padBound := Nat.mul_le_mul_right padding one
  simp only [one_mul] at padBound
  exact padBound.trans (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_add_left _ _))

theorem cofinal (plan : T) : ∃ᶠ k : ℕ in atTop, ∃ padding, k = index plan padding := by
  rw [frequently_atTop]
  exact fun low => ⟨index plan low, padded plan low, low, rfl⟩

private def planCode : T :=
  let digits := T.app (.literal (.pair OpenBoot.untag .nil)) OpenBoot.indexCode
  .fst (.app (.literal (.pair TreeIO.parse .nil)) digits)

def code : T :=
  .mk (.app (.literal (.pair TreeIO.write .nil))
    (.mk (.mk T.env.fst planCode) (.literal .nil))) (.literal (num 1))

@[expose] def packet (N : ℕ) (plan : T) := T.pair (num N) plan

@[expose] def visits (N : ℕ) (plan : T) (padding : ℕ) :=
  16 * ((index plan padding).size + 1) + 16 * (TreeIO.width plan + 1) +
    40 * TreeIO.width plan + 40 * TreeIO.width (packet N plan) + 90

private theorem selected (N k limit : ℕ) :
    Within OpenBoot.indexCode (BitXCursor.Heap.inputCode N (BitYBatch.pack k limit) [])
      (num k) (16 * (k.size + 1) + 5) := by
  let e := BitXCursor.Heap.inputCode N (BitYBatch.pack k limit) []
  have value : Within T.env.snd.fst e (num (BitYBatch.pack k limit)) 3 := Within.env.right.left
  rw [num, BitYBatch.pack_word] at value
  simp only [BitYBatch.packedWord, List.append_assoc, List.singleton_append] at value
  have count := untag_counted (encode k.size k) (encode limit.size limit ++ [true]) .nil
  rw [BitXHeap.encode_length] at count
  exact (Within.app Within.literal value count).mono (by omega)

theorem counted (N : ℕ) (plan : T) (padding limit : ℕ) :
    Within code (BitXCursor.Heap.inputCode N (BitYBatch.pack (index plan padding) limit) [])
      (.pair (num (TreeIO.token (packet N plan))) (num 1)) (visits N plan padding) := by
  let token := TreeIO.token plan
  let e := BitXCursor.Heap.inputCode N (BitYBatch.pack (index plan padding) limit) []
  have first := selected N (index plan padding) limit
  rw [index, num, BitYBatch.pack_word] at first
  simp only [BitYBatch.packedWord, List.append_assoc, List.singleton_append] at first
  have untag := untag_counted (encode token.size token) (encode padding.size padding ++ [true]) .nil
  rw [BitXHeap.encode_length] at untag
  have tsize : token.size = TreeIO.width plan := TreeIO.size plan
  have digits := Within.app Within.literal first untag
  have representation : T.bits (encode token.size token) = T.bits (TreeIO.word plan) := by rw [← num, TreeIO.number]
  rw [representation] at digits
  have read := TreeIO.reads plan [] .nil
  rw [List.append_nil] at read
  have parsed := (Within.app Within.literal digits read).left
  have n : Within T.env.fst e (num N) 2 := Within.env.left
  have write := TreeIO.writes (packet N plan) [] .nil
  rw [List.append_nil] at write
  have bound := Within.app Within.literal ((n.mk parsed).mk Within.literal) write
  rw [← TreeIO.number] at bound
  exact (bound.mk Within.literal).mono (by unfold visits index; omega)

def inner := OpenBoot.copy.seq (OpenBoot.wire.subcall (Pair.block code))

def block : Block Stack := Mod.Mount.hide inner

private theorem mounted (N j cutoff work : ℕ) (data : T)
    (certificate : Within code (BitXCursor.Heap.inputCode N j [])
      (.pair (num (TreeIO.token data)) (num 1)) work) :
    ∃ ticks, block.Exec (source N j cutoff) (FreshSetupBootCm.configured N j cutoff data) ticks := by
  let m := Block.fill Unit (source N j cutoff)
  let s : Store OpenBoot.Wide Cell := Sum.elim (source N j cutoff) (fun _ => bin j)
  let z := Block.fill Unit (FreshSetupBootCm.configured N j cutoff data)
  have copied : OpenBoot.copy.Exec m s (3 * (bin j).length + 4) :=
    Block.copy_exec _ _ Sum.inl_ne_inr rfl rfl rfl (by
      rintro (_ | right) h
      · rfl
      · cases right; exact (h rfl).elim)
  have decoded := OpenBoot.wire.subrun (Pair.exec certificate) (m := s) (s := z)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> first | rfl | exact TreeIO.bin_token _)
    (by
      rintro (i | right) h
      · cases i <;> first | rfl | cases h
      · cases right; cases h)
  exact ⟨_, Mod.Mount.hide_exec (P := inner) (copied.seq decoded)⟩

theorem exec (N : ℕ) (plan : T) (padding limit cutoff : ℕ) :
    let j := BitYBatch.pack (index plan padding) limit
    ∃ work, block.Exec (source N j cutoff) (FreshSetupBootCm.configured N j cutoff (packet N plan)) work :=
  mounted _ _ _ _ _ (counted N plan padding limit)

end EnumeratedScheduleCm

#print axioms EnumeratedScheduleCm.cofinal
#print axioms EnumeratedScheduleCm.exec
