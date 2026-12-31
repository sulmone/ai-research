/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SelectedExpandedFieldCm
public import Wave3GCRTRecoveryPacketClock
public import Batteries.Tactic.OpenPrivate
import all BitArchiveProductCost

@[expose] public section

/-! Price the physical signed numerator and denominator leaf widths
using the same actual absolute occurrence inventory. -/
noncomputable section
namespace ExpandedSignedFieldClockCm

open BitTape
open LiteralPublicOrder (Word initial initial_length)
open ExpandedSignedSplitCm (SignedAtom)
open ExpandedSignedFieldPacketCm (Link occurrences denominatorWords denominatorWord numerator numeratorWord)
open BitPublicProductsPrice (small atom_word scaled_atom productWidth productPrice rectangular)
open BitPublicLiftPrice (WordBound)
open BitPublicOrderClock (productRun product_value)
open private BitArchiveProductCost.initial_mass from BitArchiveProductCost

set_option maxHeartbeats 1400000
set_option maxRecDepth 30000

theorem bounds {N : ℕ} {p : MultiFieldFoldCm.Packet N} {m : ZMod N} {xs : List SignedAtom}
    (link : Link p m xs) (h : ℕ) (degree : 2 ≤ p.modulus.length)
    (lead : link.leading.natAbs.size ≤ h)
    (points : ∀ o ∈ occurrences xs, small h o.1.atom) :
    (∀ q ∈ p.factors, WordBound p.modulus.length (3*h+1) q) ∧
      (∀ q ∈ denominatorWords p.modulus link.leading xs, WordBound p.modulus.length (3*h+1) q) := by
  constructor
  · intro q member
    rw [link.factors_eq] at member
    obtain ⟨o, mem, rfl⟩ := List.mem_map.mp member
    have base := scaled_atom link.leading h lead o.1.atom (points o mem)
    exact ⟨base.len.trans degree, base.bits⟩
  · intro q member
    obtain ⟨o, mem, rfl⟩ := List.mem_map.mp member
    cases flag : o.2
    · simp only [denominatorWord, flag, Bool.false_eq_true, ite_false]
      refine ⟨le_of_eq (initial_length _ _), ?_⟩
      have mass := Nat.size_le_size (BitArchiveProductCost.initial_mass p.modulus.length link.leading)
      exact mass.trans (by omega)
    · simp only [denominatorWord, flag, ite_true]
      have base := atom_word link.leading h lead o.1.atom (points o mem)
      exact ⟨base.len.trans degree, base.bits.trans (by omega)⟩

theorem packet_price {N : ℕ} [NeZero N] {p : MultiFieldFoldCm.Packet N}
    {m : ZMod N} {xs : List SignedAtom} (link : Link p m xs) (budget h : ℕ)
    (degree : 2 ≤ p.modulus.length) (lead : link.leading.natAbs.size ≤ h)
    (points : ∀ o ∈ occurrences xs, small h o.1.atom) :
    p.cost budget ≤ Wave3GCRTRecoveryPacketClock.packetCeiling budget h
      (productWidth p.modulus (occurrences xs).length h) p ∧
    (productRun budget p.modulus (denominatorWords p.modulus link.leading xs) (initial p.modulus.length 1)).2 ≤
      productPrice budget p.modulus (occurrences xs).length h := by
  let den := denominatorWords p.modulus link.leading xs
  obtain ⟨upper, lower⟩ := bounds link h degree lead points
  obtain ⟨denFit, denWork⟩ := rectangular budget p.modulus p.positive h den lower
  have count : den.length = (occurrences xs).length := List.length_map _
  have reachable : p.denominator = (productRun budget p.modulus den (initial p.modulus.length 1)).1 :=
    link.denominator_eq.trans (product_value _ _ _ _).symm
  rw [← reachable, count] at denFit
  exact ⟨Wave3GCRTRecoveryPacketClock.packet_cost budget h _ p upper denFit.len denFit.bits,
    by simpa only [count] using denWork⟩

end ExpandedSignedFieldClockCm

#print axioms ExpandedSignedFieldClockCm.packet_price
