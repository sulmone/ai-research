/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MultiFieldFoldCm
public import BitPublicProductsPrice
public import BitPublicFieldReserve
public import Wave3GCRTFieldPacketLink
public import Batteries.Tactic.OpenPrivate
import all BitPublicProductsPrice
import all BitPublicFieldReserve
import all BitArchiveProductCost

@[expose] public section

noncomputable section

namespace Wave3GCRTRecoveryPacketClock

open BitTape
open BitTape.Order.Stream (words)
open LiteralPublicOrder (Word initial initial_length)
open BitArchiveProductCost (mass)
open BitPublicProductsPrice (productWidth productPrice rectangular small scaled_atom)
open BitPublicFieldReserve (answerCeiling answer_ceiling)
open BitPublicLiftPrice (WordBound)
open BitPublicOrderClock (productRun product_value)
open MainInternalRequestLoop (Atom)
open scoped Classical BigOperators
open private BitArchiveProductCost.initial_mass from BitArchiveProductCost

set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

variable {N : ℕ} [NeZero N]

/-- Price the actual physical field packet. The coefficient-product
charge uses its own selected factor count. The Hensel answer charge
uses the bit width of that resulting monic-order product. -/
def packetCeiling (budget h denBits : ℕ) (p : MultiFieldFoldCm.Packet N) : ℕ :=
  2*(p.prefix.length+4+1+((words p.factors).length+1)+1+
    36*productPrice budget p.modulus p.factors.length h+1+
    BitTape.Order.Answer.price N p.modulus.length
      (answerCeiling budget N p.modulus (productWidth p.modulus p.factors.length h) denBits))+2

theorem packet_cost (budget h denBits : ℕ) (p : MultiFieldFoldCm.Packet N)
    (leaves : ∀ q∈p.factors,WordBound p.modulus.length (3*h+1) q)
    (denLength : p.denominator.length  ≤  p.modulus.length)
    (denMass : (mass p.denominator).size  ≤  denBits) :
    p.cost budget  ≤  packetCeiling budget h denBits p := by
  obtain ⟨product,work⟩ :=
    rectangular budget p.modulus p.positive h p.factors leaves
  have exactProduct : (productRun budget p.modulus p.factors p.initial).1=p.product :=
    product_value _ _ _ _
  change WordBound p.modulus.length (productWidth p.modulus p.factors.length h)
    (productRun budget p.modulus p.factors p.initial).1 at product
  change (productRun budget p.modulus p.factors p.initial).2 ≤
    productPrice budget p.modulus p.factors.length h at work
  rw [exactProduct] at product
  have answerTicks := answer_ceiling budget p.modulus p.product p.denominator p.root
    (productWidth p.modulus p.factors.length h) denBits p.positive product.len denLength product.bits denMass
  have answer :
      BitTape.Order.Answer.price N p.modulus.length
        (BitPublicModularClock.answerRun budget p.modulus p.product p.denominator p.root).2  ≤ 
      BitTape.Order.Answer.price N p.modulus.length
        (answerCeiling budget N p.modulus (productWidth p.modulus p.factors.length h) denBits) := by
    unfold BitTape.Order.Answer.price BitTape.Order.Answer.fee
    gcongr
  unfold MultiFieldFoldCm.Packet.cost packetCeiling
  gcongr

/-- The numerator words of an actual linked itinerary packet satisfy the
rectangular bound from the bit widths of the selected atoms and leading
coefficient. The denominator comes from the same coefficient order. -/
theorem linked_cost (budget h : ℕ) (p : MultiFieldFoldCm.Packet N) (m : ZMod N) (atoms : List Atom)
    (linked : Wave3GCRTFieldPacketLink.Link budget p m atoms)
    (degree : 2  ≤  p.modulus.length) (leadWidth : linked.leading.natAbs.size  ≤  h)
    (pointWidths : ∀ a∈atoms,small h a) :
    p.cost budget  ≤  packetCeiling budget h (productWidth p.modulus atoms.length h) p := by
  have smallNum : ∀ q∈p.factors,WordBound p.modulus.length (3*h+1) q := by
    intro q member
    rw [linked.numerator_words,BitPublicBackendClock.atoms_value] at member
    obtain ⟨a,present,rfl⟩ := List.mem_map.mp member
    have base := scaled_atom linked.leading h leadWidth a (pointWidths a present)
    exact ⟨base.len.trans degree,base.bits⟩
  let denominators := BitTape.Order.Field.factors p.modulus linked.leading atoms
  have smallDen : ∀ q∈denominators,WordBound p.modulus.length (3*h+1) q := by
    intro q member
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    constructor
    · rw [initial_length]
    · have massBound := BitArchiveProductCost.initial_mass p.modulus.length linked.leading
      exact (Nat.size_le_size massBound).trans (by omega)
  obtain ⟨denFit,_⟩ := rectangular budget p.modulus p.positive h denominators smallDen
  have denom : p.denominator=(productRun budget p.modulus denominators (initial p.modulus.length 1)).1 := by
    rw [linked.denominator_word]
    rfl
  have count : denominators.length=atoms.length := List.length_map _
  rw [←denom,count] at denFit
  exact packet_cost budget h _ p smallNum denFit.len denFit.bits

private theorem list_le {X : Type} (rows : List X) (f g : X → ℕ)
    (valid : ∀ x∈rows,f x ≤ g x) : (rows.map f).sum ≤ (rows.map g).sum := by
  induction rows with
  | nil => exact le_rfl
  | cons a rest ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (valid a List.mem_cons_self)
      (ih (fun r mem=>valid r (List.mem_cons_of_mem _ mem)))

theorem square_sum {X : Type} (jobs : List X) (volume : X → ℕ) :
    (jobs.map (fun j=>volume j^2)).sum ≤ (jobs.map volume).sum^2 := by
  induction jobs with
  | nil => simp
  | cons j rest ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    calc
      _  ≤  volume j^2+(rest.map volume).sum^2 := Nat.add_le_add_left ih _
      _  ≤  _ := by
        rw [show (volume j+(rest.map volume).sum)^2 =
          volume j^2+(rest.map volume).sum^2+2*volume j*(rest.map volume).sum by ring]
        exact Nat.le_add_right _ _

omit [NeZero N] in
/-- Aggregate by the sum of selected factor counts. This avoids paying
the largest packet's quadratic bound once for every possible field. -/
theorem actual_fold_ceiling (budget constant : ℕ) (packets : List (MultiFieldFoldCm.Packet N))
    (perPacket : ∀ p∈packets,p.cost budget+MultiFieldFoldCm.advanceCost N+3 ≤ 
      constant*(p.factors.length+1)^2) :
    MultiFieldFoldCm.bill budget packets  ≤ 
      constant*((packets.map (fun p=>p.factors.length+1)).sum)^2+
        (MultiFieldFoldCm.stream packets).length+1 := by
  have paid := list_le packets (fun p=>p.cost budget+MultiFieldFoldCm.advanceCost N+3)
    (fun p=>constant*(p.factors.length+1)^2) perPacket
  have sum_mul (ps : List (MultiFieldFoldCm.Packet N)) :
      (ps.map (fun p=>constant*(p.factors.length+1)^2)).sum=
      constant*(ps.map (fun p=>(p.factors.length+1)^2)).sum := by
    induction ps with
    | nil => simp
    | cons a ps ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.mul_add]
  rw [sum_mul] at paid
  have quadratic := Nat.mul_le_mul_left constant (square_sum packets (fun p=>p.factors.length+1))
  unfold MultiFieldFoldCm.bill
  omega

end Wave3GCRTRecoveryPacketClock

#print axioms Wave3GCRTRecoveryPacketClock.packet_cost
#print axioms Wave3GCRTRecoveryPacketClock.linked_cost
#print axioms Wave3GCRTRecoveryPacketClock.actual_fold_ceiling
