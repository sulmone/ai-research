/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedDriverTailCm
public import SelectedPeeledRecoveryCm
public import Batteries.Tactic.OpenPrivate
import all ReachedSignedEndpointCm

@[expose] public section

/-! Identify the signed field products of the actual resident recipe
queue and canonical reply, in the physical packet order. -/
noncomputable section
namespace ReachedNarrowCRTFieldProductsCm

open BitTape BitXCode
open NativeMixedLedger (Family FieldSlot slotID)
open PhysicalSignedPeelingCm (StampedAtom)
open ExpandedSignedFieldPacketCm (occurrences copies unitTerm)
open SelectedExpandedFieldCm (SignedRow selected fieldAtoms)
open Wave3GCRTFieldPacketLink (atAtom packetValue every_packet_returns)
open GuardedPublicDependency (unitOrOne unitOrOne_spec)
open ReachedMixedLedgerCm (Ready)
open PrivateMixedDriverTailCm (Ledger)
open SelectedRationalRootsCm (chosen)
open LiteralPublicFieldRoot (evaluate)
open private chosenMap from ReachedSignedEndpointCm
open scoped Classical

set_option maxRecDepth 39000
set_option maxHeartbeats 7900000
set_option synthInstance.maxSize 125000

def slot {k : ℕ} : ℕ → FieldSlot k
  | 0=>none
  | i+1=>if h : i<k then some ⟨i,h⟩ else none

theorem slot_exact {k : ℕ} (j : FieldSlot k) : slot (slotID j)=j := by
  cases j with
  | none => rfl
  | some j => simp [slotID,slot,j.isLt]

def residue {N k : ℕ} (F : Family N k) (a : StampedAtom) : ZMod N :=
  atAtom (F.proposal (slot a.field)).m a.atom

def atomUnit {N k : ℕ} [NeZero N] (F : Family N k) (a : StampedAtom) : (ZMod N)ˣ :=
  unitOrOne (residue F a)

theorem selectedField (rows : List SignedRow) (field : ℕ) (reply : Pick.Answer)
    (o : ExpandedSignedFieldPacketCm.Occurrence) (found : o∈occurrences (selected rows field reply)) :
    o.1.field=field := by
  obtain ⟨e,mem,whereAt⟩ := List.mem_flatMap.mp found
  have same : o=(e.1,decide (e.2<0)) := (List.mem_replicate.mp whereAt).2
  subst o
  obtain ⟨r,_,fieldPart⟩ := List.mem_flatMap.mp mem
  exact beq_iff_eq.mp (List.mem_filter.mp fieldPart).2

variable {N k : ℕ} [NeZero N] {f : T}

def algebraic (F : Family N k) (l : Ledger N)
    (r : Ready (N:=N) l.resident l.windows.field l.report l.peelLimit)
    (s : ResidentRecipeQueueCm.Source N k F f) : ZMod N :=
  SelectedPeeledSquareCm.fieldValue (G:=(ZMod N)ˣ) (atomUnit F) (PrivateMixedLedgersCm.result r) (slotID s.id)

theorem packets (F : Family N k) (l : Ledger N)
    (slots : List (ResidentRecipeQueueCm.Source N k F f)) (reply : Pick.Answer) (budget : ℕ)
    (a z : ZMod N)
    (reached : MultiFieldFoldCm.outcome budget
      (PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply) a=.row z)
    (leading : ∀ s∈slots,IsUnit ((F.proposal s.id).A : ZMod N))
    (units : ∀ s∈slots,∀ o∈occurrences (selected l.signed (slotID s.id) reply),
      IsUnit (residue F o.1)) :
    ((PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply).map
      packetValue).prod =
        (slots.reverse.map (fun s=>((chosen l.retained reply).map (fun r=>algebraic F l r s)).prod)).prod := by
  let packet (s : ResidentRecipeQueueCm.Source N k F f) :=
    (ResidentFieldRecipeCm.recipe F s.id).packet l.signed reply
  let serial := PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply
  have order : serial=slots.reverse.map packet := by
    simp only [serial,PrivateMixedRecoveryQueueCm.packets,ResidentRecipeRecoveryMountCm.ready,
      ←List.map_reverse,List.map_map,Function.comp_def,packet]
  rw [show PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply=serial from rfl,
    order,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro s source
  have member := List.mem_reverse.mp source
  have found : packet s∈serial := order.symm ▸ List.mem_map_of_mem source
  obtain ⟨b,hit⟩ := every_packet_returns budget serial a z reached (packet s) found
  have certify := ResidentFieldRecipeCm.units_link F s.id l.signed reply
    (unitOrOne ((F.proposal s.id).A : ZMod N)) (unitOrOne_spec (leading s member))
  have read (o) (h : o∈occurrences (selected l.signed (slotID s.id) reply)) :
      (atomUnit F o.1 : ZMod N)=atAtom (F.proposal s.id).m o.1.atom := by
    rw [atomUnit,unitOrOne_spec (units s member o h),residue,selectedField _ _ _ o h,slot_exact]
  have value := ExpandedSignedFieldPacketCm.value_at_root certify (atomUnit F) read budget b hit
  change packetValue (packet s)=_
  rw [value]
  change ((((selected l.signed (slotID s.id) reply).map
    (fun e=>atomUnit F e.1^e.2)).prod : (ZMod N)ˣ) : ZMod N)=_
  rw [SelectedPeeledSquareCm.fields_value]
  change Units.coeHom (ZMod N)
    (((chosen l.signed reply).map (fun r=>SelectedPeeledSquareCm.fieldValue (G:=(ZMod N)ˣ) (atomUnit F) r (slotID s.id))).prod)=_
  rw [map_list_prod,Ledger.signed,chosenMap,List.map_map,List.map_map]
  rfl

end ReachedNarrowCRTFieldProductsCm

#print axioms ReachedNarrowCRTFieldProductsCm.packets
