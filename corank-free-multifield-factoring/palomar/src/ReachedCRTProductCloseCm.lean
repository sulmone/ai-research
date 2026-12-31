/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactFactorReturnCm
public import ExpandedRadixRecoveryCm
public import ReachedRecoverStageCm
import all CompactFactorReturnCm

public section

/-! Read the reached packet sequence and both physical roots. Run the
ordered Hensel product and the square/GCD guard, then return one result. -/
noncomputable section
namespace ReachedCRTProductCloseCm

open BitTape BitTape.PreHit.Main
open BitTape.Pick.Scalar (num)
open ExpandedRadixRecoveryCm (injection)
open scoped Classical

set_option maxRecDepth 31500
set_option maxHeartbeats 5300000

abbrev Field := MultiFieldFactorCm.Tape
abbrev Tape := CompactFactorReturnCm.Tape ⊕ Fin 3

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (output : Store Compact.Stack Cell) (f : Store Field Cell) (source : Store (Fin 3) Cell) :
    Store Tape Cell := Sum.elim (CompactFactorReturnCm.bank output f) source

@[expose] def packetsAt : Tape := .inr 0
@[expose] def publicAt : Tape := .inr 1
@[expose] def privateAt : Tape := .inr 2

private def packetsTo : Tape := .inl (.inr (.inl (.inl .src)))
private def publicTo : Tape := .inl (.inr (.inl (.inr true)))
private def privateTo : Tape := .inl (.inr (.inr .rational))

private def fieldPort (i : Field) : Tape := .inl (.inr i)
private def useField := injection fieldPort (fun _ _ h => Sum.inr.inj (Sum.inl.inj h))
private def useReturn := injection (J:=Tape) Sum.inl (fun _ _ h => Sum.inl.inj h)

private def copyPackets := Block.copy packetsAt packetsTo (by nofun)
private def copyPublic := Block.copy publicAt publicTo (by nofun)
private def copyPrivate := Block.copy privateAt privateTo (by nofun)
def prepare := (copyPackets.seq copyPublic).seq copyPrivate
def block := (prepare.seq (useField.subcall MultiFieldFactorCm.block)).seq
  (useReturn.subcall CompactFactorReturnCm.block)

@[expose] def sources (packets rationalBits privateBits : List Cell) : Store (Fin 3) Cell
  | ⟨0,_⟩ => packets
  | ⟨1,_⟩ => rationalBits
  | ⟨2,_⟩ => privateBits

@[expose] def field (N : ℕ) (packets rationalBits privateBits : List Cell) : Store Field Cell :=
  MultiFieldFactorCm.bank (Loader.pack (Loader.plain packets [] [] []) (num N.size N) rationalBits) privateBits [] []

@[expose] def start (N : ℕ) (c : ReachedRecoverStageCm.Scratch) (src : Store (Fin 3) Cell) :=
  bank (ReachedRecoverStageCm.initial N c) (field N [] [] []) src

@[expose] def copying (src : Store (Fin 3) Cell) := 3*(src 0).length+4+1+
  (3*(src 1).length+4)+1+(3*(src 2).length+4)

theorem mounted (N : ℕ) (c : ReachedRecoverStageCm.Scratch) (src : Store (Fin 3) Cell) :
    prepare.Exec (start N c src)
      (bank (ReachedRecoverStageCm.initial N c) (field N (src 0) (src 1) (src 2)) src) (copying src) := by
  let s (p a z : List Cell) := bank (ReachedRecoverStageCm.initial N c) (field N p a z) src
  have a := Block.copy_exec packetsAt packetsTo (by nofun) (m:=s [] [] []) (s:=s (src 0) [] [])
    rfl rfl rfl (by
      rintro ((_|((i|i)|x))|slot) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases i <;> rfl
      · cases x <;> rfl
      · rfl)
  have b := Block.copy_exec publicAt publicTo (by nofun) (m:=s (src 0) [] []) (s:=s (src 0) (src 1) [])
    rfl rfl rfl (by
      rintro ((_|((i|i)|x))|slot) off
      · rfl
      · cases i <;> rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases x <;> rfl
      · rfl)
  have d := Block.copy_exec privateAt privateTo (by nofun) (m:=s (src 0) (src 1) []) (s:=s (src 0) (src 1) (src 2))
    rfl rfl rfl (by
      rintro ((_|((i|i)|x))|slot) off
      · rfl
      · cases i <;> rfl
      · cases i <;> rfl
      · cases x <;> first | rfl | exact (off rfl).elim
      · rfl)
  exact (a.seq b).seq d

theorem reached {N : ℕ} [NeZero N] (A : ℕ) (ps : List (MultiFieldFoldCm.Packet N))
    (privateRoot publicRoot : ZMod N) (big : 1<N) (c : ReachedRecoverStageCm.Scratch)
    (src : Store (Fin 3) Cell) (packets : src 0 = MultiFieldFoldCm.stream ps)
    (rationalTape : src 1 = num N.size publicRoot.val) (privateTape : src 2 = num N.size privateRoot.val) :
    let y := MultiFieldFoldCm.outcome A ps publicRoot
    let result := MultiFieldFactorCm.result A privateRoot y
    ∃ out spent, block.Exec (start N c src) out spent ∧
      (∀ i, out (.inl (.inl i)) = Compact.output N result i) ∧
      (∀ d, result = some d → BitXHeap.Safe N d) := by
  intro y result
  let original := ReachedRecoverStageCm.initial N c
  have prep := mounted N c src
  rw [packets,rationalTape,privateTape] at prep
  obtain ⟨carry,fold⟩ := MultiFieldFactorCm.exec A ps privateRoot publicRoot big
  have paid := useField.subrun fold
    (m:=bank original (field N (MultiFieldFoldCm.stream ps) (num N.size publicRoot.val) (num N.size privateRoot.val)) src)
    (s:=bank original (MultiFieldFactorCm.output A privateRoot carry y) src)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro ((_|f)|_) h
      · rfl
      · have found := useField.forward f (.inl (.inr f)) rfl
        rw [found] at h
        cases h
      · rfl)
  let f := MultiFieldFactorCm.output A privateRoot carry y
  have payload : f MultiFieldFactorCm.factorSlot = Arena.payload N.size result := by
    exact CompactFactorReturnCm.payload_eq N.size result
  have returned := CompactFactorReturnCm.of_output N c.index c.limit c.clock result f payload rfl
  let out := bank (Compact.output N result) (CompactFactorReturnCm.drained f) src
  have move := useReturn.subrun returned (m:=bank original f src) (s:=out)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · have found := useReturn.forward i (.inl i) rfl
        rw [found] at h
        cases h
      · rfl)
  exact ⟨out,_,(prep.seq paid).seq move,fun _=>rfl,fun d proof=>MultiFieldFactorCm.safe A privateRoot y d proof⟩

end ReachedCRTProductCloseCm

#print axioms ReachedCRTProductCloseCm.reached
