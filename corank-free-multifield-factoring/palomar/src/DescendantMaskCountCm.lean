/- SPDX-License-Identifier: Apache-2.0 -/
module

public import LiveDescendantRadixMaskCm
public import BitTapeCountdown
public import BitTapeRationalBranch
import all BitTapeCountdown
import all BitTapeRationalBranch

public section

/-! Count the actual true cells of the descendant retention mask.
Read only a copy so solver row selection sees the exact same mask. -/
noncomputable section
namespace DescendantMaskCountCm

open BitTape BitXCode BitTape.Packing
open BitTape.Countdown (code period work)

set_option maxRecDepth 29500
set_option maxHeartbeats 3600000

inductive CountPort where | src | count | carry
  deriving DecidableEq

@[expose] instance : Fintype CountPort := ⟨{.src,.count,.carry}, by intro p; cases p <;> simp⟩

@[expose] def bank (src count carry : List Cell) : Store CountPort Cell
  | .src => src
  | .count => count
  | .carry => carry

private def countLink : Link Bool CountPort where
  toSlot | false => some .count | true => some .carry
  fromSlot | .count => some false | .carry => some true | _ => none
  forward := by intro i p h; cases i <;> cases h <;> rfl
  backward := by intro p i h; cases p <;> cases h <;> rfl

private def inc := countLink.call Countdown.rule (.scan true) .done Countdown.stopped
private def popRule (_ : View CountPort Cell) : CountPort → Cmd Cell
  | .src => .pop
  | _ => .stay
private def pop := Order.Control.one popRule
private def isTrue (peek : View CountPort Cell) := peek .src == some (.bit true)
private def step := Rational.Branch.choose isTrue (inc.seq pop) pop
def counter := step.loop .src

private theorem bumped (tail : List Cell) (n : ℕ) :
    inc.Exec (bank tail (bits (code n)) []) (bank tail (bits (code (n+1))) [])
      (2*Countdown.borrow (code (n+1))+3) :=
  countLink.invoke Countdown.stopped (Countdown.up n)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)

private theorem popped (tail : List Cell) (c : Cell) (n : ℕ) :
    pop.Exec (bank (c::tail) (bits (code n)) []) (bank tail (bits (code n)) []) 1 :=
  Order.Control.exec popRule _ _ (by intro i; cases i <;> rfl)

theorem counted (bs : List Bool) (n : ℕ) :
    counter.Exec (bank (bits bs) (bits (code n)) []) (bank [] (bits (code (n+bs.count true))) [])
      (5*bs.length + work (bs.count true) n + 1) := by
  induction bs generalizing n with
  | nil => exact Block.exit step rfl
  | cons h bs ih =>
    cases h
    · have localStep := Rational.Branch.choose_no (P:=inc.seq pop) (cond:=isTrue) rfl
        (popped (bits bs) (.bit false) n)
      have ran := localStep.iter (i:=CountPort.src) (by simp [bank, bits]) (ih n)
      simpa [counter, step, bits, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ran
    · have localStep := Rational.Branch.choose_yes (D:=pop) (cond:=isTrue) rfl
        ((bumped (.bit true::bits bs) n).seq (popped (bits bs) (.bit true) (n+1)))
      have ran := localStep.iter (i:=CountPort.src) (by simp [bank, bits]) (ih (n+1))
      simp only [List.count_cons, beq_self_eq_true, ite_true, List.length_cons, work]
      rw [show n+(bs.count true+1) = (n+1)+bs.count true by omega]
      exact ran.mono (by unfold period; omega)

abbrev Live := LiveDescendantRadixMaskCm.Port
abbrev Port := Live ⊕ CountPort

local instance : DecidableEq Port := Classical.decEq _

@[expose] def place (live : Store Live Cell) (ct : Store CountPort Cell) : Store Port Cell := Sum.elim live ct

@[expose] def countPort : Port := .inr .count
private def countInput : Port := .inr .src

private def liveLink : Link Live Port where
  toSlot p := some (.inl p)
  fromSlot | .inl p => some p | _ => none
  forward := by intro p q h; cases h; rfl
  backward := by rintro (_|_) p h <;> cases h; rfl

private def workerLink : Link CountPort Port where
  toSlot p := some (.inr p)
  fromSlot | .inr p => some p | _ => none
  forward := by intro p q h; cases h; rfl
  backward := by rintro (_|_) p h <;> cases h; rfl

private def copy := Block.copy (.inl LiveDescendantRadixMaskCm.maskPort : Port) countInput (by nofun)
private def compute := workerLink.subcall counter

def countMask := copy.seq compute
def block := (liveLink.subcall LiveDescendantRadixMaskCm.block).seq countMask

@[expose] def decisions (certs : List PrivateCompletionMaskCm.Certificate) (req : List (List ℕ)) :=
  req.map (List.all · (PrivateCompletionMaskCm.covered certs))

theorem countMask_exec (live : Store Live Cell) (bs : List Bool)
    (actual : live LiveDescendantRadixMaskCm.maskPort = bits bs) :
    countMask.Exec (place live (bank [] [] [])) (place live (bank [] (bits (code (bs.count true))) []))
      (3*bs.length+4+1+(18*bs.length+4*(bs.count true).size+1)) := by
  let waiting := place live (bank (bits bs) [] [])
  let done := place live (bank [] (bits (code (bs.count true))) [])
  have copied := Block.copy_exec (.inl LiveDescendantRadixMaskCm.maskPort : Port) countInput (by nofun)
    (m:=place live (bank [] [] [])) (s:=waiting) actual rfl rfl (by
      rintro (_|p) h
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim)
  have raw := counted bs 0
  simp only [Nat.zero_add] at raw
  have evaluated := workerLink.subrun raw (m:=waiting) (s:=done)
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl)
    (by rintro (_|_) h <;> first | rfl | cases h)
  have width := List.count_le_length (a:=true) (l:=bs)
  have payment := Countdown.work_le (bs.count true) 0
  rw [Nat.add_zero] at payment
  have f : 5*bs.length+work (bs.count true) 0+1 ≤ 18*bs.length+4*(bs.count true).size+1 := by omega
  simpa only [countMask, copy, compute, done, bits, List.length_map] using copied.seq (evaluated.mono f)

theorem mounted (band : Store LiveDescendantRadixMaskCm.Live Cell) (req : List (List ℕ))
    (tags : List PairedBandTargetQueueCm.Tag) (w M : ℕ)
    (liveRequests : band LiveDescendantRadixMaskCm.requestPort = Survey.records req 0)
    (liveCertificates : band LiveDescendantRadixMaskCm.certificatePort = (PairedBandTargetQueueCm.frames tags).reverse)
    (rowWidth : Survey.largest req ≤ w) (numericWidth : w ≤ M)
    (keyFit : ∀ k ∈ PrivateRadixQueriesCm.keys req 0, k < 2^w)
    (ticketFit : (PrivateRadixQueriesCm.keys req 0).length ≤ 2^w)
    (certFit : ∀ c ∈ PrivateCompletionDictionaryCm.records tags,
      PrivateRadixQueriesCm.primeKey c.1 < 2^w ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c) ≤ M) :
    let certs := PrivateCompletionDictionaryCm.records tags
    let bs := decisions certs req
    let start := LiveDescendantRadixMaskCm.bank band
      (DescendantInstalledRadixMaskCm.input LiveDescendantRadixMaskCm.blank w [] []) []
    ∃ last,
      let result := LiveDescendantRadixMaskCm.bank band
        (DescendantInstalledRadixMaskCm.output LiveDescendantRadixMaskCm.blank w last certs req) []
      let final := place result (bank [] (bits (code (bs.count true))) [])
      block.Exec (place start (bank [] [] [])) final
        (LiveDescendantRadixMaskCm.setupFee certs req + 1 + DescendantInstalledRadixMaskCm.fee w M certs req + 1 +
          (3*bs.length+4+1+(18*bs.length+4*(bs.count true).size+1))) ∧
        final countPort = Compact.bin (bs.count true) ∧
        final (.inl LiveDescendantRadixMaskCm.maskPort) = bits bs := by
  intro certs bs start
  obtain ⟨last, machine, mask⟩ := LiveDescendantRadixMaskCm.mounted band req tags w M liveRequests liveCertificates
    rowWidth numericWidth keyFit ticketFit certFit
  let result := LiveDescendantRadixMaskCm.bank band
    (DescendantInstalledRadixMaskCm.output LiveDescendantRadixMaskCm.blank w last certs req) []
  have scan := liveLink.subrun machine (m:=place start (bank [] [] [])) (s:=place result (bank [] [] []))
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  have counted := countMask_exec result bs mask
  exact ⟨last, scan.seq counted, rfl, mask⟩

end DescendantMaskCountCm

#print axioms DescendantMaskCountCm.mounted
