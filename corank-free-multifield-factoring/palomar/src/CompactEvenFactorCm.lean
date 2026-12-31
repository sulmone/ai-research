/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapePanel
public import BitTapeVerifyFinish
public import BitTapeChoice
import all BitTapePanel
import all BitTapeVerifyFinish
import all BitTapeChoice

public section

/-! Test the low bit of the canonical Compact input before entering
the odd-composite search. The existing verifier pads and checks the
literal candidate 2, and the modulus tape is retained. -/
noncomputable section
namespace CompactEvenFactorCm

open BitTape
open BitTape.Compact (Stack bin setup output)
open BitXHeap (encode value Safe verify)
open BitTape.Verify (finishValue padded)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 3300000

@[expose] def lowEven (v : View Stack Cell) : Bool := decide (v .x=some (.bit false))

theorem lowEven_eq (N : ℕ) (positive : 0<N) (j f : List Cell) :
    lowEven (peek (setup (bin N) j f [] [] []))=decide (2∣N) := by
  have width : 0<N.size := Nat.size_pos.mpr positive
  cases len : N.size with
  | zero => omega
  | succ n =>
    change decide ((bin N).head?=some (.bit false))=_
    unfold bin
    rw [len,encode]
    by_cases even : 2∣N
    · have mod : N%2=0 := Nat.mod_eq_zero_of_dvd even
      simp [bits,mod,even]
    · have mod : N%2=1 := by
        have h : N%2≠0 := fun z=>even (Nat.dvd_of_mod_eq_zero z)
        omega
      simp [bits,mod,even]

@[expose] def two : List Bool := [false,true]

@[expose] def checked (N : ℕ) : Option ℕ := finishValue (encode N.size N) two

private theorem value_zeros (n : ℕ) : value (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,ih]

theorem pad_two (w : ℕ) (fit : 2≤w) : padded w two=encode w 2 := by
  have h : two.length≤w := fit
  have val : value (padded w two)=2 := by
    rw [padded,List.take_of_length_le h,BitXHeap.value_append,value_zeros]; rfl
  exact (BitXHeap.encode_value (padded w two)).symm.trans (by rw [BitTape.Verify.padded_length,val])

theorem checked_eq (N : ℕ) : checked N = if 2<N ∧ 2∣N then some 2 else none := by
  unfold checked
  rw [BitTape.Verify.finish_eq,BitXHeap.encode_length]
  by_cases wide : 2≤N.size
  · have fit : two.length≤N.size := wide
    rw [ite_eq_left fit,pad_two N.size wide]
    have bound : (2:ℕ)<2^N.size :=
      (by decide : (2:ℕ)<2^2).trans_le (Nat.pow_le_pow_right (by decide) wide)
    have checkedPair :
        verify (encode N.size N) (encode N.size 2)=true ↔ (2<N ∧ 2∣N) := by
      rw [BitXHeap.verify_iff _ _ (by simp),BitXHeap.value_encode (Nat.lt_size_self _),BitXHeap.value_encode bound]
      simp
    rw [BitXHeap.value_encode bound]
    by_cases safe : 2<N ∧ 2∣N
    · rw [ite_eq_left safe,ite_eq_left (checkedPair.mpr safe)]
    · have no : ¬verify (encode N.size N) (encode N.size 2)=true := fun h=>safe (checkedPair.mp h)
      rw [ite_eq_right no,ite_eq_right safe]
  · have fit : ¬two.length≤N.size := wide
    rw [ite_eq_right fit]
    have width : N.size≤1 := by omega
    have limit : N<2 :=
      (Nat.lt_size_self N).trans_le (by simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) width))
    exact (ite_eq_right (fun h=>by have := h.1; omega)).symm

theorem checked_safe {N d : ℕ} (hit : checked N=some d) : Safe N d := by
  rw [checked_eq] at hit
  split at hit
  next guard =>
    cases hit
    exact ⟨by decide,guard.1,guard.2⟩
  next => cases hit

theorem checked_even (N : ℕ) (large : 4≤N) (even : 2∣N) : checked N=some 2 := by
  rw [checked_eq,ite_eq_left ⟨by omega,even⟩]

private def wire : Link BitTape.Verify.Finish.Port Stack where
  toSlot
    | .x => some .x
    | .raw => some .clock
    | .d => some .d
    | .status => some .flag
  fromSlot
    | .x => some .x
    | .clock => some .raw
    | .d => some .d
    | .flag => some .status
    | _ => none
  forward := by intro i target h; cases i <;> cases h <;> rfl
  backward := by intro i target h; cases i <;> cases h <;> rfl

private def literalTwo := (Panel.push .clock (.bit true)).seq (Panel.push .clock (.bit false))
private def validate := wire.subcall BitTape.Verify.Finish.block
private def cleanup := (Block.clear (.j : Stack)).seq (Block.clear .f)

def validator : Block Stack := (literalTwo.seq validate).seq cleanup

@[expose] def price (N : ℕ) (j f : List Cell) : ℕ :=
  (3+1+BitTape.Verify.Finish.price N.size 2)+1+((j.length+2)+1+(f.length+2))

theorem validated (N : ℕ) (j f : List Cell) :
    validator.Exec (setup (bin N) j f [] [] []) (output N (checked N)) (price N j f) := by
  let initial := setup (bin N) j f [] [] []
  let high := setup (bin N) j f [.bit true] [] []
  let literal := setup (bin N) j f (bits two) [] []
  let d := checked N
  let verified := setup (bin N) j f [] (Arena.payload N.size d) [.bit d.isSome]
  let kept := setup (bin N) [] f [] (Arena.payload N.size d) [.bit d.isSome]
  have a : (Panel.push .clock (.bit true)).Exec initial high 1 :=
    Panel.push_exec _ _ rfl (by intro p h; cases p <;> first | rfl | exact (h rfl).elim)
  have b : (Panel.push .clock (.bit false)).Exec high literal 1 :=
    Panel.push_exec _ _ rfl (by intro p h; cases p <;> first | rfl | exact (h rfl).elim)
  have candidate : BitTape.Verify.Finish.candidate (encode N.size N) two = Arena.payload N.size d := by
    unfold BitTape.Verify.Finish.candidate
    rw [BitXHeap.encode_length]
    change (match checked N with | some a => bits (encode N.size a) | none => []) =
      Arena.payload N.size (checked N)
    cases checked N <;> rfl
  have verifiedRun := BitTape.Verify.Finish.exec (encode N.size N) two
  rw [BitXHeap.encode_length,candidate] at verifiedRun
  have c : validate.Exec literal verified (BitTape.Verify.Finish.price N.size 2) :=
    wire.subrun verifiedRun (m:=literal) (s:=verified)
      (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl)
      (by intro p h; cases p <;> first | rfl | cases h)
  have e : (Block.clear (.j : Stack)).Exec verified kept (j.length+2) :=
    Block.clear_exec _ rfl rfl (by intro p h; cases p <;> first | rfl | exact (h rfl).elim)
  have g : (Block.clear (.f : Stack)).Exec kept (output N d) (f.length+2) :=
    Block.clear_exec _ rfl rfl (by intro p h; cases p <;> first | rfl | exact (h rfl).elim)
  exact ((a.seq b).seq c).seq (e.seq g)

def first (fallback : Draw.Block Stack) : Draw.Block Stack :=
  Draw.Block.choose lowEven validator.draw fallback

theorem even_run (fallback : Draw.Block Stack) (N : ℕ) (j f : List Cell)
    (large : 4≤N) (even : 2∣N) :
    (first fallback).Exec (setup (bin N) j f [] [] [])
      (output N (some 2)) [] (price N j f+2) ∧ Safe N 2 := by
  have guard := lowEven_eq N (by omega) j f
  rw [decide_eq_true even] at guard
  have ran := validated N j f
  rw [checked_even N large even] at ran
  exact ⟨Draw.Block.choose_yes (cond:=lowEven) (D:=fallback) guard ran.draw,⟨by decide,by omega,even⟩⟩

theorem odd_run (fallback : Draw.Block Stack) {N : ℕ} (positive : 0<N) (odd : ¬2∣N)
    (j f : List Cell) {out : Store Stack Cell} {coins : List Bool} {work : ℕ}
    (run : fallback.Exec (setup (bin N) j f [] [] []) out coins work) :
    (first fallback).Exec (setup (bin N) j f [] [] []) out coins (work+2) := by
  have guard := lowEven_eq N positive j f
  rw [decide_eq_false odd] at guard
  exact Draw.Block.choose_no (cond:=lowEven) (P:=validator.draw) guard run

end CompactEvenFactorCm

#print axioms CompactEvenFactorCm.even_run
#print axioms CompactEvenFactorCm.odd_run
