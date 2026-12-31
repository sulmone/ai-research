/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactCandidateGuardCm
public import CompactFinalCheckBillCm
public import BitTapeDrawSweep
public import Batteries.Tactic.OpenPrivate
import all CompactCandidateGuardCm
import all BitTapeDrawSweep

@[expose] public section

/-! Account for the successful candidate path from the original Compact source
through the same modulus save, replay, restore, sanitizer and verifier. -/
noncomputable section
namespace CompactCandidateGuardBillCm

open BitTape
open CompactCandidateGuardCm (bank modulus core restored sanitized)
open private main remember from CompactCandidateGuardCm

set_option maxRecDepth 32000
set_option maxHeartbeats 5900000

local instance : DecidableEq CompactCandidateGuardCm.Tape := Classical.decEq _

/-- Include each sequence transition before entering the checked epilogue. -/
def beforeBill (width x digits work : ℕ) : ℕ :=
  (((3 * width + 4) + 1 + work) + 1 + (x + 2 + 1 + (4 * width + 7)))
    + 1 + (2 * digits + 2)

def bill (N : ℕ) (candidate : Store Compact.Stack Cell) (work : ℕ) : ℕ :=
  beforeBill N.size (candidate .x).length (candidate .d).length work + 1 +
    CompactFinalCheckBillCm.bill N.size (candidate .j).length (candidate .f).length
      (candidate .clock).length (candidate .flag).length (candidate .d).length

theorem bill_unfold (N : ℕ) (candidate : Store Compact.Stack Cell) (work : ℕ) :
    bill N candidate work = work + 7 * N.size + (candidate .x).length +
      2 * (candidate .d).length + 20 +
      CompactFinalCheckBillCm.bill N.size (candidate .j).length (candidate .f).length
        (candidate .clock).length (candidate .flag).length (candidate .d).length := by
  unfold bill beforeBill
  omega

theorem reached {P : Draw.Block Compact.Stack} {initial candidate : Store Compact.Stack Cell}
    {coins : List Bool} {work : ℕ} (N : ℕ)
    (original : initial .x = Compact.bin N) (ran : P.Exec initial candidate coins work) :
    (CompactCandidateGuardCm.block P).Exec initial
      (Compact.output N (CompactFinalCheckCm.answer N ((candidate .d).map CompactCandidateBitsCm.digit)))
      coins (bill N candidate work) := by
  let digits := (candidate .d).map CompactCandidateBitsCm.digit
  let saved := Compact.bin N
  let initialSaved := bank initial saved
  let candidateSaved := bank candidate saved
  let clean := modulus candidate saved
  have a : remember.Exec (bank initial []) initialSaved (3*saved.length+4) :=
    Block.copy_exec (m := bank initial []) (s := initialSaved) (a := saved)
      (.inl .x : CompactCandidateGuardCm.Tape) (.inr ()) (by nofun) original rfl rfl (by
      rintro (_|p) off
      · rfl
      · cases p
        exact (off rfl).elim)
  have b := main.drawRun ran (m:=initialSaved) (s:=candidateSaved) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|_) off
    · cases (off.symm.trans (main.forward i (.inl i) rfl))
    · rfl)
  have wrapped := (a.draw.seq b).seq (restored candidate saved).draw
  have initialBank : bank initial []=Block.fill Unit initial := by
    funext i
    cases i <;> rfl
  have finalBank : bank (modulus candidate saved) []=Block.fill Unit clean := by
    funext i
    cases i <;> rfl
  rw [initialBank,finalBank,List.nil_append,List.append_nil] at wrapped
  have c := BitTape.Private.hide_exec (P:=core P) wrapped
  have sanitize := CompactCandidateBitsCm.reached clean
  have same : CompactCandidateBitsCm.result clean=Compact.setup saved (candidate .j) (candidate .f)
      (candidate .clock) (bits digits) (candidate .flag) := by
    funext i
    cases i <;> rfl
  rw [same] at sanitize
  have validated := CompactFinalCheckBillCm.reached N (candidate .j) (candidate .f)
    (candidate .clock) (candidate .flag) digits
  have cleanLength : (clean .d).length = (candidate .d).length := rfl
  simpa only [CompactCandidateGuardCm.block,sanitized,List.append_nil,bill,beforeBill,saved,Compact.bin_len,
    digits,List.length_map,cleanLength] using (c.seq sanitize.draw).seq validated.draw

private theorem map_digit_bits (digits : List Bool) :
    (bits digits).map CompactCandidateBitsCm.digit = digits := by
  change (digits.map Cell.bit).map CompactCandidateBitsCm.digit = digits
  rw [List.map_map]
  have digit : CompactCandidateBitsCm.digit ∘ Cell.bit = id := by
    funext b
    cases b <;> rfl
  rw [digit,List.map_id]

theorem winner {P : Draw.Block Compact.Stack} {initial candidate : Store Compact.Stack Cell}
    {coins : List Bool} {work N d : ℕ}
    (original : initial .x = Compact.bin N) (ran : P.Exec initial candidate coins work)
    (written : candidate .d = bits (BitXHeap.encode N.size d)) (good : BitXHeap.Safe N d) :
    (CompactCandidateGuardCm.block P).Exec initial (Compact.output N (some d)) coins (bill N candidate work) := by
  have winning : CompactFinalCheckCm.answer N ((candidate .d).map CompactCandidateBitsCm.digit) =
      some d := by
    rw [written,map_digit_bits]
    exact CompactFinalCheckCm.preserves_factor good
  simpa only [winning] using reached N original ran

/-- In each reached candidate run, every public tape grows by at most the
number of steps. The full guard bill therefore grows at most linearly in the
candidate work, with a quadratic term in the original modulus width. -/
theorem source_bound {P : Draw.Block Compact.Stack} {candidate : Store Compact.Stack Cell}
    {coins : List Bool} {work N j f : ℕ} (ran : P.Exec (Compact.source N j f) candidate coins work) :
    bill N candidate work ≤
      13 * work + 12 * (N.size + 1)^2 + 8 * N.size + j.size + f.size + 40 := by
  have x := ran.width .x
  have index := ran.width .j
  have budget := ran.width .f
  have clock := ran.width .clock
  have data := ran.width .d
  have flag := ran.width .flag
  simp only [Compact.source,Compact.setup,Compact.bin_len,List.length_nil,Nat.zero_add]
    at x index budget clock data flag
  have final := CompactFinalCheckBillCm.bill_bound N.size (candidate .j).length (candidate .f).length
    (candidate .clock).length (candidate .flag).length (candidate .d).length
  rw [bill_unfold]
  omega

end CompactCandidateGuardBillCm

#print axioms CompactCandidateGuardBillCm.reached
#print axioms CompactCandidateGuardBillCm.winner
#print axioms CompactCandidateGuardBillCm.source_bound
