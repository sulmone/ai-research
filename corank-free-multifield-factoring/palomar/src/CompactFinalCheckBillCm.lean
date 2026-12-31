/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactFinalCheckCm
public import Batteries.Tactic.OpenPrivate
import all CompactFinalCheckCm
import all CompactFactorReturnCm

@[expose] public section

/-! Bill the final canonical Compact check on its actual input tapes. -/
noncomputable section
namespace CompactFinalCheckBillCm

open BitTape
open BitXHeap (encode)
open CompactFinalCheckCm (answer bank block inside)
open private base pull flag verifier from CompactFinalCheckCm
open private cleanup_exec from CompactFactorReturnCm

set_option maxRecDepth 28000
set_option maxHeartbeats 4000000

local instance : DecidableEq CompactFinalCheckCm.Tape := Classical.decEq _

/-- Move the candidate, erase the old flag, verify, and clear the work tapes.
Each of the three sequence transitions costs one step. -/
def bill (width j f clock stamp digits : ℕ) : ℕ :=
  (((4 * digits + 7) + 1 + (stamp + 2)) + 1 + Verify.Finish.price width digits)
    + 1 + (j + f + clock + 8)

theorem bill_unfold (width j f clock stamp digits : ℕ) :
    bill width j f clock stamp digits =
      Verify.price width + 3 * width + 5 * digits + j + f + clock + stamp + 27 := by
  unfold bill Verify.Finish.price
  omega

theorem bill_bound (width j f clock stamp digits : ℕ) :
    bill width j f clock stamp digits ≤
      12 * (width + 1)^2 + 5 * digits + j + f + clock + stamp + 20 := by
  have verified := Verify.Finish.price_le width digits
  unfold bill
  omega

theorem reached (N : ℕ) (j f clock stamp : List Cell) (digits : List Bool) :
    block.Exec (Compact.setup (Compact.bin N) j f clock (bits digits) stamp)
      (Compact.output N (answer N digits))
      (bill N.size j.length f.length clock.length stamp.length digits.length) := by
  let modulus := Compact.bin N
  let result := answer N digits
  let raw := bits digits
  let payload := Arena.payload N.size result
  let finish := [Cell.bit result.isSome]
  let started := bank (Compact.setup modulus j f clock raw stamp) []
  let moved := bank (Compact.setup modulus j f clock [] stamp) raw
  let cleared := bank (Compact.setup modulus j f clock [] []) raw
  let verified := bank (Compact.setup modulus j f clock payload finish) []
  let closed := bank (Compact.output N result) []
  have a : pull.Exec started moved (4*raw.length+7) :=
    Block.move_exec (m:=started) (s:=moved) (a:=raw) _ _ _ rfl rfl rfl rfl (by
      rintro (p|u) off dst
      · cases p <;> first | rfl | exact (off rfl).elim
      · cases u
        exact (dst rfl).elim)
  have b : flag.Exec moved cleared (stamp.length+2) :=
    Block.clear_exec (m:=moved) (s:=cleared) (a:=stamp) _ rfl rfl (by
      rintro (p|_) off
      · cases p <;> first | rfl | exact (off rfl).elim
      · rfl)
  have normal : Verify.Finish.candidate (encode N.size N) digits=payload := by
    unfold Verify.Finish.candidate payload Arena.payload result answer
    rw [BitXHeap.encode_length]
    cases Verify.finishValue (encode N.size N) digits <;> rfl
  have validated := Verify.Finish.exec (encode N.size N) digits
  rw [normal] at validated
  have c := verifier.subrun validated (m:=cleared) (s:=verified)
    (by intro p;cases p <;> rfl) (by intro p;cases p <;> rfl) (by
      rintro (p|u) off
      · cases p with
        | x => rfl
        | j => rfl
        | f => rfl
        | clock => rfl
        | d => cases (off.symm.trans (verifier.forward .d (.inl .d) rfl))
        | flag => cases (off.symm.trans (verifier.forward .status (.inl .flag) rfl))
      · cases u
        cases (off.symm.trans (verifier.forward .raw (.inr ()) rfl)))
  have d := base.subrun (cleanup_exec N j f clock result) (m:=verified) (s:=closed)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (p|_) off
      · cases (off.symm.trans (base.forward p (.inl p) rfl))
      · rfl)
  have starting : started = Block.fill Unit (Compact.setup (Compact.bin N) j f clock (bits digits) stamp) := by
    funext i
    rcases i with _|⟨⟩ <;> rfl
  have ending : closed = Block.fill Unit (Compact.output N (answer N digits)) := by
    funext i
    rcases i with _|⟨⟩ <;> rfl
  have total := ((a.seq b).seq c).seq d
  rw [starting,ending] at total
  simpa only [CompactFinalCheckCm.block, bill, raw, Verify.bits_length, BitXHeap.encode_length] using
    (BitTape.Mod.Mount.hide_exec (P := inside) total)

theorem winner {N d : ℕ} (good : BitXHeap.Safe N d) (j f clock stamp : List Cell) :
    block.Exec (Compact.setup (Compact.bin N) j f clock (bits (encode N.size d)) stamp)
      (Compact.output N (some d)) (bill N.size j.length f.length clock.length stamp.length N.size) := by
  simpa only [CompactFinalCheckCm.preserves_factor good, BitXHeap.encode_length] using
    (reached N j f clock stamp (encode N.size d))

end CompactFinalCheckBillCm

#print axioms CompactFinalCheckBillCm.reached
#print axioms CompactFinalCheckBillCm.bill_bound
#print axioms CompactFinalCheckBillCm.winner
