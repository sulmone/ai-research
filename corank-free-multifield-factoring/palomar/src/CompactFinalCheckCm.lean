/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapeVerifyFinish
public import CompactFactorReturnCm
public import ExpandedRadixRecoveryCm
public import BitTapeModMount
public import Batteries.Tactic.OpenPrivate
import all BitTapeVerifyFinish
import all CompactFactorReturnCm
import all BitTapeModMount

public section

/-! Check the actual final candidate against the preserved input modulus. -/
noncomputable section
namespace CompactFinalCheckCm

open BitTape
open BitXHeap (encode value)
open ExpandedRadixRecoveryCm (injection)
open private cleanup_exec from CompactFactorReturnCm

set_option maxRecDepth 28000
set_option maxHeartbeats 4000000

abbrev Tape := Compact.Stack ⊕ Unit
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (tapes : Store Compact.Stack Cell) (raw : List Cell) : Store Tape Cell := Sum.elim tapes (fun _=>raw)

private def checkPort : Verify.Finish.Port → Tape
  | .x=>.inl .x
  | .raw=>.inr ()
  | .d=>.inl .d
  | .status=>.inl .flag

private def verifier := injection checkPort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)
private def base := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def pull := Block.move (.inl .d : Tape) (.inr ()) (by nofun)
private def flag := Block.clear (.inl .flag : Tape)

def inside := (((pull.seq flag).seq (verifier.subcall Verify.Finish.block)).seq
  (base.subcall CompactFactorReturnCm.cleanup))
def block := BitTape.Mod.Mount.hide inside

@[expose] def answer (N : ℕ) (digits : List Bool) := Verify.finishValue (encode N.size N) digits

theorem safe (N : ℕ) (digits : List Bool) {d : ℕ} (read : answer N digits=some d) : BitXHeap.Safe N d := by
  let x := encode N.size N
  let p := Verify.padded x.length digits
  change Verify.finishValue x digits=some d at read
  rw [Verify.finish_eq] at read
  by_cases size : digits.length≤x.length
  · rw [ite_eq_left size] at read
    by_cases hit : BitXHeap.verify x p=true
    · change (if BitXHeap.verify x p then some (value p) else none)=some d at read
      rw [ite_eq_left hit] at read
      have verified := (BitXHeap.verify_iff x p (Verify.padded_length _ _).symm).mp hit
      have modulus : value x=N := BitXHeap.value_encode (Nat.lt_size_self N)
      rw [modulus] at verified
      exact Option.some.inj read ▸ verified
    · change (if BitXHeap.verify x p then some (value p) else none)=some d at read
      rw [ite_eq_right hit] at read
      cases read
  · rw [ite_eq_right size] at read
    cases read

theorem preserves_factor {N d : ℕ} (good : BitXHeap.Safe N d) :
    answer N (encode N.size d)=some d := by
  let x := encode N.size N
  let digits := encode N.size d
  have lengths : x.length=digits.length := by simp [x,digits,BitXHeap.encode_length]
  have padded : Verify.padded x.length digits=digits := by
    rw [lengths]
    simp [Verify.padded]
  have modulus : value x=N := BitXHeap.value_encode (Nat.lt_size_self N)
  have candidate : value digits=d := BitXHeap.value_encode (good.2.1.trans (Nat.lt_size_self N))
  have ok : BitXHeap.verify x digits=true := by
    rw [BitXHeap.verify_iff x digits lengths,modulus,candidate]
    exact good
  change Verify.finishValue x digits=some d
  rw [Verify.finish_eq,ite_eq_left lengths.ge,padded,ite_eq_left ok,candidate]

theorem reached (N : ℕ) (j f clock stamp : List Cell) (digits : List Bool) :
    ∃ cost, block.Exec (Compact.setup (Compact.bin N) j f clock (bits digits) stamp)
      (Compact.output N (answer N digits)) cost := by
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
  exact ⟨_,BitTape.Mod.Mount.hide_exec (P:=inside) total⟩

end CompactFinalCheckCm

#print axioms CompactFinalCheckCm.safe
#print axioms CompactFinalCheckCm.preserves_factor
#print axioms CompactFinalCheckCm.reached
