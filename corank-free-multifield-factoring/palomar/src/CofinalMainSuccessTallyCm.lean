/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWinningDriverCm
public import BitTapeExpand
import all BitTapeExpand

public section

/-! Double the actual 32-fold minimum to build the 64-fold success cap. -/
noncomputable section
namespace CofinalMainSuccessTallyCm

open BitTape
open ExpandedRadixRecoveryCm (injection)
open BitXHeap (encode)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 6600000

abbrev Tape := CofinalWinningDriverCm.Tape
abbrev TapeWithTally := Tape ⊕ Bool

@[expose] def minimumAt : Tape := .inr (.inl (CofinalMainSignedSchedulerCm.preludePort
  (CofinalMainSignedMountCm.capPort (.inr .minimum))))

private def slot (i : Bool) : TapeWithTally := .inr i
private def writer := injection slot (fun _ _ h=>Sum.inr.inj h)
private def copy := Block.copy (.inl minimumAt : TapeWithTally) (slot false) Sum.inl_ne_inr
private def double := Order.Control.one (fun (_ : View TapeWithTally Cell) i=>
  if i=slot false then .push (.bit false) else .stay)

@[expose] def bank (s : Store Tape Cell) (binary unary : List Cell) : Store TapeWithTally Cell :=
  Sum.elim s (Expand.setup binary unary)

def block := (copy.seq double).seq (writer.subcall Expand.block)

@[expose] def fee (n : ℕ) := (3*(Compact.bin n).length+4)+1+1+1+Expand.price (n.size+1) (2*n)

theorem reached (s : Store Tape Cell) (n : ℕ) (minimum : s minimumAt=Compact.bin n) :
    block.Exec (Block.fill Bool s) (bank s (.bit false::Compact.bin n) (Arena.tally (2*n))) (fee n) := by
  let cloned := bank s (Compact.bin n) []
  let doubled := bank s (.bit false::Compact.bin n) []
  let output := bank s (.bit false::Compact.bin n) (Arena.tally (2*n))
  have copied : copy.Exec (Block.fill Bool s) cloned (3*(Compact.bin n).length+4) :=
    Block.copy_exec _ _ _ minimum rfl rfl (by
      rintro (p|p) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim)
  have twice : double.Exec cloned doubled 1 := by
    apply Order.Control.exec
    rintro (i|i)
    · simp [slot,Cmd.act]; rfl
    · cases i <;> first | rfl | (simp [slot,Cmd.act]; rfl)
  have bitsEq : bits (encode (n.size+1) (2*n))=.bit false::Compact.bin n := by
    have d : 2*n/2=n := by omega
    have m : 2*n%2≠1 := by omega
    simp only [encode,d,m,decide_false,bits,List.map_cons,Compact.bin]
  have fit : 2*n<2^(n.size+1) := by
    rw [pow_succ]
    have source := Nat.lt_size_self n
    omega
  have expanded := Expand.exec fit
  rw [bitsEq] at expanded
  have ran := writer.subrun expanded (m:=doubled) (s:=output) (fun _=>rfl) (fun _=>rfl) (by
    rintro (_|i) off
    · rfl
    · cases (off.symm.trans (writer.forward i (.inr i) rfl)))
  exact (copied.seq twice).seq ran

end CofinalMainSuccessTallyCm

#print axioms CofinalMainSuccessTallyCm.reached
