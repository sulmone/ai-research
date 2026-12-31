/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedCRTProductCloseCm
public import ReachedRationalPortCm
public import Batteries.Tactic.OpenPrivate
public import CompactFactorReturnCm
import all CompactFactorReturnCm

public section

/-! Dispatch the actual rational outcome before the CRT product.
Early divisors and exhausted rational folds return through Compact. -/
noncomputable section
namespace ReachedCRTOutcomeCloseCm

open BitTape
open BitTape.Pick.Scalar (num)
open MainInternalChildLoop (Outcome)
open ExpandedRadixRecoveryCm (injection)
open private cleanup_exec from CompactFactorReturnCm
open scoped Classical

set_option maxRecDepth 33000
set_option maxHeartbeats 5800000

abbrev Product := ReachedCRTProductCloseCm.Tape
abbrev Tape := Product ⊕ Unit

local instance : DecidableEq Tape := Classical.decEq _

def bank (product : Store Product Cell) (tag : List Cell) : Store Tape Cell :=
  Sum.elim product (fun _=>tag)

@[expose] def publicPort (p : Compact.Stack) : Tape := .inl (.inl (.inl p))
@[expose] def rationalPort : Tape := .inl ReachedCRTProductCloseCm.publicAt
@[expose] def tagAt : Tape := .inr ()

private def product := injection (J:=Tape) Sum.inl (fun _ _ h => Sum.inl.inj h)
private def publicLink := injection publicPort (fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))
private def flagRule (b : Bool) (_ : View Tape Cell) : Tape → Cmd Cell
  | .inl (.inl (.inl .flag)) => .push (.bit b)
  | _ => .stay
private def addFlag (b : Bool) := Order.Control.one (flagRule b)
private def copy := Block.copy rationalPort (publicPort .d) (by nofun)
private def clear := publicLink.subcall CompactFactorReturnCm.cleanup

private def root (v : View Tape Cell) := v tagAt == some (.bit true)
private def divisor (v : View Tape Cell) := v tagAt == some (.bit false)

private def early := (copy.seq (addFlag true)).seq clear
private def failed := (addFlag false).seq clear

def block := Rational.Branch.choose root (product.subcall ReachedCRTProductCloseCm.block)
  (Rational.Branch.choose divisor early failed)

private def publicBank {N : ℕ} (c : ReachedRecoverStageCm.Scratch) (bits flag : List Cell) :=
  Compact.setup (Compact.bin N) c.index c.limit c.clock bits flag

def start {N : ℕ} (c : ReachedRecoverStageCm.Scratch)
    (src : Store (Fin 3) Cell) (y : Outcome N (ZMod N)) : Store Tape Cell :=
  bank (ReachedCRTProductCloseCm.start N c src) (Compact.bin (ReachedRationalPortCm.tagNumber y))

theorem early_exec {N d : ℕ} (safe : BitXHeap.Safe N d) (c : ReachedRecoverStageCm.Scratch)
    (src : Store (Fin 3) Cell) (value : src 1 = num N.size d) :
    ∃ out spent, block.Exec (start c src (.factor d safe)) out spent ∧
      (∀ i, out (publicPort i) = Compact.output N (some d) i) := by
  let tag := Compact.bin (ReachedRationalPortCm.tagNumber (.factor d safe : Outcome N (ZMod N)))
  let field := ReachedCRTProductCloseCm.field N [] [] []
  let place (p : Store Compact.Stack Cell) := bank (ReachedCRTProductCloseCm.bank p field src) tag
  let a := place (publicBank (N:=N) c (num N.size d) [])
  let b := place (publicBank (N:=N) c (num N.size d) [.bit true])
  let result := place (Compact.output N (some d))
  have copied := Block.copy_exec rationalPort (publicPort .d) (by nofun)
    (m:=start c src (.factor d safe)) (s:=a) value rfl rfl (by
      rintro (((p|_)|_)|_) h
      · cases p <;> first | rfl | exact (h rfl).elim
      · rfl
      · rfl
      · rfl)
  have marked : (addFlag true).Exec a b 1 := by
    apply Order.Control.exec
    rintro (((p|_)|_)|_)
    · cases p <;> rfl
    · rfl
    · rfl
    · rfl
  have cleared : clear.Exec b result (c.index.length+c.limit.length+c.clock.length+8) := by
    have canonical := cleanup_exec N c.index c.limit c.clock (some d)
    rw [← CompactFactorReturnCm.payload_eq] at canonical
    exact publicLink.subrun canonical (m:=b) (s:=result) (fun _=>rfl) (fun _=>rfl) (by
      rintro (((p|_)|_)|_) h
      · change publicLink.fromSlot (publicPort p) = none at h
        have on := publicLink.forward p (publicPort p) rfl
        rw [on] at h
        cases h
      · rfl
      · rfl
      · rfl)
  have factorTag : divisor (peek (start c src (.factor d safe))) = true := by
    simp only [divisor,peek,start,bank,tagAt,Sum.elim_inr,ReachedRationalPortCm.tagNumber]
    decide
  have nonRow : root (peek (start c src (.factor d safe))) = false := by
    simp only [root,peek,start,bank,tagAt,Sum.elim_inr,ReachedRationalPortCm.tagNumber]
    decide
  have branch := Rational.Branch.choose_yes (D:=failed) (cond:=divisor) factorTag ((copied.seq marked).seq cleared)
  exact ⟨result,_,Rational.Branch.choose_no (cond:=root) nonRow branch,fun _=>rfl⟩


theorem failed_exec (N : ℕ) (c : ReachedRecoverStageCm.Scratch) (src : Store (Fin 3) Cell) :
    ∃ out spent, block.Exec (start c src (.failed : Outcome N (ZMod N))) out spent ∧
      (∀ i, out (publicPort i) = Compact.output N none i) := by
  let field := ReachedCRTProductCloseCm.field N [] [] []
  let place (p : Store Compact.Stack Cell) := bank (ReachedCRTProductCloseCm.bank p field src) (Compact.bin 0)
  let marked := place (publicBank (N:=N) c [] [.bit false])
  let out := place (Compact.output N none)
  have stamped : (addFlag false).Exec (start c src (.failed : Outcome N (ZMod N))) marked 1 := by
    apply Order.Control.exec
    rintro (((p|_)|_)|_)
    · cases p <;> rfl
    · rfl
    · rfl
    · rfl
  have cleaned := publicLink.subrun (cleanup_exec N c.index c.limit c.clock none) (m:=marked) (s:=out)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (((p|_)|_)|_) h
      · change publicLink.fromSlot (publicPort p) = none at h
        rw [publicLink.forward p (publicPort p) rfl] at h
        cases h
      · rfl
      · rfl
      · rfl)
  have noFactor : divisor (peek (start c src (.failed : Outcome N (ZMod N)))) = false := by
    simp only [divisor,peek,start,bank,tagAt,Sum.elim_inr,ReachedRationalPortCm.tagNumber]
    decide
  have nonRow : root (peek (start c src (.failed : Outcome N (ZMod N)))) = false := by
    simp only [root,peek,start,bank,tagAt,Sum.elim_inr,ReachedRationalPortCm.tagNumber]
    decide
  exact ⟨out,_,Rational.Branch.choose_no (cond:=root) nonRow
    (Rational.Branch.choose_no (cond:=divisor) noFactor (stamped.seq cleaned)),fun _=>rfl⟩

theorem row_exec {N : ℕ} [NeZero N] (A : ℕ) (ps : List (MultiFieldFoldCm.Packet N))
    (privateRoot publicRoot : ZMod N) (big : 1<N) (c : ReachedRecoverStageCm.Scratch)
    (src : Store (Fin 3) Cell) (packets : src 0 = MultiFieldFoldCm.stream ps)
    (rationalTape : src 1 = num N.size publicRoot.val) (privateTape : src 2 = num N.size privateRoot.val) :
    let y := MultiFieldFoldCm.outcome A ps publicRoot
    let answer := MultiFieldFactorCm.result A privateRoot y
    ∃ out spent, block.Exec (start c src (.row publicRoot)) out spent ∧
      (∀ i, out (publicPort i) = Compact.output N answer i) ∧
      ∀ d, answer = some d → BitXHeap.Safe N d := by
  intro y answer
  obtain ⟨folded,work,ran,ports,safe⟩ :=
    ReachedCRTProductCloseCm.reached A ps privateRoot publicRoot big c src packets rationalTape privateTape
  let out := bank folded (Compact.bin 1)
  have used := product.subrun ran (m:=start c src (.row publicRoot)) (s:=out) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|_) h
    · have on := product.forward i (.inl i) rfl
      rw [on] at h
      cases h
    · rfl)
  have entered : root (peek (start c src (.row publicRoot))) = true := by
    simp only [root,peek,start,bank,tagAt,Sum.elim_inr,ReachedRationalPortCm.tagNumber]
    decide
  exact ⟨out,_,Rational.Branch.choose_yes (cond:=root) entered used,ports,safe⟩

end ReachedCRTOutcomeCloseCm

#print axioms ReachedCRTOutcomeCloseCm.early_exec

#print axioms ReachedCRTOutcomeCloseCm.failed_exec
#print axioms ReachedCRTOutcomeCloseCm.row_exec
