/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GroupedAuxSetupFromGeometryCm
public import TreeNumericPortCm
public import ResidentTreeProjectionCm
public import BitYPreCutoff
import all BitYPreCutoff

public section

/-! Interpret the exact auxiliary geometry as eight address groups per
input bit, with the scheduled coefficient count reused for each group. -/
noncomputable section
namespace GroupedAuxNumeralsCm

open BitTape BitXCode BitYCost
open SetupFromGeometryCm (packet)
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 29000
set_option maxHeartbeats 4300000

@[expose] def groups (N : ℕ) := 8*N.size

@[expose] def output (N n h size : ℕ) : T := .pair (packet N n h (groups N)) (num size)

private def body : T :=
  let N := T.arg.fst
  let n := T.arg.snd.fst
  let h := T.arg.snd.snd.fst
  let m := T.app (T.app mulCode (.literal (num 8))) (T.app sizeCode N)
  let p := N.mk (n.mk (h.mk m))
  (p.mk T.arg.snd.snd.snd).mk (.literal (.bit true))

def program : T := .pair body .nil
@[expose] def visits (N : ℕ) := 800*(N.size+1)

theorem counted (N n h size : ℕ) :
    Call program (packet N n h size) (.pair (output N n h size) (.bit true)) (visits N) := by
  apply Call.body
  let ρ := TreeIO.frame body (packet N n h size) .nil
  have x : Within .arg ρ (packet N n h size) 2 := Within.arg
  have m := BitYPre.mul_apply (Within.literal (y:=num 8)) (BitYPre.size_apply x.left)
  have width := BitYPre.size_self N.size
  have eight : (8:ℕ).size=4 := by decide
  rw [eight] at m
  exact ((x.left.mk (x.right.left.mk (x.right.right.left.mk m))).mk x.right.right.right |>.mk
    (Within.literal (y:=T.bit true))).mono (by unfold visits; omega)

theorem computed (N n h size : ℕ) :
    (TreeIO.body program).Exec (TreeIO.state (packet N n h size) true)
      (TreeIO.state (output N n h size) true)
      (TreeIO.bill program (packet N n h size) (output N n h size) true (visits N)) :=
  TreeIO.one (counted N n h size)

abbrev Tape := Pair.Port ⊕ Unit

@[expose] def bank (p : Store Pair.Port Cell) (count : List Cell) : Store Tape Cell :=
  Sum.elim p (fun _ => count)

private def reader := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

private def expandPort : Bool → Tape
  | false => .inl .first
  | true => .inr ()

private def expand := injection expandPort (by intro x y h; cases x <;> cases y <;> cases h <;> rfl)

def sizeBlock := (reader.subcall (TreeNumericPortCm.block false)).seq (expand.subcall Expand.block)

@[expose] def sizeStart (n : ℕ) := bank (Pair.setup (TreeIO.tape (num n)) [] [] []) []
@[expose] def sizeDone (n : ℕ) := bank (Pair.setup (TreeIO.tape (num n)) [] (Compact.bin n) []) (Arena.tally n)

theorem tally (n : ℕ) :
    ∃ work, sizeBlock.Exec (sizeStart n) (sizeDone n) work := by
  let mid := bank (Pair.setup (TreeIO.tape (num n)) [] (Compact.bin n) []) []
  have read := reader.subrun (TreeNumericPortCm.exec false (num n) n rfl)
    (m:=sizeStart n) (s:=mid) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · have impossible := h.symm.trans (reader.forward i (.inl i) rfl)
        cases impossible
      · rfl)
  have count := expand.subrun (Expand.exec (Nat.lt_size_self n)) (m:=mid) (s:=sizeDone n)
    (by intro b; cases b <;> rfl) (by intro b; cases b <;> rfl) (by
      rintro (_|i) h
      · rfl
      · cases i
        have impossible := h.symm.trans (expand.forward true (.inr ()) rfl)
        cases impossible)
  exact ⟨_,read.seq count⟩

end GroupedAuxNumeralsCm

#print axioms GroupedAuxNumeralsCm.computed
#print axioms GroupedAuxNumeralsCm.tally
