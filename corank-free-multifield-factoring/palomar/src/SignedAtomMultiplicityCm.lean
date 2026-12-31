/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedFieldProductCm
public import BitYPrePrimitives
import all BitYPrePrimitives

public section

/-! Read the real signed exponent and retain the stamped atom,
its absolute multiplicity, and the denominator flag. -/
noncomputable section
namespace SignedAtomMultiplicityCm

open BitTape BitXCode BitYCost

@[expose] def input (atom : T) (e : ℤ) := T.pair atom (integer e)

@[expose] def output (atom : T) (e : ℤ) := T.pair atom (.pair (num e.natAbs) (.bit (decide (e < 0))))

private def absolute : T :=
  .branch T.arg.snd.fst T.arg.snd.snd (.app succCode T.arg.snd.snd)

private def body : T :=
  .mk (.mk T.arg.fst (.mk absolute T.arg.snd.fst)) (.literal (.bit true))

def program : T := .pair body .nil

@[expose] def visits (e : ℤ) := 15 * e.natAbs.size + 45

theorem counted (atom : T) (e : ℤ) :
    Call program (input atom e) (.pair (output atom e) (.bit true)) (visits e) := by
  apply Call.body
  let env := TreeIO.frame body (input atom e) .nil
  have a : Within .arg env (input atom e) 2 := Within.arg
  cases e with
  | ofNat n =>
    have digit := a.right.right
    have flag := a.right.left
    have magnitude := flag.no (b := .app succCode T.arg.snd.snd) digit
    exact ((a.left.mk (magnitude.mk flag)).mk Within.literal).mono (by unfold visits; omega)
  | negSucc n =>
    have digit := a.right.right
    have flag := a.right.left
    have magnitude := flag.yes (a := T.arg.snd.snd) (BitYPre.succ_apply digit)
    have small : n.size ≤ (n + 1).size := Nat.size_le_size (Nat.le_succ n)
    have bound : 2 + 1 + (2 + 1 + 1 + (2 + 1 + 1 + 15*n.size + 6) + 1 +
        (2 + 1 + 1) + 1) + 1 + 1 + 1 ≤ visits (Int.negSucc n) := by
      change _ ≤ 15 * (n + 1).size + 45
      omega
    have result := ((a.left.mk (magnitude.mk flag)).mk (Within.literal (y := .bit true))).mono bound
    simpa only [output, Int.natAbs_negSucc, Int.negSucc_lt_zero, decide_true,
      body, absolute, env, TreeIO.frame, Nat.succ_eq_add_one] using result

theorem physical (atom : T) (e : ℤ) :
    (TreeIO.body program).Exec (TreeIO.state (input atom e) true) (TreeIO.state (output atom e) true)
      (TreeIO.bill program (input atom e) (output atom e) true (visits e)) :=
  TreeIO.one (counted atom e)

end SignedAtomMultiplicityCm

#print axioms SignedAtomMultiplicityCm.physical
