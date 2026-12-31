/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideQueueAdminScaleCm

@[expose] public section

/-! Bound the signed formatter charge by the raw tree width and the
measured size of its prime and field tags. -/
noncomputable section
namespace WideSignedFormatterFeeCm

open BitTape BitXCode
open TreeIO (width)
open BitTape.Private
open BitYReconstructEncounter (arith)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem arith_mono {a b : ℕ} (less : a≤b) : arith a≤arith b := by
  unfold arith
  gcongr

def factorRate (W : ℕ) := 2*arith W+85
def atomRate (W : ℕ) := factorRate W+arith W+140

theorem factors (W : ℕ) (hW : 1≤W) (fs : SmallPart.Factors) (bound : width (Log.factorsTree fs)≤W) :
    InitialMainSignedRowCm.primeFee 1 fs≤width (Log.factorsTree fs)*factorRate W := by
  induction fs with
  | nil =>
    change 8≤1*factorRate W
    unfold factorRate
    omega
  | cons e rest ih =>
    change width (.pair (.pair (num e.1) (num e.2)) (Log.factorsTree rest))≤W at bound
    simp only [TreeIO.pair_width] at bound
    have a := Source.num_lower e.1
    have b := Source.num_lower e.2
    have aFee := arith_mono (show e.1.size≤W by omega)
    have bFee := arith_mono (show max (1:ℕ).size e.2.size≤W by
      have h : (1:ℕ).size=1 := rfl
      omega)
    have recur := ih (show width (Log.factorsTree rest)≤W by omega)
    have successor : width (Log.factorsTree rest)+1≤width (Log.factorsTree (e::rest)) := by
      change _ ≤ width (.pair (.pair (num e.1) (num e.2)) (Log.factorsTree rest))
      rw [TreeIO.pair_width]
      omega
    have charge := Nat.mul_le_mul_right (factorRate W) successor
    rw [Nat.add_mul,one_mul] at charge
    rw [InitialMainSignedRowCm.primeFee]
    unfold factorRate at *
    omega

private theorem atomRational (a : MainInternalRequestLoop.Atom) :
    width (Log.factorsTree a.rational)≤width (Log.atomTree a) :=
  (Source.width_left (Log.atomTree a).right.right).trans
    ((Source.width_right (Log.atomTree a).right).trans (Source.width_right (Log.atomTree a)))

theorem words (W field : ℕ) (hW : 1≤W) (tag : field.size≤W) (w : Word)
    (bound : width (Log.wordTree w)≤W) :
    InitialMainSignedRowCm.wordFee field 1 w≤width (Log.wordTree w)*atomRate W := by
  induction w with
  | nil =>
    change 8≤1*atomRate W
    unfold atomRate
    omega
  | cons a w ih =>
    change width (.pair (Log.atomTree a) (Log.wordTree w))≤W at bound
    rw [TreeIO.pair_width] at bound
    have rat := atomRational a
    have hRat := factors W hW a.rational (rat.trans (by omega))
    have localTag := arith_mono tag
    have recur := ih (show width (Log.wordTree w)≤W by omega)
    have core := Nat.mul_le_mul_left (width (Log.factorsTree a.rational))
      (show factorRate W≤atomRate W by unfold atomRate; omega)
    have all := Nat.mul_le_mul_right (atomRate W)
      (show width (Log.wordTree w)+width (Log.factorsTree a.rational)+1≤width (Log.wordTree (a::w)) by
        change _ ≤ width (.pair (Log.atomTree a) (Log.wordTree w))
        rw [TreeIO.pair_width]
        omega)
    rw [Nat.add_mul,Nat.add_mul,one_mul] at all
    rw [InitialMainSignedRowCm.wordFee]
    have single : factorRate W+arith W+140=atomRate W := rfl
    omega

def bound (W : ℕ) := W*atomRate W+2*arith W+350

theorem paid {N : ℕ} (W field p : ℕ) (hW : 1≤W) (fieldFits : field.size≤W) (keyFits : p.size≤W)
    (o : Outcome N Word) (raw : width (Source.outTree o)≤W) :
    WideAuxSignedCm.fee field p o≤bound W := by
  have maxFee := arith_mono fieldFits
  have pFee := arith_mono keyFits
  cases o with
  | failed => unfold bound; simp only [WideAuxSignedCm.fee]; omega
  | factor _ _ => unfold bound; simp only [WideAuxSignedCm.fee]; omega
  | row w =>
    cases w with
    | nil => unfold bound; simp only [WideAuxSignedCm.fee]; omega
    | cons a rest =>
      have w : width (Log.wordTree (a::rest))≤W :=
        (Source.width_right (Source.outTree (.row (a::rest) : Outcome N Word))).trans raw
      change width (.pair (Log.atomTree a) (Log.wordTree rest))≤W at w
      rw [TreeIO.pair_width] at w
      have rat := atomRational a
      have tailRat : width (Log.factorsTree a.rational.tail)≤width (Log.factorsTree a.rational) := by
        cases a.rational with
        | nil => rfl
        | cons e rs => exact Source.width_right (Log.factorsTree (e::rs))
      have ordinary := factors W hW a.rational.tail (tailRat.trans (rat.trans (by omega)))
      have other := words W field hW fieldFits rest (by omega)
      have rateLe : factorRate W≤atomRate W := by unfold atomRate; omega
      have linear := Nat.mul_le_mul_left (width (Log.factorsTree a.rational.tail)) rateLe
      have all := Nat.mul_le_mul_right (atomRate W)
        (show width (Log.wordTree rest)+width (Log.factorsTree a.rational.tail)≤W by omega)
      rw [Nat.add_mul] at all
      rw [WideAuxSignedCm.fee]
      unfold bound
      omega

end WideSignedFormatterFeeCm

#print axioms WideSignedFormatterFeeCm.paid
