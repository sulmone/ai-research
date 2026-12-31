/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueArchiveCm
public import BitArchiveKeys
import all BitArchiveKeys
import all WideAuxSourceCm
import all WideAuxSignedCm

public section

/-! The signed reply, rules and certificate frames are bounded by
actual raw tree width and the binary tag widths. -/
noncomputable section
namespace WideSignedFormatterWidthCm

open BitTape BitXCode BitTape.Private
open TreeIO (width)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open FifthSignedSourceWord (RationalKey)
open PhysicalSignedPeelingCm (atomTree wordTree entryTree label)
open InitialMainSignedRowCm (SignedEntry factors terms words)
open BitTape.Genus (width_num)
open BitTape.Private.Class (width_int)

set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

private theorem append_width (a b : List SignedEntry) :
    width (wordTree atomTree (a++b))+1=width (wordTree atomTree a)+width (wordTree atomTree b) := by
  induction a with
  | nil => simp [wordTree,BitYPrivate.listTree,Nat.add_comm]
  | cons e a ih =>
    change width (.pair (entryTree atomTree e) (wordTree atomTree (a++b)))+1=
      width (.pair (entryTree atomTree e) (wordTree atomTree a))+width (wordTree atomTree b)
    simp only [TreeIO.pair_width]
    omega

private theorem prime_entry (W p m : ℕ) (positive : 1≤W) (hp : p.size≤W) (hm : m.size≤W) :
    width (entryTree atomTree (.inl (.prime p),-(m:ℤ)))≤16*W+30 := by
  have k := BitArchiveKeys.pair_width (show (1:ℕ).size≤W by change 1≤W; exact positive) hp
  have code := width_num (Nat.pair 1 p)
  have prime := width_num p
  have exponent := width_int (-(m:ℤ))
  simp only [Int.natAbs_neg,Int.natAbs_natCast] at exponent
  change width (T.pair (.pair (.bit false) (.pair (num (Nat.pair 1 p)) (.pair (.tag 1) (num p))))
    (integer (-(m:ℤ))))≤16*W+30
  simp only [TreeIO.pair_width,show width (T.bit false)=1 from rfl,show width (T.tag 1)=3 from rfl]
  omega

private theorem factors_width (W : ℕ) (positive : 1≤W) (fs : SmallPart.Factors)
    (fits : width (Log.factorsTree fs)≤W) :
    width (wordTree atomTree (factors 1 fs))≤width (Log.factorsTree fs)*(16*W+31) := by
  induction fs with
  | nil =>
    change 1≤1*(16*W+31)
    omega
  | cons e fs ih =>
    change width (.pair (.pair (num e.1) (num e.2)) (Log.factorsTree fs))≤W at fits
    rw [TreeIO.pair_width,TreeIO.pair_width] at fits
    have hp := Source.num_lower e.1
    have hm := Source.num_lower e.2
    have row := prime_entry W e.1 e.2 positive (by omega) (by omega)
    have tail := ih (show width (Log.factorsTree fs)≤W by omega)
    have widened := Nat.mul_le_mul_right (16*W+31)
      (show width (Log.factorsTree fs)+1≤width (Log.factorsTree (e::fs)) by
        change _ ≤ width (.pair (.pair (num e.1) (num e.2)) (Log.factorsTree fs))
        rw [TreeIO.pair_width]
        omega)
    rw [Nat.add_mul,one_mul] at widened
    change width (.pair (entryTree atomTree (.inl (.prime e.1),(1:ℤ)*(-(e.2:ℤ))))
      (wordTree atomTree (factors 1 fs)))≤_
    simp only [one_mul,TreeIO.pair_width]
    omega

private theorem sign_width : width (entryTree atomTree (.inl .sign,1))≤30 := by decide

private theorem denom_width (W field : ℕ) (h : 2≤W) (fits : field.size≤W) :
    width (entryTree atomTree (.inl (.denominator field),1))≤16*W+30 := by
  have hd := BitArchiveKeys.pair_width (show (2:ℕ).size≤W by change 2≤W; exact h) fits
  have bump := width_num (Nat.pair 2 field)
  have key := width_num field
  change width (T.pair (.pair (.bit false) (.pair (num (Nat.pair 2 field)) (.pair (.tag 2) (num field))))
    (integer 1))≤16*W+30
  simp only [TreeIO.pair_width,show width (T.bit false)=1 from rfl,
    show width (T.tag 2)=5 from rfl,show width (integer 1)=7 from rfl]
  omega

private theorem atom_width (W field i : ℕ) (fits : field.size≤W) (index : i.size≤W) (a : Atom) :
    width (entryTree atomTree (.inr ⟨field,i,a⟩,1))≤width (Log.atomTree a)+8*W+20 := by
  have f := width_num field
  have j := width_num i
  change width (T.pair (.pair (.bit true) (.pair (num field) (.pair (num i) (Log.atomTree a))))
    (integer 1))≤_
  simp only [TreeIO.pair_width,show width (T.bit true)=3 from rfl,show width (integer 1)=7 from rfl]
  omega

@[expose] def rowRate (W : ℕ) := 64*W+240

private theorem head_width (W field i : ℕ) (positive : 2≤W) (f : field.size≤W) (j : i.size≤W)
    (a : Atom) (fs : SmallPart.Factors) (raw : width (Log.atomTree a)≤W)
    (fits : width (Log.factorsTree fs)≤width (Log.atomTree a)) :
    width (wordTree atomTree (WideAuxSignedCm.headTerms field i a fs))≤
      (width (Log.atomTree a)+1)*rowRate W := by
  have left := factors_width W (by omega) fs (fits.trans raw)
  have sign := sign_width
  have denom := denom_width W field positive f
  have atom := atom_width W field i f j a
  have joined := append_width (factors 1 fs) [(Sum.inr ⟨field,i,a⟩,1)]
  change width (wordTree atomTree (factors 1 fs++[(Sum.inr ⟨field,i,a⟩,1)]))+1=
    width (wordTree atomTree (factors 1 fs))+width (.pair (entryTree atomTree (.inr ⟨field,i,a⟩,1)) .nil) at joined
  change width (.pair (entryTree atomTree (.inl .sign,1)) (.pair (entryTree atomTree (.inl (.denominator field),1))
    (wordTree atomTree (factors 1 fs++[(Sum.inr ⟨field,i,a⟩,1)]))))≤_
  simp only [TreeIO.pair_width,TreeIO.nil_width] at joined ⊢
  rw [Nat.add_mul,one_mul]
  have factorCharge := Nat.mul_le_mul_right (16*W+31) fits
  have surplus := Nat.mul_le_mul_left (width (Log.atomTree a)) (show 16*W+32≤rowRate W by unfold rowRate; omega)
  rw [show 16*W+32=(16*W+31)+1 by omega,Nat.mul_add,Nat.mul_one] at surplus
  unfold rowRate at *
  omega

private theorem rational_width (a : Atom) : width (Log.factorsTree a.rational)≤width (Log.atomTree a) :=
  (Source.width_left (Log.atomTree a).right.right).trans
    ((Source.width_right (Log.atomTree a).right).trans (Source.width_right (Log.atomTree a)))

theorem ordinary (W field i : ℕ) (positive : 2≤W) (f : field.size≤W) (j : i.size≤W)
    (w : Word) (raw : width (Log.wordTree w)≤W) :
    width (wordTree atomTree (words field i 1 w))≤width (Log.wordTree w)*rowRate W := by
  induction w with
  | nil =>
    change 1≤1*rowRate W
    unfold rowRate
    omega
  | cons a w ih =>
    change width (.pair (Log.atomTree a) (Log.wordTree w))≤W at raw
    rw [TreeIO.pair_width] at raw
    have head := head_width W field i positive f j a a.rational (by omega) (rational_width a)
    have tail := ih (by omega)
    have together := append_width (terms field i 1 a) (words field i 1 w)
    change width (wordTree atomTree (terms field i 1 a))≤_ at head
    change width (wordTree atomTree (terms field i 1 a++words field i 1 w))≤
      width (.pair (Log.atomTree a) (Log.wordTree w))*rowRate W
    rw [TreeIO.pair_width,show ∀ x y : ℕ,x+y+1=y+(x+1) from fun x y=>by omega,Nat.add_mul]
    omega

theorem signed (W field i : ℕ) (positive : 2≤W) (f : field.size≤W) (j : i.size≤W)
    (w : Word) (raw : width (Log.wordTree w)≤W) :
    width (wordTree atomTree (WideAuxSignedCm.terms field i w))≤width (Log.wordTree w)*rowRate W := by
  cases w with
  | nil =>
    change 1≤1*rowRate W
    unfold rowRate
    omega
  | cons a w =>
    change width (.pair (Log.atomTree a) (Log.wordTree w))≤W at raw
    rw [TreeIO.pair_width] at raw
    have removed : width (Log.factorsTree a.rational.tail)≤width (Log.factorsTree a.rational) := by
      cases a.rational with
      | nil => rfl
      | cons e es => exact Source.width_right (Log.factorsTree (e::es))
    have head := head_width W field i positive f j a a.rational.tail (by omega) (removed.trans (rational_width a))
    have tail := ordinary W field i positive f j w (by omega)
    have together := append_width (WideAuxSignedCm.headTerms field i a a.rational.tail) (words field i 1 w)
    change width (wordTree atomTree (WideAuxSignedCm.headTerms field i a a.rational.tail++words field i 1 w))≤
      width (.pair (Log.atomTree a) (Log.wordTree w))*rowRate W
    rw [TreeIO.pair_width,show ∀ x y : ℕ,x+y+1=y+(x+1) from fun x y=>by omega,Nat.add_mul]
    omega

@[expose] def outputBound (W : ℕ) := W*rowRate W + 40*W + 150

theorem output {N : ℕ} (W field i p : ℕ) (positive : 2≤W)
    (f : field.size≤W) (j : i.size≤W) (hp : p.size≤W) (o : Outcome N Word)
    (raw : width (Source.outTree o)≤W) : width (WideAuxSignedCm.output field i p o)≤outputBound W := by
  have a := width_num field
  have b := width_num i
  have c := width_num p
  cases o with
  | failed =>
    change width (.pair (WideAuxSourceCm.receipt field i p (.failed : Outcome N Word)) .nil)≤_
    simp only [WideAuxSourceCm.receipt,TreeIO.pair_width,TreeIO.nil_width]
    unfold outputBound
    omega
  | factor d proper =>
    change width (.pair (WideAuxSourceCm.receipt field i p (.factor d proper)) .nil)≤_
    simp only [WideAuxSourceCm.receipt,TreeIO.pair_width,TreeIO.nil_width]
    unfold outputBound
    omega
  | row w =>
    have body : width (Log.wordTree w)≤W := (Source.width_right (Source.outTree (.row w : Outcome N Word))).trans raw
    have encode := signed W field i positive f j w body
    have word := Nat.mul_le_mul_right (rowRate W) body
    have target := BitArchiveKeys.pair_width (show (1:ℕ).size≤W by change 1≤W; omega) hp
    have tag := width_num (Nat.pair 1 p)
    change width (.pair (WideAuxSourceCm.receipt field i p (.row w : Outcome N Word))
      (.pair (.pair (num (Nat.pair 1 p)) (wordTree atomTree (WideAuxSignedCm.terms field i w))) .nil))≤_
    simp only [WideAuxSourceCm.receipt,TreeIO.pair_width,TreeIO.nil_width]
    unfold outputBound
    omega

theorem room {N : ℕ} (W : ℕ) (x : WideReachedQueueArchiveCm.Item N)
    (positive : 2≤W) (f : x.occurrence.size≤W) (j : x.ordinal.size≤W) (hp : x.prime.size≤W)
    (raw : width (Source.outTree x.reply)≤W) (kind : WideReachedQueueArchiveCm.Form) :
    x.room kind≤2*outputBound W+4*W+5 := by
  have sized : width x.raw≤outputBound W := output W x.occurrence x.ordinal x.prime positive f j hp x.reply raw
  cases kind with
  | cert =>
    have key := width_num x.prime
    change width x.raw+width (.pair (num x.prime) x.raw)+3≤_
    rw [TreeIO.pair_width]
    omega
  | rule =>
    have kept := (Source.width_left x.raw.right).trans (Source.width_right x.raw)
    change width x.raw+width x.raw.right.left+3≤_
    omega

end WideSignedFormatterWidthCm

#print axioms WideSignedFormatterWidthCm.signed

#print axioms WideSignedFormatterWidthCm.output
#print axioms WideSignedFormatterWidthCm.room
