/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideLiteralFreshSeedCm
public import BitTapeGenusWord
public import BitTapePublicSpan
import all WideLiteralFreshSeedCm
import all BitTapeGenusWord
import all BitTapePublicSpan
import all FreshSeedMountCm

@[expose] public section

/-! Measure the actual captured seed, including its cached binary word
and support and each copy of the original interpreter environment. -/
noncomputable section
namespace WideLiteralFreshSeedWidthCm

open Filter BitTape BitXCode BitYBackend
open TreeIO (width pair_width nil_width frame)
open SparseBitPolynomial (Word)
open BitOrderedBinarySeed (word)
open WideLiteralFreshSeedCm (entryCode binaryCode digitCode wordClosureCode fixCode
  seedEnv image digitEnv digitClosure wordEnv fixClosure built capture actual)
open private body from FreshSeedMountCm

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3900000

private theorem enc_width (xs : Word) : width (BitYBinary.enc xs) ≤ 8*xs.length+1 := by
  induction xs with
  | nil => exact le_rfl
  | cons b xs ih =>
    have atom : width (residue 2 b) ≤ 7 := by
      rcases BitYSparseCode.bits_cases b with rfl|rfl <;> decide
    change width (.pair (residue 2 b) (BitYBinary.enc xs)) ≤ 8*(xs.length+1)+1
    rw [pair_width]
    omega

private theorem support_width (xs : Word) (i B : ℕ) (fits : i+xs.length ≤ B) :
    width (BitXCode.nums (BitYBinaryPoly.nz xs i)) ≤ xs.length*(4*B+2)+1 := by
  induction xs generalizing i with
  | nil => simp [BitYBinaryPoly.nz, BitXCode.nums, TreeIO.nil_width]
  | cons b xs ih =>
    have tailFits : (i+1)+xs.length ≤ B := by
      simp only [List.length_cons] at fits
      omega
    have rest := ih (i+1) tailFits
    have iFit : i.size ≤ B := (BitTape.Public.Field.size_self i).trans (by omega)
    have atom : width (num i) ≤ 4*B+1 := (Genus.width_num i).trans (by omega)
    rw [BitYBinaryPoly.nz,List.length_cons,Nat.add_mul,Nat.one_mul]
    by_cases zero : b=0
    · rw [if_pos zero]
      exact rest.trans (by omega)
    · rw [if_neg zero]
      change width (.pair (num i) (BitXCode.nums (BitYBinaryPoly.nz xs (i+1)))) ≤ _
      rw [pair_width]
      omega

variable {X : ℕ → Type}

private theorem pair {f g : ∀ N,X N → T}
    (a : Rate 0 (fun N x=>width (f N x))) (b : Rate 0 (fun N x=>width (g N x))) :
    Rate 0 (fun N x=>width (.pair (f N x) (g N x))) := by
  simpa only [pair_width] using (a.add b).add (Rate.c 1)

private theorem fixed (t : T) : Rate (X:=X) 0 (fun N _=>width t) := Rate.c (width t)

private theorem numeral {k : Cost X} (a : Rate 0 (fun N x=>(k N x).size)) :
    Rate 0 (fun N x=>width (num (k N x))) :=
  (((Rate.c 4).left a).add (Rate.c 1)).mono (Eventually.of_forall fun N x=>Genus.width_num (k N x))

private theorem frame_rate {f ρ : ∀ N,X N → T} (p : T)
    (value : Rate 0 (fun N x=>width (f N x))) (outer : Rate 0 (fun N x=>width (ρ N x))) :
    Rate 0 (fun N x=>width (frame p (f N x) (ρ N x))) :=
  pair value (pair (fixed p) outer)

private theorem word_rate {n : Cost X} (d : Rate 0 n) :
    Rate 0 (fun N x=>width (BitYBinary.enc (word (n N x+2)))) := by
  apply (((Rate.c 8).left (d.add (Rate.c 3))).add (Rate.c 1)).mono
  exact Eventually.of_forall fun N x=>by
    have a := enc_width (word (n N x+2))
    have b := BitYBinary.bounded (n N x+2)
    omega

private theorem poly_rate {n : Cost X} {ρ : ∀ N,X N → T} (d : Rate 0 n)
    (outer : Rate 0 (fun N x=>width (ρ N x))) : Rate 0 (fun N x=>width (BitYBinaryPoly.image (word (n N x+2)) (ρ N x))) := by
  let span := d.add (Rate.c 3)
  have support : Rate 0 (fun N x=>width (BitXCode.nums (BitYBinaryPoly.nz (word (n N x+2)) 0))) := by
    apply ((span.left (((Rate.c 4).left span).add (Rate.c 2))).add (Rate.c 1)).mono
    exact Eventually.of_forall fun N x=>by
      have le := BitYBinary.bounded (n N x+2)
      have fit : 0+(word (n N x+2)).length ≤ n N x+3 := by omega
      exact (support_width (word (n N x+2)) 0 (n N x+3) fit).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  have frame := frame_rate BitYBinaryPoly.build (word_rate d) outer
  have tail := pair (pair (fixed BitYBinaryPoly.readAt) frame) (fixed .nil)
  exact pair (pair support tail) (fixed .nil)

theorem width_rate {n H : Cost X} {ρ : ∀ N,X N→T}
    (d : Rate 0 n) (height : Rate 0 (fun N x=>(H N x).size))
    (ambient : Rate 0 (fun N x=>width (ρ N x))) :
    Rate 0 (fun N x=>width (built N (n N x) (H N x) (ρ N x))) := by
  have nFrame := frame_rate (.lam (.lam (.lam (.lam entryCode)))) (numeral (Rate.bits (X:=X))) ambient
  have degFrame := frame_rate (.lam (.lam (.lam entryCode))) (numeral d.size) nFrame
  have heightFrame := frame_rate (.lam (.lam entryCode)) (numeral height) degFrame
  have nilFrame := frame_rate (.lam entryCode) (fixed .nil) heightFrame
  have seedFrame : Rate 0 (fun N x=>width (seedEnv N (n N x) (H N x) (ρ N x))) :=
    frame_rate entryCode (fixed .nil) nilFrame
  have polyFrame := frame_rate binaryCode (fixed .nil)
    (frame_rate (.lam binaryCode) (numeral (d.add (Rate.c 2)).size) seedFrame)
  have poly : Rate 0 (fun N x=>width (image (n N x) (seedEnv N (n N x) (H N x) (ρ N x)))) := poly_rate d polyFrame
  have proofTail := pair (fixed (X:=X) .nil) (pair (fixed .nil) (pair (fixed .nil) (fixed .nil)))
  have digitFrame := frame_rate digitCode (pair poly proofTail) seedFrame
  have digit := pair (fixed BitYBaseCalls.c) digitFrame
  have wordFrame := frame_rate wordClosureCode digit digitFrame
  have fixFrame := frame_rate fixCode (word_rate d) wordFrame
  have fix := pair (fixed BitYBaseCalls.e) fixFrame
  have recipes := pair digit (pair fix (pair (fixed .nil) (fixed .nil)))
  exact pair poly (pair (fixed .nil) (pair (fixed .nil) (pair (fixed .nil) (pair recipes (fixed .nil)))))

theorem actual_rate {n H : Cost X} (d : Rate 0 n) (height : Rate 0 (fun N x=>(H N x).size)) :
    Rate 0 (fun N x=>width (actual N (n N x) (H N x))) :=
  width_rate d height (frame_rate body (pair (numeral (Rate.bits (X:=X))) (pair (numeral d.size) (numeral height))) (fixed .nil))

end WideLiteralFreshSeedWidthCm

#print axioms WideLiteralFreshSeedWidthCm.width_rate
#print axioms WideLiteralFreshSeedWidthCm.actual_rate
