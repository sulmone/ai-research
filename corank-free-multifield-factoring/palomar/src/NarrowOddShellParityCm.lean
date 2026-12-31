/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandArchiveIdealParityCm
public import MainWordIdealParity
public import BitYSparsePacked
import all MainWordIdealParity
import all BitYSparsePacked

@[expose] public section

/-! Cancel every excess algebraic slope by attaching exactly one
ordinary bulk report at each odd source shell label. The parity test
uses the combined exponent of all report entries for that prime. -/
noncomputable section
namespace NarrowOddShellParityCm

open Finset
open BandArchiveRationalParityCm (Archive)
open BandArchiveIdealParityCm (factors)
open MainInternalRequestLoop (Atom)
open MainInternalRecognizedSearch (ledgerExponent)
open MainWordIdealParity (atom)
open FifthSourceIncidence (pointSlope)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 35500
set_option maxHeartbeats 7700000

def odd (lower : ℕ) (src : Archive) : Finset ℕ :=
  (src.algebraic.factors.map Prod.fst).toFinset.filter
    (fun p=>lower<p ∧ (ledgerExponent p src.algebraic.factors:ZMod 2)=1)

private theorem exponent_zero (p : ℕ) (fs : SmallPart.Factors)
    (missing : ∀ e∈fs,e.1≠p) : ledgerExponent p fs=0 := by
  unfold ledgerExponent
  have empty : fs.map (fun e=>if e.1=p then e.2 else 0)=fs.map (fun _=>0) :=
    List.map_congr_left (fun e found=>ite_eq_right (missing e found))
  rw [empty]
  simp

theorem mem_iff (src : Archive) (lower p : ℕ) :
    p∈odd lower src ↔ lower<p ∧ (ledgerExponent p src.algebraic.factors:ZMod 2)=1 := by
  constructor
  · exact fun h=>(Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_,h⟩
    apply List.mem_toFinset.mpr
    by_contra missing
    have zero := exponent_zero p src.algebraic.factors (fun e found equal=>missing
      (List.mem_map.mpr ⟨e,found,equal⟩))
    have invalid := h.2
    rw [zero,Nat.cast_zero] at invalid
    exact zero_ne_one invalid

theorem tag_origin {src : Archive} {lower p : ℕ} (used : p∈odd lower src) :
    ∃ exp,(p,exp)∈src.algebraic.factors := by
  obtain ⟨e,found,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp used).1)
  rcases e with ⟨tag, exp⟩
  change tag=p at eq
  subst tag
  exact ⟨exp,found⟩

def restored (a : Archive) : Atom :=
  ⟨a.parent,a.point,a.rational.factors,factors a⟩

structure Attachments (lower : ℕ) (src : Archive) where
  atPrime : (odd lower src)→Archive
  field : ∀ q,(atPrime q).field=src.field
  mark : ∀ q,(atPrime q).bulk=true
  parent : ∀ q,(atPrime q).parent=q.val
  slope : ∀ q,pointSlope q.val (atPrime q).point=pointSlope q.val src.point
  bounded : ∀ q,∀ pe∈(atPrime q).algebraic.factors,pe.1≤lower

theorem source_weight (src : Archive) (mode : src.bulk=false) (p : ℕ) (s : ZMod p) :
    atom (restored src) p s=
      if pointSlope p src.point=s then (ledgerExponent p src.algebraic.factors:ZMod 2) else 0 := by
  simp only [atom,restored,factors,mode,Bool.false_eq_true,ite_false]

theorem marked_weight {lower : ℕ} (src bulk : Archive) (q : ℕ)
    (flag : bulk.bulk=true) (parent : bulk.parent=q)
    (slope : pointSlope q bulk.point=pointSlope q src.point)
    (bounded : ∀ pe∈bulk.algebraic.factors,pe.1≤lower)
    {p : ℕ} (high : lower<p) (s : ZMod p) :
    atom (restored bulk) p s=
      if q=p ∧ pointSlope p src.point=s then 1 else 0 := by
  have zero := exponent_zero p bulk.algebraic.factors
    (fun e found equal=>not_le_of_gt high (equal ▸ bounded e found))
  unfold atom restored factors
  rw [ite_eq_left flag]
  change (if pointSlope p bulk.point=s then
    (ledgerExponent p ((bulk.parent,1)::bulk.algebraic.factors):ZMod 2) else 0)=_
  rw [parent]
  change (if pointSlope p bulk.point=s then
    (((if q=p then 1 else 0)+ledgerExponent p bulk.algebraic.factors:ℕ):ZMod 2)
    else 0)=_
  rw [zero,Nat.add_zero]
  by_cases same : q=p
  · subst p
    rw [slope]
    simp
  · simp [same]

theorem attachment_weight {lower : ℕ} {src : Archive} (bs : Attachments lower src)
    (q : odd lower src) {p : ℕ} (high : lower<p) (s : ZMod p) :
    atom (restored (bs.atPrime q)) p s=
      if q.val=p ∧ pointSlope p src.point=s then 1 else 0 :=
  marked_weight src (bs.atPrime q) q.val (bs.mark q) (bs.parent q) (bs.slope q) (bs.bounded q) high s

/-- All excess primes and all slopes disappear before the ranked
matrix is formed. No estimate of the upper shell's alphabet is used. -/
theorem cancels {lower : ℕ} {src : Archive} (mode : src.bulk=false) (bs : Attachments lower src)
    {p : ℕ} (high : lower<p) (s : ZMod p) :
    atom (restored src) p s + ∑ q : odd lower src,atom (restored (bs.atPrime q)) p s=0 := by
  rw [source_weight src mode]
  simp_rw [attachment_weight bs _ high]
  by_cases slope : pointSlope p src.point=s
  · rw [ite_eq_left slope]
    by_cases live : p∈odd lower src
    · let pivot : odd lower src := ⟨p,live⟩
      have exp := ((mem_iff src lower p).mp live).2
      rw [exp,Finset.sum_eq_single pivot]
      · have on : pivot.val=p ∧ pointSlope p src.point=s := ⟨rfl,slope⟩
        simpa only [ite_eq_left on] using (show (1:ZMod 2)+1=0 by decide)
      · intro q _ apart
        have no : q.val≠p := fun eq=>apart (Subtype.ext eq)
        simp [no]
      · simp
    · have parity : (ledgerExponent p src.algebraic.factors:ZMod 2)=0 := by
        rcases BitYSparseCode.bits_cases (ledgerExponent p src.algebraic.factors:ZMod 2) with zero|one
        · exact zero
        · exact (live ((mem_iff src lower p).mpr ⟨high,one⟩)).elim
      rw [parity,zero_add]
      apply Finset.sum_eq_zero
      intro q _
      have apart : q.val≠p := fun eq=>live (eq ▸ q.property)
      simp [apart]
  · simp [slope]

theorem scaled {lower : ℕ} {src : Archive} (mode : src.bulk=false) (bs : Attachments lower src)
    {p : ℕ} (high : lower<p) (s : ZMod p) (e : ℤ) :
    (e:ZMod 2)*atom (restored src) p s+
      ∑ q : odd lower src,(e:ZMod 2)*atom (restored (bs.atPrime q)) p s=0 := by
  rw [←Finset.mul_sum,←mul_add,cancels mode bs high,mul_zero]

end NarrowOddShellParityCm

#print axioms NarrowOddShellParityCm.mem_iff
#print axioms NarrowOddShellParityCm.cancels
#print axioms NarrowOddShellParityCm.scaled
