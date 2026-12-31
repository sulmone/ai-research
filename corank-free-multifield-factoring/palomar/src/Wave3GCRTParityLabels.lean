/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTArchiveCorrection

@[expose] public section

noncomputable section

namespace Wave3GCRTParityLabels

open BandArchiveRationalParityCm FifthSignedSourceWord PrintedPublicMatrixLayout
open SparseParityRuns (Entry)
open scoped Classical

inductive Column where
  | prime (p : ℕ)
  | ideal (field label : ℕ)
  | character (field label : ℕ)
  | sign
  | denominator (field : ℕ)
  deriving DecidableEq

/-- Keep the original public column namespaces and add separate namespaces
for the sign and for denominators indexed by field occurrence. -/
def bareCode : Column → ℕ
  | .prime p => Nat.pair 0 p
  | .ideal j i => Nat.pair 1 (Nat.pair j i)
  | .character j i => Nat.pair 2 (Nat.pair j i)
  | .sign => Nat.pair 3 0
  | .denominator j => Nat.pair 4 j

/-- Solver code zero stays available for the private relation marker. -/
def code (c : Column) : ℕ := bareCode c+1

theorem code_injective : Function.Injective code := by
  intro a b eq
  have same := Nat.add_right_cancel eq
  cases a <;> cases b <;> simp only [bareCode,Nat.pair_eq_pair] at same
  all_goals first | congr 1 <;> first | exact same.2 | exact same.2.1 | exact same.2.2 | omega

theorem code_positive (c : Column) : 0<code c := Nat.succ_pos _

def rational : RationalKey → Column
  | .prime p => .prime p
  | .sign => .sign
  | .denominator j => .denominator j

theorem rational_injective : Function.Injective rational := by
  intro a b h
  cases a <;> cases b <;> simp_all [rational]

def isAlgebraic : Column → Prop
  | .ideal _ _ | .character _ _ => True
  | _ => False

def algebraic (c : MultiFieldAlignmentCm.Column) : Option Column :=
  match c with
  | .ideal j i => some (.ideal j i)
  | .character j i => some (.character j i)
  | .rational _ => none

def liftAlgebraic (es : List (Entry MultiFieldAlignmentCm.Column)) : List (Entry Column) :=
  es.filterMap (fun e=>(algebraic e.1).map (fun c=>(c,e.2)))

theorem liftAlgebraic_only (es : List (Entry MultiFieldAlignmentCm.Column))
    {e : Entry Column} (mem : e∈liftAlgebraic es) : isAlgebraic e.1 := by
  obtain ⟨previous,_,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨old,bit⟩ := previous
  cases old <;> simp [algebraic] at eq
  all_goals rcases eq with ⟨rfl,rfl⟩; trivial

theorem algebraic_code (c : MultiFieldAlignmentCm.Column) (out : Column)
    (hit : algebraic c=some out) : code out=c.code+1 := by
  cases c <;> simp [algebraic] at hit
  all_goals subst out; rfl

/-- Read the retained report directly. Both signs of an integer exponent
have the same bit in the binary matrix. -/
def reportEntries (a : Archive) : List (Entry Column) :=
  (.sign,1)::(.denominator a.field,1)::
    a.rational.factors.map (fun (p,e)=>(.prime p,(e:ZMod 2)))

theorem report_entries_exact (a : Archive) :
    reportEntries a=(Wave3GCRTArchiveCorrection.entries a).map
      (fun (k,e)=>(rational k,(e:ZMod 2))) := by
  simp only [reportEntries,Wave3GCRTArchiveCorrection.entries,correction,
    Wave3GCRTArchiveCorrection.atom,List.map_cons,List.map_map,rational,Int.cast_one]
  congr 2
  apply List.map_congr_left
  rintro ⟨p,e⟩ _
  simp

theorem weight_append (k : Column) (l r : List (Entry Column)) :
    SparseParityRuns.weight code k (l++r)=
      SparseParityRuns.weight code k l+SparseParityRuns.weight code k r := by
  simp only [SparseParityRuns.weight,List.map_append,List.sum_append]

theorem rational_weight (k : RationalKey) (es : List (RationalKey×ℤ)) :
    SparseParityRuns.weight code (rational k)
      (es.map (fun (tag,exponent)=>(rational tag,(exponent:ZMod 2))))=
      (exponentVector es k:ZMod 2) := by
  induction es with
  | nil => simp [SparseParityRuns.weight,exponentVector]
  | cons entry rest ih =>
    obtain ⟨tag,e⟩ := entry
    simp only [List.map_cons,SparseParityRuns.weight,List.sum_cons,exponentVector,
      Finsupp.add_apply,Int.cast_add,Finsupp.single_apply] at ih ⊢
    by_cases same : tag=k
    · subst tag
      simp
      simpa only [List.map_map] using ih
    · have diff : code (rational tag)≠code (rational k) :=
        fun h=>same (rational_injective (code_injective h))
      simp [same,diff]
      simpa only [List.map_map] using ih

theorem other_weight_zero (k : RationalKey) (others : List (Entry Column))
    (only : ∀ e∈others,isAlgebraic e.1) : SparseParityRuns.weight code (rational k) others=0 := by
  change (others.map (fun e=>if code e.1=code (rational k) then e.2 else 0)).sum=0
  have zero (e : Entry Column) (mem : e∈others) :
      (if code e.1=code (rational k) then e.2 else 0)=0 := by
    rw [ite_eq_right]
    intro eq
    have valid := only e mem
    rw [code_injective eq] at valid
    cases k <;> exact valid
  have h := List.map_congr_left zero
  rw [h]
  simp

theorem report_weight (a : Archive) (others : List (Entry Column))
    (only : ∀ e∈others,isAlgebraic e.1) (k : RationalKey) :
    SparseParityRuns.weight code (rational k) (reportEntries a++others)=
      (exponentVector (Wave3GCRTArchiveCorrection.entries a) k:ZMod 2) := by
  rw [weight_append,other_weight_zero k others only,add_zero,report_entries_exact,rational_weight]

end Wave3GCRTParityLabels

#print axioms Wave3GCRTParityLabels.code_injective
#print axioms Wave3GCRTParityLabels.report_entries_exact
#print axioms Wave3GCRTParityLabels.report_weight
