/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddSignedRuleCm
public import PairedBandRuleSemanticsCm
public import Batteries.Tactic.OpenPrivate
import all PairedBandRuleSemanticsCm

@[expose] public section

/-! The multi-archive rule uses the original source target and assigns
consecutive archive ordinals to the source and its bulk attachments.
Each verified bulk word has neutral scalar value. -/
noncomputable section
namespace NarrowOddRuleWordsCm

open BitTape
open BandArchiveRationalParityCm (Archive)
open PhysicalSignedPeelingCm (StampedAtom)
open InitialMainSignedRowCm (terms factors)
open SignedPeelingSubstitutionCm (Key Entry value)
open OrderedPhysicalPeelCm (Rule)
open ExpandedSignedSplitCm (atomPart SignedAtom)
open Wave3GCRTArchiveCorrection (atom)
open private term_origin from PairedBandRuleSemanticsCm

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 8400000

def atomsAt : ℕ→List Archive→List SignedAtom
  | _,[]=>[]
  | i,a::xs=>(⟨a.field,i,atom a⟩,1)::atomsAt (i+1) xs

def words : ℕ→List Archive→List (Entry StampedAtom)
  | _,[]=>[]
  | i,a::xs=>terms a.field i 1 (atom a)++words (i+1) xs

def rule (i : ℕ) (source : Archive) (bulk : List Archive) : Rule StampedAtom :=
  (.prime source.parent,words i (source::bulk))

private theorem factor_atoms (e : ℕ) (fs : SmallPart.Factors) : atomPart (factors e fs)=[] := by
  induction fs with
  | nil=>rfl
  | cons _ _ ih=>exact ih

private theorem term_atoms (a : Archive) (i : ℕ) :
    atomPart (terms a.field i 1 (atom a))=[(⟨a.field,i,atom a⟩,1)] := by
  change atomPart (factors 1 (atom a).rational++[(.inr ⟨a.field,i,atom a⟩,1)])=_
  change List.filterMap _ (factors 1 (atom a).rational++[(.inr ⟨a.field,i,atom a⟩,1)])=_
  rw [List.filterMap_append]
  change atomPart (factors 1 (atom a).rational)++[(⟨a.field,i,atom a⟩,1)]=_
  rw [factor_atoms,List.nil_append]

theorem reached_atoms (xs : List Archive) (i : ℕ) : atomPart (words i xs)=atomsAt i xs := by
  induction xs generalizing i with
  | nil=>rfl
  | cons a tail ih=>
    change atomPart (terms a.field i 1 (atom a)++words (i+1) tail)=_
    change List.filterMap _ (terms a.field i 1 (atom a)++words (i+1) tail)=_
    rw [List.filterMap_append]
    change atomPart (terms a.field i 1 (atom a))++atomPart (words (i+1) tail)=_
    simp only [term_atoms,ih,atomsAt,List.singleton_append]

private theorem value_append {G : Type} [CommGroup G] (read : Key StampedAtom→G)
    (a b : List (Entry StampedAtom)) : value read (a++b)=value read a*value read b := by
  simp only [value,List.map_append,List.prod_append]

private theorem neutral_words {G : Type} [CommGroup G] (read : Key StampedAtom→G) (xs : List Archive) (i : ℕ)
    (paid : ∀ a∈xs,∀ ordinal,value read (terms a.field ordinal 1 (atom a))=1) :
    value read (words i xs)=1 := by
  induction xs generalizing i with
  | nil=>rfl
  | cons a rest ih=>
    rw [words,value_append,paid a List.mem_cons_self i,ih (i+1)
      (fun h mem=>paid h (List.mem_cons_of_mem _ mem)),mul_one]

theorem paid {G : Type} [CommGroup G] (read : Key StampedAtom→G) (i : ℕ) (src : Archive) (bulk : List Archive)
    (source : value read (terms src.field i 1 (atom src))=read (.inl (.prime src.parent)))
    (neutral : ∀ a∈bulk,∀ ordinal,value read (terms a.field ordinal 1 (atom a))=1) :
    value read (rule i src bulk).2=read (.inl (rule i src bulk).1) := by
  change value read (terms src.field i 1 (atom src)++words (i+1) bulk)=_
  rw [value_append,source,neutral_words read bulk (i+1) neutral,mul_one]
  rfl

theorem rational_origin (xs : List Archive) (i p : ℕ) (n : ℤ)
    (seen : (Sum.inl (.prime p),n)∈words i xs) :
    ∃ a∈xs,∃ exponent,(p,exponent)∈a.rational.factors := by
  induction xs generalizing i with
  | nil=>cases seen
  | cons a tail ih=>
    rw [words] at seen
    rcases List.mem_append.mp seen with near|later
    · obtain ⟨e,inside,_⟩ := term_origin near
      exact ⟨a,List.mem_cons_self,e,inside⟩
    · obtain ⟨a,there,e,inside⟩ := ih (i+1) later
      exact ⟨a,List.mem_cons_of_mem _ there,e,inside⟩

theorem lower (src : Archive) (bulk : List Archive) (i p cutoff : ℕ) (n : ℤ)
    (checked : ∀ a∈src::bulk,∀ pe∈a.rational.factors,pe.1 ≤ cutoff)
    (seen : (Sum.inl (.prime p),n)∈(rule i src bulk).2) : p ≤ cutoff := by
  obtain ⟨a,present,exponent,factor⟩ := rational_origin (src::bulk) i p n seen
  exact checked a present (p,exponent) factor

end NarrowOddRuleWordsCm

#print axioms NarrowOddRuleWordsCm.reached_atoms
#print axioms NarrowOddRuleWordsCm.paid
#print axioms NarrowOddRuleWordsCm.lower
