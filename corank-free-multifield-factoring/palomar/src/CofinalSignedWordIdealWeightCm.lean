/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideAuxSignedCm
public import OrderedPhysicalPeelCm
public import ReachedNarrowPairRuleFramesCm
public import MainWordIdealParity
import all MainWordIdealParity

@[expose] public section

/-! Add up whole returned words at their actual signed multiplicity.
A rational substitution preserves a terminal ideal weight whenever
its replacement word has zero weight in that column. -/
noncomputable section
namespace CofinalSignedWordIdealWeightCm

open MainInternalRequestLoop (Atom Word)
open PhysicalSignedPeelingCm (StampedAtom Row)
open SignedPeelingSubstitutionCm (Entry scale substitute replace peel)
open InitialMainSignedRowCm (terms words factors)
open FifthSignedSourceWord (RationalKey)
open OrderedPhysicalPeelCm (Rule)
open MainWordIdealParity (atom word)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 34500
set_option maxHeartbeats 6800000

abbrev Entries := List (Entry StampedAtom)

def value (field p : ℕ) (s : ZMod p) : Entry StampedAtom→ZMod 2
  | (.inl _,_)=>0
  | (.inr a,e)=>if a.field=field then (e:ZMod 2)*atom a.atom p s else 0

def weight (field p : ℕ) (s : ZMod p) (es : Entries) : ZMod 2 := (es.map (value field p s)).sum

theorem append (field p : ℕ) (s : ZMod p) (a b : Entries) :
    weight field p s (a++b)=weight field p s a+weight field p s b := by
  simp only [weight,List.map_append,List.sum_append]

theorem factors_zero (field p : ℕ) (s : ZMod p) (e : ℕ) (fs : SmallPart.Factors) :
    weight field p s (factors e fs)=0 := by
  induction fs with
  | nil=>rfl
  | cons z tail ih=>
    change 0+weight field p s (factors e tail)=0
    rw [zero_add,ih]

theorem one (field stamp i e p : ℕ) (s : ZMod p) (a : Atom) :
    weight field p s (terms stamp i e a)=
      if stamp=field then (e:ZMod 2)*atom a p s else 0 := by
  change 0+(0+weight field p s (factors e a.rational++[(.inr ⟨stamp,i,a⟩,(e:ℤ))]))=_
  rw [zero_add,zero_add,append,factors_zero,zero_add]
  simp only [weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,value,Int.cast_natCast]

theorem whole (field stamp i e p : ℕ) (s : ZMod p) (w : Word) :
    weight field p s (words stamp i e w)=if stamp=field then (e:ZMod 2)*word w p s else 0 := by
  induction w with
  | nil=>simp [words,weight,word]
  | cons a rest ih=>
    change weight field p s (terms stamp i e a++words stamp i e rest)=_
    rw [append,one,ih]
    by_cases same : stamp=field
    · simp only [same,ite_true,word,List.map_cons,List.sum_cons,mul_add]
    · simp only [same,ite_false,add_zero]

theorem wide (field stamp i parent p : ℕ) (s : ZMod p) (w : Word) :
    weight field p s (WideAuxSignedCm.rule stamp i parent w).2=if stamp=field then word w p s else 0 := by
  cases w with
  | nil=>simp [WideAuxSignedCm.rule,WideAuxSignedCm.terms,weight,word]
  | cons a rest=>
    change weight field p s (WideAuxSignedCm.headTerms stamp i a a.rational.tail++words stamp i 1 rest)=_
    have head : weight field p s (WideAuxSignedCm.headTerms stamp i a a.rational.tail)=
        if stamp=field then atom a p s else 0 := by
      change 0+(0+weight field p s (factors 1 a.rational.tail++[(.inr ⟨stamp,i,a⟩,1)]))=_
      rw [zero_add,zero_add,append,factors_zero,zero_add]
      simp only [weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,value,Int.cast_one,one_mul]
    rw [append,head,whole]
    by_cases same : stamp=field <;> simp [same,word]

theorem narrow_zero (field i p : ℕ) (s : ZMod p) (pair : ReachedNarrowPairRuleFramesCm.Pair)
    (source : pair.source.field≠field) (bulk : pair.bulk.field≠field) :
    weight field p s (pair.rule i).2=0 := by
  change weight field p s (terms pair.source.field i 1 (Wave3GCRTArchiveCorrection.atom pair.source)++
    terms pair.bulk.field (i+1) 1 (Wave3GCRTArchiveCorrection.atom pair.bulk))=0
  simp only [append,one,source,bulk,ite_false,add_zero]

theorem scaled (field p : ℕ) (s : ZMod p) (e : ℤ) (es : Entries) :
    weight field p s (scale e es)=(e:ZMod 2)*weight field p s es := by
  induction es with
  | nil=>simp [scale,weight]
  | cons x rest ih=>
    rcases x with ⟨key,n⟩
    have head : value field p s (key,n*e)=(e:ZMod 2)*value field p s (key,n) := by
      cases key with
      | inl r=>simp [value]
      | inr a=>
        by_cases h : a.field=field
        · simp only [value,h,ite_true,Int.cast_mul]
          ac_rfl
        · simp [value,h]
    change value field p s (key,n*e)+weight field p s (scale e rest)=
      (e:ZMod 2)*(value field p s (key,n)+weight field p s rest)
    rw [head,ih,mul_add]

theorem substitute_zero (field p : ℕ) (s : ZMod p) (key : RationalKey) (replacement es : Entries)
    (vanishes : weight field p s replacement=0) :
    weight field p s (substitute key replacement es)=weight field p s es := by
  have localWeight (entry : Entry StampedAtom) :
      weight field p s (replace key replacement entry)=value field p s entry := by
    rcases entry with ⟨(tag|a),e⟩
    · by_cases eq : key=tag
      · simp only [replace,ite_eq_left eq,scaled,vanishes,mul_zero,value]
      · simp only [replace,ite_eq_right eq,weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    · change value field p s (.inr a,e)+0=value field p s (.inr a,e)
      exact add_zero _
  induction es with
  | nil=>rfl
  | cons a rest ih=>
    change weight field p s (replace key replacement a++substitute key replacement rest)=
      value field p s a+weight field p s rest
    rw [append,localWeight,ih]

theorem peel_zero (field p : ℕ) (s : ZMod p) (steps : List (Rule StampedAtom)) (es : Entries)
    (vanishes : ∀ r∈steps,weight field p s r.2=0) :
    weight field p s (peel steps es)=weight field p s es := by
  induction steps generalizing es with
  | nil=>rfl
  | cons r rest ih=>
    rcases r with ⟨key,replacement⟩
    rw [peel,ih _ (fun r mem=>vanishes r (List.mem_cons_of_mem _ mem))]
    exact substitute_zero field p s key replacement es (vanishes _ List.mem_cons_self)

theorem records (field stamp i p : ℕ) (s : ZMod p) (data : PrivateWordProduct.Records) :
    weight field p s (InitialMainSignedRowCm.entries stamp i data)=
      if stamp=field then (data.map (fun r=>(r.1.2:ZMod 2)*word r.2 p s)).sum else 0 := by
  induction data with
  | nil=>simp [InitialMainSignedRowCm.entries,weight]
  | cons r rest ih=>
    change weight field p s (words stamp i r.1.2 r.2++InitialMainSignedRowCm.entries stamp i rest)=_
    rw [append,whole,ih]
    by_cases same : stamp=field <;> simp [same]

end CofinalSignedWordIdealWeightCm

#print axioms CofinalSignedWordIdealWeightCm.whole
#print axioms CofinalSignedWordIdealWeightCm.wide
#print axioms CofinalSignedWordIdealWeightCm.peel_zero
#print axioms CofinalSignedWordIdealWeightCm.records
