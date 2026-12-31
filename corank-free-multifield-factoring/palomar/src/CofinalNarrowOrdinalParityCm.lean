/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNativeCommitOrdinalCm
public import MixedExpandedFlagsCm
public import WideAuxJobInputCm

@[expose] public section

/-! The exact dense certificate order is also the parity archive order.
Pair j uses the two reached archive records at positions 2j and 2j+1. -/
noncomputable section
namespace CofinalNarrowOrdinalParityCm

open BitTape
open BandArchiveRationalParityCm (Archive)
open CorrectedPrivateSurveyCm (Public)
open ExpandedSignedSplitCm (SignedAtom)
open FifthSignedSourceWord (RationalKey)
open NativeMixedLedger (FieldSlot slotID)
open OrderedPhysicalPeelCm (Rule)
open PhysicalSignedPeelingCm (StampedAtom)
open ReachedNarrowPairRuleFramesCm (Pair rules)
open SignedPeelingSubstitutionCm (Entry)
open CofinalNativeCommitOrdinalCm (archives)
open PairedBandOrdinalCm (archiveAt)
open Wave3GCRTArchiveCorrection (atom)

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 7500000

def chosen (p : Pair) (bulk : Bool) : Archive := if bulk then p.bulk else p.source

def stamp (base j : ℕ) (p : Pair) (bulk : Bool) : StampedAtom :=
  ⟨(chosen p bulk).field,base+2*j+bulk.toNat,atom (chosen p bulk)⟩

theorem positions (xs : List Pair) (j : ℕ) (p : Pair) (bulk : Bool) (hit : xs[j]?=some p) :
    (archives xs)[2*j+bulk.toNat]?=some (some (chosen p bulk)) := by
  induction xs generalizing j with
  | nil=>simp at hit
  | cons a rest ih=>
    cases j with
    | zero=>
      have eq : a=p := Option.some.inj hit
      subst a
      cases bulk <;> rfl
    | succ j=>
      have tail := ih j (by simpa using hit)
      change ([some a.source,some a.bulk]++archives rest)[2*(j+1)+bulk.toNat]?=_
      rw [show 2*(j+1)+bulk.toNat=(2*j+bulk.toNat)+2 by omega]
      simpa only [List.cons_append,List.nil_append,List.getElem?_cons_succ] using tail

theorem rule_at (base : ℕ) (xs : List Pair) (j : ℕ) (p : Pair) (hit : xs[j]?=some p) :
    (rules base xs)[j]?=some (p.rule (base+2*j)) := by
  induction xs generalizing j base with
  | nil=>simp at hit
  | cons a rest ih=>
    cases j with
    | zero=>
      have eq : a=p := Option.some.inj hit
      subst a
      simp only [rules,List.getElem?_cons_zero,Nat.mul_zero,Nat.add_zero]
    | succ j=>
      have seen := ih (base+2) j (by simpa using hit)
      change (rules (base+2) rest)[j]?=_
      rw [show base+2*(j+1)=base+2+2*j by omega]
      exact seen

theorem rule_member (base : ℕ) (xs : List Pair) {r : Rule StampedAtom} (hit : r∈rules base xs) :
    ∃ (j : ℕ) (p : Pair), xs[j]? = some p ∧ r = p.rule (base+2*j) := by
  induction xs generalizing base with
  | nil=>cases hit
  | cons a rest ih=>
    change r∈a.rule base::rules (base+2) rest at hit
    rcases List.mem_cons.mp hit with same|later
    · exact ⟨0,a,rfl,by simpa only [Nat.mul_zero,Nat.add_zero] using same⟩
    · obtain ⟨j,p,atIndex,eq⟩ := ih (base+2) later
      refine ⟨j+1,p,?_ ,?_⟩
      · simpa only [List.getElem?_cons_succ] using atIndex
      · rw [show base+2*(j+1)=base+2+2*j by omega]
        exact eq

private theorem terms_atom (field i : ℕ) (a : MainInternalRequestLoop.Atom) (s : StampedAtom) (e : ℤ)
    (mem : (Sum.inr s,e)∈InitialMainSignedRowCm.terms field i 1 a) : s=⟨field,i,a⟩ := by
  rw [InitialMainSignedRowCm.terms] at mem
  rcases List.mem_cons.mp mem with sign|tail
  · cases sign
  · rcases List.mem_cons.mp tail with denominator|rest
    · cases denominator
    · rcases List.mem_append.mp rest with prime|last
      · obtain ⟨f,_,wrong⟩ := List.mem_map.mp prime
        cases wrong
      · have eq := List.mem_singleton.mp last
        exact Sum.inr.inj (congrArg Prod.fst eq)

theorem stamps (base j : ℕ) (p : Pair) (s : StampedAtom) (e : ℤ)
    (mem : (Sum.inr s,e)∈(p.rule (base+2*j)).2) : ∃ bulk,s=stamp base j p bulk := by
  change (Sum.inr s,e)∈InitialMainSignedRowCm.terms p.source.field (base+2*j) 1 (atom p.source)++
      InitialMainSignedRowCm.terms p.bulk.field (base+2*j+1) 1 (atom p.bulk) at mem
  rcases List.mem_append.mp mem with src|dst
  · exact ⟨false,by simpa only [stamp,chosen,Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.add_zero]
      using terms_atom _ _ _ _ _ src⟩
  · exact ⟨true,by simpa only [stamp,chosen,ite_true,Bool.toNat_true] using terms_atom _ _ _ _ _ dst⟩

theorem archive_record (history : List Public) (ps : List Pair)
    (order : history.map archiveAt=archives ps) (j : ℕ) (p : Pair) (bulk : Bool) (hit : ps[j]?=some p) :
    ∃ request limit fit,history[2*j+bulk.toNat]?=some (.archive request limit fit) ∧
      request.archive=chosen p bulk := by
  have seen := positions ps j p bulk hit
  rw [←order,List.getElem?_map] at seen
  obtain ⟨row,matched,image⟩ := Option.map_eq_some_iff.mp seen
  cases row with
  | terminal=>cases image
  | archive request limit fit=>
    exact ⟨request,limit,fit,matched,Option.some.inj image⟩

/-- This is the exact `MixedExpandedFlags` narrow lookup for every atom
introduced by the actual native narrow rule stream. -/
theorem rule_read (c : MixedExpandedFlagsCm.Resident) (ps : List Pair) (N : ℕ)
    (order : c.archive.map archiveAt=archives ps)
    (origin : c.wideBase=WideAuxJobInputCm.origin c.base N) (count : ps.length ≤ N)
    (canonical : ∀ p∈ps, 2 ≤ p.source.field ∧ 2 ≤ p.bulk.field)
    (r : Rule StampedAtom) (routed : r∈rules c.base ps) (s : SignedAtom) (appears : (Sum.inr s.1,s.2)∈r.2) :
    Nonempty (MixedExpandedFlagsCm.Narrow c s) := by
  obtain ⟨j,p,hit,eq⟩ := rule_member c.base ps routed
  rw [eq] at appears
  obtain ⟨bulk,stamped⟩ := stamps c.base j p s.1 s.2 appears
  obtain ⟨req,limit,fit,record,archiveEq⟩ := archive_record c.archive ps order j p bulk hit
  have fits : j < ps.length := (List.getElem?_eq_some_iff.mp hit).1
  have used : p ∈ ps := List.mem_iff_getElem?.mpr ⟨j,hit⟩
  have below : (stamp c.base j p bulk).ordinal < c.wideBase := by
    rw [origin]
    unfold stamp WideAuxJobInputCm.origin
    cases bulk <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have fieldOK : 2 ≤ (chosen p bulk).field := by
    cases bulk
    · exact (canonical p used).1
    · exact (canonical p used).2
  exact ⟨⟨req,limit,fit,2*j+bulk.toNat,
    by rw [stamped]; simp only [stamp,Nat.add_assoc],
    stamped.symm ▸ below,record,
    by rw [stamped,archiveEq] <;> rfl,
    stamped.symm ▸ fieldOK,
    by rw [stamped,archiveEq] <;> rfl⟩⟩

end CofinalNarrowOrdinalParityCm

#print axioms CofinalNarrowOrdinalParityCm.archive_record
#print axioms CofinalNarrowOrdinalParityCm.rule_read
