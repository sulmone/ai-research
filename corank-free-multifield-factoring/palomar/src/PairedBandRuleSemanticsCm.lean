/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedBandSubstitutionCm

@[expose] public section

/-! The ordered frames preserve the CRT relation of the matched pair.
The descending dependency condition is stated on the emitted rules. -/
noncomputable section
namespace PairedBandRuleSemanticsCm

open BitXCode
open FifthSignedSourceWord (RationalKey correction)
open BandArchiveRationalParityCm (Archive)
open SignedPeelingSubstitutionCm (Key Entry value peel)
open PhysicalSignedPeelingCm (StampedAtom)
open PairedBandSubstitutionCm (PairReceipt rule)
open Wave3GCRTArchiveCorrection (atom)
open InitialMainSignedRowCm (terms factors)

set_option maxRecDepth 23000
set_option maxHeartbeats 1800000

theorem reached_match (tag : PairedTargetReceiptCm.Tag) :
    ∃ p : PairReceipt, ∃ shell : BandShellRequestsCm.Request,
      p.tag = tag ∧ shell.archive = p.source ∧ PairedBandShellCm.Match shell p.bulk := by
  obtain ⟨q, w, proof⟩ := tag
  cases proof with
  | hit s w a b unread prime shell same matched actual =>
    exact ⟨⟨a.archive,b.archive,.hit s w a b unread prime shell same matched actual⟩,
      shell, rfl, same, matched⟩

private theorem term_origin {a : Archive} {i p : ℕ} {n : ℤ}
    (hit : (Sum.inl (.prime p), n) ∈ terms a.field i 1 (atom a)) :
    ∃ m, (p,m) ∈ a.rational.factors ∧ n = -(m:ℤ) := by
  simp only [terms, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
  rcases hit with eq|eq|found|eq
  · cases eq
  · cases eq
  · obtain ⟨⟨q,m⟩, present, eq⟩ := List.mem_map.mp found
    have qp : q=p := RationalKey.prime.inj (Sum.inl.inj (congrArg Prod.fst eq))
    subst q
    exact ⟨m, present, by simpa using (congrArg Prod.snd eq).symm⟩
  · cases eq

theorem prime_origin {i p : ℕ} {r : PairReceipt} {n : ℤ}
    (hit : (Sum.inl (.prime p), n) ∈ (rule i r).2) :
    ∃ m, ((p,m) ∈ r.source.rational.factors ∨ (p,m) ∈ r.bulk.rational.factors) ∧ n = -(m:ℤ) := by
  rcases List.mem_append.mp hit with a|b
  · obtain ⟨m, seen, exp⟩ := term_origin a
    exact ⟨m, Or.inl seen, exp⟩
  · obtain ⟨m, seen, exp⟩ := term_origin b
    exact ⟨m, Or.inr seen, exp⟩

theorem strictly_lower {i p : ℕ} {r : PairReceipt} {n : ℤ}
    (source : ∀ pe ∈ r.source.rational.factors, pe.1 < r.source.parent)
    (bulk : ∀ pe ∈ r.bulk.rational.factors, pe.1 < r.source.parent)
    (hit : (Sum.inl (.prime p), n) ∈ (rule i r).2) : p < r.source.parent := by
  obtain ⟨m, h|h, _⟩ := prime_origin hit
  · exact source (p,m) h
  · exact bulk (p,m) h

private theorem term_value {G : Type} [CommGroup G] (raw : Key Archive → G)
    (stamped : Key StampedAtom → G) (i : ℕ) (a : Archive)
    (keys : ∀ k, stamped (.inl k) = raw (.inl k))
    (point : stamped (.inr ⟨a.field, i, atom a⟩) = raw (.inr a)) :
    value stamped (terms a.field i 1 (atom a)) = value raw (PairedPeelingWordCm.word a) := by
  simp [terms, factors, value, PairedPeelingWordCm.word, Wave3GCRTArchiveCorrection.entries,
    correction, List.map_append, List.map_map, Function.comp_def, keys, point]

theorem paid {G : Type} [CommGroup G] (raw : Key Archive → G)
    (stamped : Key StampedAtom → G) (i : ℕ) (p : PairReceipt)
    (keys : ∀ k, stamped (.inl k) = raw (.inl k))
    (source : stamped (.inr ⟨p.source.field,i,atom p.source⟩) = raw (.inr p.source))
    (bulk : stamped (.inr ⟨p.bulk.field,i+1,atom p.bulk⟩) = raw (.inr p.bulk))
    (paired : value raw (PairedPeelingWordCm.pair p.source p.bulk) =
      raw (.inl (.prime p.source.parent))) :
    value stamped (rule i p).2 = stamped (.inl (rule i p).1) := by
  rw [keys]
  change value stamped (rule i p).2 = raw (.inl (.prime p.source.parent))
  rw [← paired]
  simp only [rule, PairedPeelingWordCm.pair, value, List.map_append, List.prod_append]
  exact congrArg₂ (·*·) (term_value raw stamped i p.source keys source)
    (term_value raw stamped (i+1) p.bulk keys bulk)

def Allowed (base : ℕ) : Key StampedAtom → Prop
  | .inl (.prime p) => p ≤ base
  | _ => True

def Covered (base : ℕ) (rules : List (OrderedPhysicalPeelCm.Rule StampedAtom)) (k : Key StampedAtom) : Prop :=
  Allowed base k ∨ ∃ r ∈ rules, k = .inl r.1

def OrderedCoverage (base : ℕ) : List (OrderedPhysicalPeelCm.Rule StampedAtom) → Prop
  | [] => True
  | r::rs => (∀ e ∈ r.2, Covered base rs e.1) ∧ OrderedCoverage base rs

theorem no_remaining_descendants (base : ℕ) (rs : List (OrderedPhysicalPeelCm.Rule StampedAtom))
    (row : List (Entry StampedAtom)) (initial : ∀ e ∈ row, Covered base rs e.1)
    (covered : OrderedCoverage base rs) :
    ∀ e ∈ peel rs row, Allowed base e.1 := by
  induction rs generalizing row with
  | nil => simpa [peel, Covered] using initial
  | cons r rs ih =>
    obtain ⟨dependencies, tail⟩ := covered
    apply ih _ _ tail
    exact SignedPeelingSubstitutionCm.retain r.1 r.2 row dependencies (by
      intro e present ne
      rcases initial e present with good|⟨key, inside, identification⟩
      · exact Or.inl good
      · rcases List.mem_cons.mp inside with rfl|later
        · exact (ne identification).elim
        · exact Or.inr ⟨key,later,identification⟩)

end PairedBandRuleSemanticsCm

#print axioms PairedBandRuleSemanticsCm.paid
#print axioms PairedBandRuleSemanticsCm.no_remaining_descendants
