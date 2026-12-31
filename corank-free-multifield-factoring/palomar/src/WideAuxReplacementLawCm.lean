module

public import WideAuxSignedCm
public import MainSettledProbeCountCm

@[expose] public section

/-! The wide source carries one restored high rational key. Removing
that tag from its correction produces a signed replacement for the
requested prime and leaves every other rational factor below the base. -/
noncomputable section
namespace WideAuxReplacementLawCm

open BitTape.Public (Field)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open InitialMainSignedRowCm (words)
open InitialMainSignedValueCm (WordRead word_value)
open WideAuxSignedCm (terms rule headTerms)
open SignedPeelingSubstitutionCm (Key value)
open PhysicalSignedPeelingCm (StampedAtom)
open FifthRationalLedger (rationalValue fieldValue)
open FifthSignedSourceWord (RationalKey)

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

variable {k N p : ℕ}

private theorem removed {G : Type} [CommGroup G] (read : Key StampedAtom → G)
    (field i p : ℕ) (a : Atom) (tail : Word) (rat : SmallPart.Factors)
    (head : a.rational=(p,1)::rat) :
    value read (words field i 1 (a::tail)) =
      (read (.inl (.prime p)))⁻¹ * value read (terms field i (a::tail)) := by
  simp only [words, List.flatMap_cons, InitialMainSignedRowCm.terms, terms, headTerms, head,
    List.tail_cons, InitialMainSignedRowCm.factors, List.map_cons, Nat.cast_one, one_mul, value,
    List.cons_append, List.map_append, List.prod_cons, List.prod_append, List.map_nil, List.prod_nil,
    zpow_one, zpow_neg, mul_one]
  ac_rfl

theorem value_exact [NeZero N] (f : Field N) (resident : WideAuxFibreCm.Fibre f k)
    (field i : ℕ) (read : Key StampedAtom → (ZMod N)ˣ)
    (qUnit : IsUnit (f.Q : ZMod N))
    (rough : ∀ q, q.Prime → q ≤ LateAuxiliarySchedule.parentAt k (LateAuxiliarySchedule.first k) N → ¬q∣N)
    (sign : (read (.inl .sign) : ZMod N) = -1)
    (denom : (read (.inl (.denominator field)) : ZMod N) = f.Q)
    {bits suffix : List Bool} {word : Word} (hit : f.top p bits=some (.row word,suffix))
    (atoms : WordRead N f.Q f.r field i read word) :
    value read (rule field i p word).2 = read (.inl (.prime p)) := by
  obtain ⟨t, actual⟩ := WideAuxFibreCm.realized f resident hit
  obtain ⟨a, tail, rat, shape, head, _, _, _, _, _, _, _⟩ :=
    LateAuxiliaryReturnedWord.sourceShape f.F f.bad t word actual
  have unit := (LateAuxiliaryReturnedWord.product f.F f.bad t word qUnit rough actual).2.1
  have number := word_value (e:=1) word sign denom atoms
  rw [pow_one, unit] at number
  have full : value read (words field i 1 word) = 1 :=
    Units.val_injective number
  subst word
  rw [removed read field i p a tail rat head] at full
  change value read (terms field i (a::tail)) = _
  calc
    _ = read (.inl (.prime p)) * ((read (.inl (.prime p)))⁻¹ * value read (terms field i (a::tail))) := by simp
    _ = _ := by rw [full, mul_one]

theorem low (f : Field N) (resident : WideAuxFibreCm.Fibre f k) (field i : ℕ)
    {bits suffix : List Bool} {word : Word} (hit : f.top p bits=some (.row word,suffix))
    {q : ℕ} {e : ℤ} (mem : (.inl (.prime q), e) ∈ (rule field i p word).2) :
    q ≤ LateAuxiliarySchedule.baseCut k N := by
  obtain ⟨head,tail,rat,shape,tag,hr,ht⟩ := WideAuxFibreCm.shape f resident hit
  subst word
  simp only [rule, terms, List.mem_append] at mem
  rcases mem with first | rest
  · simp only [headTerms,tag,List.tail_cons,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at first
    rcases first with sign | denom | rat | atom
    · cases sign
    · cases denom
    · obtain ⟨⟨q',m⟩, got, same⟩ := List.mem_map.mp rat
      have eq : q'=q := RationalKey.prime.inj (Sum.inl.inj (congrArg Prod.fst same))
      subst q'
      exact hr _ got
    · cases atom
  · have seen : (.inl (.prime q),e) ∈ InitialMainSignedRowCm.entries field i [((0,1),tail)] := by
      simpa [InitialMainSignedRowCm.entries] using rest
    obtain ⟨row, only, a, present, m, factor, _⟩ := InitialMainSignedRowCm.prime_origin seen
    have eq := List.mem_singleton.mp only
    subst row
    exact ht a present (q,m) factor

end WideAuxReplacementLawCm

#print axioms WideAuxReplacementLawCm.value_exact
#print axioms WideAuxReplacementLawCm.low
