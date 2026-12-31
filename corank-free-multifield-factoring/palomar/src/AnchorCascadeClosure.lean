module

public import BitTapeBlock
public import InterleavedPivotDAG
import all BitTapeBlock

@[expose] public section

namespace AnchorCascadeClosure

/-- Pending requests and rows whose support has been emitted. -/
structure Requests (Key : Type) where
  pending : Finset Key
  emitted : Finset Key

variable {Key : Type} [DecidableEq Key]

def requestedAt (tier : Key → ℕ) (j : ℕ) (s : Requests Key) : Finset Key :=
  s.pending.filter (fun key => tier key = j) \ s.emitted

def visitBand (tier : Key → ℕ) (depends : Key → Finset Key) (j : ℕ)
    (s : Requests Key) : Requests Key :=
  let fresh := requestedAt tier j s
  let emitted := s.emitted ∪ fresh
  ⟨(s.pending ∪ fresh.biUnion depends) \ emitted, emitted⟩

def descend (tier : Key → ℕ) (depends : Key → Finset Key) :
    ℕ → Requests Key → Requests Key
  | 0, s => s
  | j + 1, s => descend tier depends j (visitBand tier depends j s)

def Covered (depends : Key → Finset Key) (s : Requests Key) : Prop :=
  ∀ key ∈ s.emitted, depends key ⊆ s.pending ∪ s.emitted

private theorem visitBand_known (tier : Key → ℕ) (depends : Key → Finset Key) (j : ℕ)
    (s : Requests Key) :
    s.pending ∪ s.emitted ⊆ (visitBand tier depends j s).pending ∪ (visitBand tier depends j s).emitted := by
  intro key known
  rw [Finset.mem_union] at known ⊢
  by_cases seen : key ∈ (visitBand tier depends j s).emitted
  · exact Or.inr seen
  · have oldPending := known.resolve_right
      (fun old => seen (Finset.mem_union_left _ old))
    exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ oldPending, seen⟩)

private theorem visitBand_covered {tier : Key → ℕ} {depends : Key → Finset Key}
    {j : ℕ} {s : Requests Key} (old : Covered depends s) : Covered depends (visitBand tier depends j s) := by
  intro key seen target required
  change key ∈ s.emitted ∪ requestedAt tier j s at seen
  rcases Finset.mem_union.mp seen with done | fresh
  · exact visitBand_known tier depends j s (old key done required)
  · by_cases found : target ∈ (visitBand tier depends j s).emitted
    · exact Finset.mem_union_right _ found
    · have new : target ∈ (requestedAt tier j s).biUnion depends :=
        Finset.mem_biUnion.mpr ⟨key, fresh, required⟩
      exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ new, found⟩)

private theorem visitBand_lower {tier : Key → ℕ} {depends : Key → Finset Key}
    {j : ℕ} {s : Requests Key}
    (edges : ∀ key target, target ∈ depends key → tier target < tier key)
    (old : ∀ key ∈ s.pending, tier key < j + 1) :
    ∀ key ∈ (visitBand tier depends j s).pending, tier key < j := by
  intro key pending
  obtain ⟨source, notSeen⟩ := Finset.mem_sdiff.mp pending
  rcases Finset.mem_union.mp source with existing | generated
  · have oldBound := old key existing
    have newBound : tier key ≠ j := by
      intro same
      have notOld : key ∉ s.emitted := fun h => notSeen (Finset.mem_union_left _ h)
      exact notSeen (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨existing, same⟩, notOld⟩))
    omega
  · obtain ⟨parent, fresh, reference⟩ := Finset.mem_biUnion.mp generated
    have exactTier := (Finset.mem_filter.mp (Finset.mem_sdiff.mp fresh).1).2
    exact (edges parent key reference).trans_eq exactTier

/-- Every original request is emitted and every emitted row's support
is present when the descending pass finishes. -/
theorem descend_closes {tier : Key → ℕ} {depends : Key → Finset Key}
    (edges : ∀ key target, target ∈ depends key → tier target < tier key)
    (count : ℕ) (s : Requests Key) (old : Covered depends s)
    (bounded : ∀ key ∈ s.pending, tier key < count) :
    let done := descend tier depends count s
    done.pending = ∅ ∧ s.pending ∪ s.emitted ⊆ done.emitted ∧
      ∀ key ∈ done.emitted, depends key ⊆ done.emitted := by
  induction count generalizing s with
  | zero =>
    have empty : s.pending = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun key inPending =>
      Nat.not_lt_zero _ (bounded key inPending)
    refine ⟨empty, ?_, ?_⟩
    · simpa only [descend, empty, Finset.empty_union] using (Finset.Subset.refl s.emitted)
    · intro key seen
      simpa only [descend, empty, Finset.empty_union] using old key seen
  | succ j ih =>
    obtain ⟨empty, known, closed⟩ := ih (visitBand tier depends j s)
      (visitBand_covered old) (visitBand_lower edges bounded)
    exact ⟨empty, (visitBand_known tier depends j s).trans known, closed⟩

def tierNumber (key : ℕ × Fin 3) : ℕ := 3 * key.1 + key.2.val

theorem tierNumber_lt {left right : ℕ × Fin 3}
    (earlier : InterleavedPivotDAG.LexKey left right) : tierNumber left < tierNumber right := by
  rcases earlier with comp | ⟨same, comp⟩
  · have bound := left.2.isLt
    unfold tierNumber
    omega
  · change left.2.val < right.2.val at comp
    unfold tierNumber
    omega

open BitTape

def cascadeWork (tier : Key → ℕ) (depends : Key → Finset Key) (fee : ℕ → Requests Key → ℕ) :
    ℕ → Requests Key → ℕ
  | 0, _ => 1
  | j + 1, s => fee j s + 2 + cascadeWork tier depends fee j (visitBand tier depends j s)

/-- The physical tape loop follows the certified descending stores.
The physical body may be reused at every tier. -/
theorem descend_paid {I : Type} (body : Block I) (gate : I)
    (tier : Key → ℕ) (depends : Key → Finset Key) (fee : ℕ → Requests Key → ℕ)
    (encode : ℕ → Requests Key → Store I Cell)
    (finished : ∀ s, encode 0 s gate = [])
    (step : ∀ j s, encode (j + 1) s gate ≠ [] ∧
      body.Exec (encode (j + 1) s) (encode j (visitBand tier depends j s)) (fee j s))
    (count : ℕ) (s : Requests Key) :
    (body.loop gate).Paid (encode count s) (encode 0 (descend tier depends count s))
      (2 * cascadeWork tier depends fee count s) := by
  apply Block.Exec.paid
  induction count generalizing s with
  | zero => exact body.exit (finished s)
  | succ j ih => exact (step j s).2.iter (step j s).1 (ih (visitBand tier depends j s))

end AnchorCascadeClosure

#print axioms AnchorCascadeClosure.descend_closes
#print axioms AnchorCascadeClosure.tierNumber_lt
#print axioms AnchorCascadeClosure.descend_paid
