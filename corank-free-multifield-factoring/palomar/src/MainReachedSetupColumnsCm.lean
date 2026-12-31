/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedMainNoisePoolCm
public import MainHybridLevelGapCm
public import MainActualReturnedColumnsCm

@[expose] public section

/-! The same selected Main field provides the complete coefficient
word and the leading-coefficient divisor of its bad-prime metadata. -/
noncomputable section
namespace MainReachedSetupColumnsCm

open BitTape.Private.Entry (Setting)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted finish)
open RoughDyadicCoefficientCursor (run scalarCursor)
open PhysicalFiniteSampler (decode)
open VectorCoefficientLaw (listed)
open FifthIncoming (fieldPrimes offsets)
open Wave3GPrivateTenMainInputs (fieldHeight)
open RetimedMainNoisePoolCm (poolRun)
open RetimedMainNoiseSlotCm (slotRun)

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 5200000

private theorem vector_length {σ j d : ℕ} {bits tail : List Bool} {xs : List (Option ℤ)}
    (hit : run σ j d bits = some (xs,tail)) : xs.length=d := by
  induction d generalizing bits tail xs with
  | zero => cases hit; rfl
  | succ d ih =>
    rw [run] at hit
    cases first : scalarCursor σ j (j^24) bits with
    | none => simp [first] at hit
    | some headResult =>
      obtain ⟨z,middle⟩ := headResult
      cases later : run σ j d middle with
      | none => simp [first,later] at hit
      | some result =>
        obtain ⟨zs,left⟩ := result
        simp only [first,Option.bind_some,later,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        simp only [List.length_cons,ih later]

private theorem listed_of_complete {d : ℕ} {xs : List (Option ℤ)}
    (length : xs.length=d) (complete : none ∉ xs) : xs=listed (decode d xs) := by
  apply List.ext_getElem
  · simp [listed,length]
  · intro i left right
    have bound : i<d := by simpa only [length] using left
    simp only [listed,List.getElem_ofFn]
    have has : xs[i] ≠ none := fun empty => complete (empty ▸ List.getElem_mem left)
    cases value : xs[i] with
    | none => exact (has value).elim
    | some z => simp [decode,List.getElem?_eq_getElem left,value]

theorem accepted_length {σ N n Q r s : ℕ} [NeZero N]
    {base : ℕ → ℕ → FieldIncidences.Form (n+2)}
    {outs : List (Outcome N (Accepted n))} {bits tail : List Bool}
    (hit : poolRun σ base Q r s bits = some (outs,tail)) :
    ∀ leaf, Outcome.row leaf ∈ outs → leaf.coefficients.length=n+2 := by
  induction s generalizing bits outs with
  | zero => cases hit; simp
  | succ s ih =>
    rw [poolRun] at hit
    cases first : slotRun (N:=N) σ base Q r bits with
    | none => simp [first] at hit
    | some firstResult =>
      obtain ⟨out,rest⟩ := firstResult
      cases later : poolRun (N:=N) σ base Q r s rest with
      | none => simp [first,later] at hit
      | some laterResult =>
        obtain ⟨more,last⟩ := laterResult
        simp only [first,Option.bind_some,later,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        intro leaf atLeaf
        rcases List.mem_cons.mp atLeaf with here | there
        · subst out
          obtain ⟨xs,drawn,completed⟩ := RetimedMainNoiseSlotCm.slot_reached first
          unfold SharedRootDrawCm.result finish at completed
          cases actual : PhysicalFieldSetup.run (N:=N) Q r (base Q r) xs with
          | failed => simp [actual] at completed
          | factor p good => simp [actual] at completed
          | row F =>
            have eq : leaf = ⟨Q,r,xs,F⟩ := Outcome.row.inj (N:=N) (by simpa [actual] using completed)
            subst leaf
            exact vector_length drawn
        · exact ih later leaf there

theorem accepted_complete {σ N n Q r s : ℕ} [NeZero N]
    {base : ℕ → ℕ → FieldIncidences.Form (n+2)}
    {outs : List (Outcome N (Accepted n))} {bits tail : List Bool}
    (hit : poolRun σ base Q r s bits = some (outs,tail))
    {leaf : Accepted n} (present : Outcome.row leaf ∈ outs) :
    leaf.coefficients = listed (decode (n+2) leaf.coefficients) :=
  listed_of_complete (accepted_length hit leaf present) (RetimedMainNoisePoolCm.pool_rows hit leaf present).2.2.complete

theorem metadata_leading (N n w : ℕ) (F : FieldIncidences.Form (n+2)) :
    F (Fin.last (n+2)) ∣ (BitIntegerProbeCursor.numbers N n F w).bad := by
  unfold BitIntegerProbeCursor.numbers
  dsimp only
  exact dvd_mul_right _ _

theorem geometry {σ N k n Q r s : ℕ} [NeZero N]
    {c : RetimedMainCallbackCm.Plan N} {a : Setting k N}
    {base : ℕ → ℕ → FieldIncidences.Form (n+2)} {outs : List (Outcome N (Accepted n))}
    {bits tail : List Bool} {leaf : Accepted n}
    (hit : poolRun σ base Q r s bits = some (outs,tail)) (present : Outcome.row leaf ∈ outs)
    (fieldPrime : Q ∈ fieldPrimes (fieldHeight N)) (offset : r ∈ offsets (fieldHeight N))
    (height : 16≤fieldHeight N) (sameQ : a.s.Q=leaf.Q) (sameR : a.s.r=leaf.r)
    (degree : a.s.n=n) (coefficients : a.s.xs=leaf.coefficients)
    (metadata : a.bad = (BitIntegerProbeCursor.numbers N a.s.n (BitYSetup.Field.Guard.F a.s)
      (LateUniformProbeFamily.width N)).bad)
    (gaps : MainHybridParityCm.Geometry a → a.s.xs = listed (decode (a.s.n+2) a.s.xs) →
      MainHybridReturnedNormCm.Geometry c a) :
    MainHybridReturnedNormCm.Geometry c a ∧ (BitYSetup.Field.Guard.F a.s) (Fin.last (a.s.n+2)) ∣ a.bad := by
  obtain ⟨Qsame,rsame,_⟩ := RetimedMainNoisePoolCm.pool_rows hit leaf present
  have field : MainHybridParityCm.Geometry a :=
    ⟨by rw [sameQ,Qsame]; exact fieldPrime,by rw [sameR,rsame]; exact offset,height⟩
  have complete : a.s.xs = listed (decode (a.s.n+2) a.s.xs) := by
    rw [coefficients,degree]
    exact accepted_complete hit present
  exact ⟨gaps field complete,metadata ▸ metadata_leading _ _ _ _⟩

end MainReachedSetupColumnsCm

#print axioms MainReachedSetupColumnsCm.geometry
