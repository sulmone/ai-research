module

public import DLP.Space.ModeGrid
public import DLP.Space.DifferenceEncoding
public import DLP.Space.StreamingBounds
public import ClauseBound.Inst.CertHalfTab
public import GeneralPieces.Half.List
public import ToTuring.Lib.Int
public import ToTuring.Poly.Comb

@[expose] public section

set_option maxHeartbeats 1000000

namespace DLP.Space

open Groundwork Groundwork.Prog Finset MvPolynomial AppHalfPieces
open GeneralPieces (ptn toPNats)
open GeneralPieces.Ring ClauseBound.Inst.Rec

/-- The window width in unary, followed by the monomial parts, mode shift,
target partition and source partition. -/
abbrev ModeInput := List Unit × List ℕ × ℤ × List ℕ × List ℕ

/-- The first half of the window is positive and the second half is negative. -/
def modeAt (M i : ℕ) : ℤ :=
  if i < M then (i : ℤ) + 1 else -((i - M : ℕ) : ℤ) - 1

def modeWindow (M : ℕ) : List ℤ := (List.range (2 * M)).map (modeAt M)

def modeBounds (a : ModeInput) : List ℕ :=
  (modeWindow a.1.length).map fun k =>
    (if 0 < k then a.2.2.2.2 else a.2.2.2.1).count k.natAbs

def modeRows (a : ModeInput) : List (List ℤ) :=
  a.2.1.map fun n =>
    (modeWindow a.1.length).map fun k => chooseZ (-k - 1) (min n a.1.length - 1)

def modePowers (a : ModeInput) (index : ℕ) : List ℕ :=
  gridDigits (modeBounds a) index

def modeTuple (a : ModeInput) (index : ℕ) : List ℤ :=
  ((List.range (2 * a.1.length)).flatMap fun i =>
    List.replicate ((modePowers a index).getD i 0) (modeAt a.1.length i))

def eraseDerivative (k : ℤ) (state : ℤ × List ℕ) : ℤ × List ℕ :=
  (state.1 * (k * (state.2.count k.natAbs : ℤ)), state.2.erase k.natAbs)

def derivativeList (source : List ℕ) (positive : List ℤ) : ℤ × List ℕ :=
  positive.foldr eraseDerivative (1, source)

def samePartition (left right : List ℕ) : Bool :=
  (left ++ right).all fun j => decide (left.count j = right.count j)

def normalList (target source : List ℕ) (ks : List ℤ) : ℤ :=
  let state := derivativeList source (ks.filter (0 < ·))
  let parts := (ks.filter (· < 0)).map Int.natAbs ++ state.2
  if samePartition target parts then state.1 else 0

def modeAction (a : ModeInput) (index : ℕ) : ℤ :=
  let ks := modeTuple a index
  if ks.sum = -a.2.2.1 then normalList a.2.2.2.1 a.2.2.2.2 ks else 0

/-- Only call finite differences at the homogeneous degree of the
product. Coefficients at other degrees vanish. -/
def homogeneousCoefficient : Stepped DifferenceInput ℤ :=
  Stepped.ite (fun p => decide ((p.1.map List.length).sum = p.2.length))
    coefficientMachine (Stepped.const 0)

def modeGridTerm : Stepped (ModeInput × ℕ) ℤ :=
  Stepped.bind (Stepped.mapIn
    (fun q => encodeCoefficient (modePowers q.1 q.2) (modeRows q.1)) homogeneousCoefficient)
    (Stepped.ofFun fun q => q.2 * modeAction q.1.1 q.1.2)

def modeMachine : Stepped ModeInput ℤ :=
  Stepped.sumRange (fun a => gridRadix (modeBounds a)) modeGridTerm

private theorem samePartition_eq (left right : List ℕ) :
    samePartition left right = true ↔ (left : Multiset ℕ) = right := by
  simp only [samePartition, List.all_eq_true, List.mem_append, decide_eq_true_eq]
  rw [Multiset.ext]
  simp only [Multiset.coe_count]
  constructor
  · intro h j
    by_cases hm : j ∈ left ∨ j ∈ right
    · exact h j hm
    · obtain ⟨hL, hR⟩ := not_or.mp hm
      simp [List.count_eq_zero_of_not_mem hL, List.count_eq_zero_of_not_mem hR]
  · intro h j _
    exact h j

private theorem eraseDerivative_eq (k : ℤ) (hk : k ≠ 0) (z : ℤ) (source : List ℕ)
    (hsource : ClauseBound.Boson.Pos source) :
    ptn (eraseDerivative k (z, source)).2 = (ptn source).erase (pn k) ∧
      (eraseDerivative k (z, source)).1 = z * (k * (ptn source).count (pn k)) := by
  have hk' := pn_coe hk
  have her : ClauseBound.Boson.Pos (source.erase k.natAbs) :=
    fun j hj => hsource j (List.mem_of_mem_erase hj)
  constructor
  · apply toN_injective
    change GeneralPieces.toN (ptn (source.erase k.natAbs)) =
      GeneralPieces.toN ((ptn source).erase (pn k))
    rw [GeneralPieces.Half.toN_ptn her, toN_erase, GeneralPieces.Half.toN_ptn hsource,
      hk', Multiset.coe_erase]
  · change z * (k * (source.count k.natAbs : ℤ)) =
      z * (k * ((ptn source).count (pn k) : ℤ))
    rw [← count_toN, GeneralPieces.Half.toN_ptn hsource, hk', Multiset.coe_count]

private theorem derivativeList_eq (source : List ℕ) (hsource : ClauseBound.Boson.Pos source)
    (ks : List ℤ) (hk : ∀ k ∈ ks, k ≠ 0) :
    (derivativeList source ks).1 = (applyDerivatives ks (ptn source)).1 ∧
    ptn (derivativeList source ks).2 = (applyDerivatives ks (ptn source)).2 ∧
    ClauseBound.Boson.Pos (derivativeList source ks).2 := by
  induction ks with
  | nil => exact ⟨rfl, rfl, hsource⟩
  | cons k ks ih =>
    obtain ⟨ha, hb, hc⟩ := ih (fun j hj => hk j (List.mem_cons_of_mem _ hj))
    obtain ⟨he, hf⟩ := eraseDerivative_eq k (hk k List.mem_cons_self)
      (derivativeList source ks).1 (derivativeList source ks).2 hc
    refine ⟨?_, ?_, fun j hj => hc j (List.mem_of_mem_erase hj)⟩
    · change (eraseDerivative k (derivativeList source ks)).1 =
        (applyDerivatives ks (ptn source)).1 * (k * (applyDerivatives ks (ptn source)).2.count (pn k))
      rw [← ha, ← hb]
      exact hf
    · change ptn (eraseDerivative k (derivativeList source ks)).2 =
        (applyDerivatives ks (ptn source)).2.erase (pn k)
      rw [← hb]
      exact he

theorem normalList_eq (target source : List ℕ) (hπ : ClauseBound.Boson.Pos target)
    (hσ : ClauseBound.Boson.Pos source) (ks : List ℤ) :
    normalList target source ks = normalTupleCoefficient (ptn target) (ptn source) ks := by
  let pos := ks.filter (0 < ·)
  let neg := ks.filter (· < 0)
  obtain ⟨ha, hb, hc⟩ := derivativeList_eq source hσ pos (fun k hk =>
    (show 0 < k by simpa using (List.mem_filter.mp hk).2).ne')
  have hn : ∀ k ∈ neg, k ≠ 0 := fun k hk =>
    (show k < 0 by simpa using (List.mem_filter.mp hk).2).ne
  have hm : (neg.map Int.natAbs : Multiset ℕ) = GeneralPieces.toN (neg.map pn : Ptn) := by
    simp only [GeneralPieces.toN, Multiset.map_coe, List.map_map]
    exact congrArg (fun L : List ℕ => (L : Multiset ℕ)) (List.map_congr_left fun k hk =>
      (pn_coe (hn k hk)).symm)
  have he : samePartition target (neg.map Int.natAbs ++ (derivativeList source pos).2) = true ↔
      ptn target = (neg.map pn : Ptn) + (applyDerivatives pos (ptn source)).2 := by
    rw [samePartition_eq, ← Multiset.coe_add, hm, ← GeneralPieces.Half.toN_ptn hπ,
      ← GeneralPieces.Half.toN_ptn hc, hb]
    unfold GeneralPieces.toN
    rw [← Multiset.map_add]
    exact GeneralPieces.Ring.toN_injective.eq_iff
  change (if samePartition target (neg.map Int.natAbs ++ (derivativeList source pos).2) then
      (derivativeList source pos).1 else 0) =
    if ptn target = (neg.map pn : Ptn) + (applyDerivatives pos (ptn source)).2 then
      (applyDerivatives pos (ptn source)).1 else 0
  rw [ha]
  by_cases h : ptn target = (neg.map pn : Ptn) + (applyDerivatives pos (ptn source)).2
  · simp [h, he.mpr h]
  · simp [h, Bool.eq_false_of_not_eq_true (fun e => h (he.mp e))]

end DLP.Space
