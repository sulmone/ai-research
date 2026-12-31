module

public import RelaxedAnchorWitnessCm
public import AuxiliaryReturnedIdealParity
import all AuxiliaryReturnedIdealParity

@[expose] public section

/-! The reached auxiliary tree cancels the algebraic slope columns above
its mounted floor. The rational report cutoff does not enter the cancellation. -/
noncomputable section
namespace RelaxedTerminalParityCm

open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word Atom)
open MainInternalRecognizedSearch (ledgerExponent)
open MainWordIdealParity (atom word cancelChildren)
open FifthSourceIncidence (pointSlope)
open FifthChildRationalPopulation (rawBox)
open AuxiliaryExecutedFrame (Mode restoreHead)
open AuxiliaryReturnedIdealParity (boundary)
open BitTape.Trial.Auxiliary (task inside)
open BitTape.Trial (got)
open BitYPublic.Floor.Rank (decoded chosen)
open BitYSource.Rank (Job)
open BitAuxiliaryNumberSchedule (Frame)
open ReachedAuxiliarySource (inPrimeInterval interval_iff)
open RelaxedDispatchCm (Mount)
open RelaxedDispatchCm.Mount (Ready)
open RelaxedAnchorWitnessCm (frame_trace ChildRows)
open SmallFactorStreamedTrials (ret)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {N W : ℕ} {c : Mount N}

structure Geometry (c : Mount N) : Prop where
  fieldPrime : c.field.Q ∈ FifthIncoming.fieldPrimes c.field.S.height
  offset : c.field.r ∈ FifthIncoming.offsets c.field.S.height

private theorem point_in_box (ready : Ready c W) (geometry : Geometry c)
    {R : Frame} {rows : List Frame} {m : Mode} (active : c.field.Active R) (prime : m.prime.Prime)
    (i : ℕ) (good : got (c.job R m rows) i = true) :
    (task (c.job R m rows) (inside m) i).v ∈ rawBox m.prime c.field.S.height R.width
      c.field.Q c.field.r (LateAuxiliaryFloorRank.residue c.field.Q c.field.r m) := by
  let req := c.job R m rows
  have has := ((Bool.and_eq_true _ _).mp good).1
  cases reached : (decoded (req.job i).p).1 with
  | none =>
    change (decoded (req.job i).p).1.isSome = true at has
    simp [reached] at has
  | some v =>
    let slope := LateAuxiliaryFloorRank.residue c.field.Q c.field.r m
    have decodedEq := req.decode_eq i
    change (decoded (req.job i).p).1 =
      PhysicalStripRank.decode m.prime c.field.S.height R.width c.field.Q c.field.r slope.val i at decodedEq
    have value : (req.job i).v = v := by
      unfold Job.v chosen
      rw [reached]
      rfl
    rw [reached] at decodedEq
    unfold PhysicalStripRank.decode at decodedEq
    split at decodedEq
    · rename_i populated
      have fits := PhysicalStripRank.stripFits (ready.sized.big R active)
      rw [PhysicalStripRank.fullCount slope prime.pos geometry.fieldPrime geometry.offset fits] at populated
      change (req.job i).v ∈ _
      rw [value, Option.some.inj decodedEq]
      exact PhysicalStripRank.pointMem slope prime.pos geometry.fieldPrime geometry.offset fits populated
    · cases decodedEq

private theorem slope_boundary {q p M V Q r : ℕ} {t : ZMod q}
    {v : FieldIncidences.Point} (inside : v ∈ rawBox q M V Q r t)
    (prime : p.Prime) (s : ZMod p) :
    (if q = p ∧ pointSlope p v = s then 1 else (0 : ZMod 2)) = boundary q t p s := by
  by_cases same : q = p
  · subst q
    let _ : NeZero p := ⟨prime.ne_zero⟩
    obtain ⟨_, _, _, _, line, unit⟩ := Finset.mem_filter.mp inside
    have inverse : IsUnit (v.2 : ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr
      ((prime.coprime_iff_not_dvd.mpr unit).symm)
    have equal : pointSlope p v = t := by
      unfold pointSlope
      rw [line, mul_assoc, ZMod.mul_inv_of_unit _ inverse, mul_one]
    simp only [boundary, ZMod.natCast_zmod_val, equal]
  · simp [boundary, same]

private theorem child_boundary (q p : ℕ) (v : FieldIncidences.Point) (s : ZMod p) (prime : p.Prime) :
    boundary q (pointSlope q v) p s = if q = p ∧ pointSlope p v = s then 1 else 0 := by
  by_cases same : q = p
  · subst q
    let _ : NeZero p := ⟨prime.ne_zero⟩
    simp only [boundary, ZMod.natCast_zmod_val]
  · simp [boundary, same]

private theorem word_cons (a : Atom) (tail : Word) (p : ℕ) (s : ZMod p) :
    word (a :: tail) p s = atom a p s + word tail p s := by
  simp only [word, List.map_cons, List.sum_cons]

private theorem marked_atom (q p : ℕ) (v : FieldIncidences.Point) (rat alg : SmallPart.Factors)
    (s : ZMod p) :
    atom ⟨q, v, rat, (q, 1) :: alg⟩ p s =
      (if q = p ∧ pointSlope p v = s then 1 else 0) +
        (if pointSlope p v = s then (ledgerExponent p alg : ZMod 2) else 0) := by
  by_cases equal : q = p <;> by_cases matches' : pointSlope p v = s <;>
    simp [atom, ledgerExponent, equal, matches']

private def expected (m : Mode) (p : ℕ) (s : ZMod p) : ZMod 2 :=
  match m with
  | .source _ => 0
  | .internal q slope => boundary q slope p s

private theorem descent_parity (ready : Ready c W) (geometry : Geometry c)
    {p : ℕ} (prime : p.Prime) (above : c.field.S.base < p) (bad : ¬ (p : ℤ) ∣ c.field.bad)
    (s : ZMod p) (depth : ℕ) :
    ∀ (rows : List Frame), rows.length ≤ depth → (∀ R ∈ rows, c.field.Active R) →
      ∀ m : Mode, m.prime.Prime → ∀ (coins tail : List Bool) (result : Word),
      c.descend m rows coins = some (.row result, tail) → word result p s = expected m p s := by
  induction depth with
  | zero =>
    intro rows small _ m _ coins tail result hit
    have empty : rows = [] := List.length_eq_zero_iff.mp (by omega)
    subst rows
    rw [Mount.descend] at hit
    cases hit
  | succ depth ih =>
    intro rows small active m parent coins tail result hit
    cases rows with
    | nil =>
      rw [Mount.descend] at hit
      cases hit
    | cons R rows =>
      obtain ⟨i, rat, alg, children, gotRank, _, _, _, shape, trace⟩ := frame_trace hit
      let v := (task (c.job R m rows) (inside m) i).v
      have actual := point_in_box ready geometry (active R List.mem_cons_self) parent i gotRank
      change v ∈ _ at actual
      change ChildRows (fun q => c.children rows q (pointSlope q v))
        (ordered c.field.S.base c.field.bad alg) children at trace
      have childrenParity :
          List.Forall₂ (fun q W => word W p s = if q = p ∧ pointSlope p v = s then 1 else 0)
            (ordered c.field.S.base c.field.bad alg) children := by
        refine List.Forall₂.imp ?_ trace
        intro q child reached
        obtain ⟨childTape, unread, returned⟩ := reached
        change c.children rows q (pointSlope q v) childTape = some (.row child, unread) at returned
        by_cases live : inPrimeInterval c.field.S.base c.field.S.first.child q = true
        · have childPrime := ((interval_iff c.field.rh c.field.grh _ _ _).mp live).1
          unfold Mount.children at returned
          rw [ite_eq_left live] at returned
          have suffix := BitTape.Public.suffix q rows
          have room := suffix.length_le.trans (show rows.length ≤ depth by simpa using small)
          have later : ∀ R' ∈ BitTape.Public.lookup q rows, c.field.Active R' :=
            fun R' mem => active R' (List.mem_cons_of_mem _ (suffix.subset mem))
          have parity := ih _ room later (.internal q (pointSlope q v)) childPrime _ _ child returned
          exact parity.trans (child_boundary q p v s prime)
        · unfold Mount.children at returned
          rw [ite_eq_right live] at returned
          cases returned
      have cancel := cancelChildren c.field.S.base p c.field.bad v alg s above bad children childrenParity
      change result = restoreHead m (⟨m.prime, v, rat, alg⟩ :: children.flatten) at shape
      rw [shape]
      cases m with
      | source q =>
        change word (⟨q, v, (q, 1) :: rat, alg⟩ :: children.flatten) p s = 0
        rw [word_cons]
        exact cancel
      | internal q slope =>
        change word (⟨q, v, rat, (q, 1) :: alg⟩ :: children.flatten) p s = boundary q slope p s
        rw [word_cons, marked_atom, add_assoc, cancel, add_zero]
        exact slope_boundary actual prime s

/-- The full returned word's algebraic incidence is zero above the
recursive floor, at each good prime and each individual slope. -/
theorem root_zero (ready : Ready c W) (geometry : Geometry c)
    {p q : ℕ} (prime : p.Prime) (above : c.field.S.base < p) (bad : ¬ (p : ℤ) ∣ c.field.bad)
    (s : ZMod p) {coins tail : List Bool} {result : Word}
    (hit : c.top q coins = some (.row result, tail)) :
    word result p s = 0 := by
  unfold Mount.top at hit
  by_cases live : inPrimeInterval c.field.S.base c.field.S.first.parent q = true
  · rw [ite_eq_left live] at hit
    have rootPrime := ((interval_iff c.field.rh c.field.grh _ _ _).mp live).1
    exact descent_parity ready geometry prime above bad s _ (c.field.S.first :: c.field.S.tail)
      le_rfl (fun _ mem => mem) (.source q) rootPrime _ _ result hit
  · simp [live, ret] at hit

end RelaxedTerminalParityCm

#print axioms RelaxedTerminalParityCm.root_zero
