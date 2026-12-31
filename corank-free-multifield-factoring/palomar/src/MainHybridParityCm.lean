module

public import MainHybridReaderCm
public import MainReachedFrameParityCm
public import MainFloorReturnedParityCm

@[expose] public section

/-! The retimed Main source reader cancels every good high slope column.
Regular internal frames and the exact marked floor have the same entered
boundary on the retained field. -/
noncomputable section
namespace MainHybridParityCm

open BitTape.Private.Entry (Setting)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainWordIdealParity (word)
open AuxiliaryReturnedIdealParity (boundary)
open RetimedMainCallbackCm (Plan routes)
open MainHybridReaderCm (descend branch source withChild)
open FifthIncoming (fieldPrimes offsets sampledForm)
open FifthSourceIncidence (pointSlope)
open MainReturnedNormFactors (ValidNorm)
open FifthSourcePublicRow (publicColumn columnsOfReturned numericalColumn_eq)
open SmallFactorStreamedTrials (ret)

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 4600000

variable {N k : ℕ}

structure Geometry (a : Setting k N) : Prop where
  Q : a.s.Q ∈ fieldPrimes (Wave3GPrivateTenMainInputs.fieldHeight N)
  r : a.s.r ∈ offsets (Wave3GPrivateTenMainInputs.fieldHeight N)
  height : 16 ≤ Wave3GPrivateTenMainInputs.fieldHeight N

private theorem level_box (c : Plan N) (a : Setting k N) (geometry : Geometry a) {q : ℕ}
    (s : ZMod q) (h j : ℕ) : 16 ≤ (c.later a q s h j).s.M*(c.later a q s h j).s.V := by
  have one : 1 ≤ (c.later a q s h j).s.V := Nat.pow_pos (by decide)
  exact geometry.height.trans (Nat.le_mul_of_pos_right _ one)

private theorem floor_box (c : Plan N) (a : Setting k N) (geometry : Geometry a) {q : ℕ}
    (s : ZMod q) (h j : ℕ) : 16 ≤ (RetimedMainFloorOrdinaryCm.request c a s h j).s.M*
        (RetimedMainFloorOrdinaryCm.request c a s h j).s.V := by
  have one : 1 ≤ (RetimedMainFloorOrdinaryCm.request c a s h j).s.V := Nat.pow_pos (by decide)
  exact geometry.height.trans (Nat.le_mul_of_pos_right _ one)

theorem internal (c : Plan N) (a : Setting k N) (geometry : Geometry a)
    {p : ℕ} (prime : p.Prime) (above : LatePrivateCutoffs.units c.floor N < p)
    (good : ¬ (p : ℤ) ∣ a.bad) (t : ZMod p) :
    ∀ h j q (s : ZMod q), q.Prime → ∀ coins tail W,
      descend c a h j q s coins = some (.row W,tail) → word W p t = boundary q s p t := by
  intro h
  induction h with
  | zero =>
    intro j q s entered coins tail W hit
    rw [descend] at hit
    cases hit
  | succ h ih =>
    intro j q s entered coins tail W hit
    rw [MainHybridReaderCm.descend_step] at hit
    by_cases range : q ≤ 2^(c.level (j+1)).bits
    · rw [ite_eq_left range] at hit
      by_cases carry : q ≤ 2^(c.level (j+1)).frame.cut
      · rw [ite_eq_left carry] at hit
        exact ih _ q s entered coins tail W hit
      · rw [ite_eq_right carry] at hit
        by_cases floor : (c.cut (j+1)).next = c.schedule.terminal
        · rw [ite_eq_left floor] at hit
          exact (MainFloorReturnedParityCm.returned c a s h (j+1) entered geometry.Q geometry.r
            (floor_box c a geometry s h (j+1)) hit).2 p prime above t
        · rw [ite_eq_right floor] at hit
          let r := withChild (c.later a q s h (j+1)) (branch c a true h (j+1))
          have known (v : FieldIncidences.Point) (l : ℕ) (bits suffix : List Bool) (w : Word) :
              l.Prime → r.params.base < l →
              r.params.child l (pointSlope l v) bits = some (.row w,suffix) →
              word w p t = boundary l (pointSlope l v) p t := by
            intro p' above hit
            change branch c a true h (j+1) l (pointSlope l v) bits = some (.row w,suffix) at hit
            change 2^c.schedule.terminal < l at above
            rw [branch,ite_eq_right (not_le_of_gt above)] at hit
            split at hit
            · exact ih (j+1) l _ p' bits suffix w hit
            · cases hit
          have pAbove : r.params.base < p := by
            change 2^c.schedule.terminal < p
            rw [c.floor_eq]
            exact above
          exact MainReachedFrameParityCm.parity r true entered s prime pAbove good t rfl rfl rfl geometry.Q geometry.r
            (level_box c a geometry s h (j+1)) known hit
    · rw [ite_eq_right range] at hit
      cases hit

theorem root_zero (c : Plan N) (a : Setting k N) (geometry : Geometry a)
    {p q : ℕ} (prime : p.Prime) (entered : q.Prime) (above : LatePrivateCutoffs.units c.floor N < p)
    (good : ¬ (p : ℤ) ∣ a.bad) (t : ZMod p) {coins tail : List Bool} {W : Word}
    (hit : source c a q coins = some (.row W,tail)) : word W p t=0 := by
  let r := withChild (c.first a q) (branch c a false N.size.size (routes (c.tag q)))
  let s := BitPrivateTopInput.slope q a.s.Q a.s.r
  have known (v : FieldIncidences.Point) (l : ℕ) (bits suffix : List Bool) (w : Word) :
      l.Prime → r.params.base < l → r.params.child l (pointSlope l v) bits = some (.row w,suffix) →
      word w p t = boundary l (pointSlope l v) p t := by
    intro p' above' hit
    change branch c a false N.size.size (routes (c.tag q)) l (pointSlope l v) bits = some (.row w,suffix) at hit
    change 2^c.schedule.terminal < l at above'
    rw [branch,ite_eq_right (not_le_of_gt above')] at hit
    split at hit
    · exact internal c a geometry prime above good t _ _ l _ p' bits suffix w hit
    · cases hit
  have box : 16 ≤ r.s.M*r.s.V := by
    have one : 1 ≤ r.s.V := Nat.pow_pos (by decide)
    exact geometry.height.trans (Nat.le_mul_of_pos_right _ one)
  have pAbove : r.params.base < p := by
    change 2^c.schedule.terminal < p
    rw [c.floor_eq]
    exact above
  exact MainReachedFrameParityCm.parity r false entered s prime pAbove good t rfl rfl rfl geometry.Q geometry.r box known hit

theorem same_form (a : Setting k N)
    (complete : a.s.xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (a.s.n+2) a.s.xs)) :
    BitYSource.Forms.form false a.s = BitYSource.Forms.form true a.s := by
  simp only [BitYSource.Forms.form,BitYSource.Forms.top,Bool.false_eq_true,ite_false,ite_true,
    BitYSetup.Field.Guard.F,MainParentChildIncidences.tapeForm]
  rw [←complete]

theorem root_columns (c : Plan N) (a : Setting k N) (geometry : Geometry a)
    {p q : ℕ} (prime : p.Prime) (entered : q.Prime) (above : LatePrivateCutoffs.units c.floor N < p)
    (good : ¬ (p : ℤ) ∣ a.bad)
    (leading : (BitYSetup.Field.Guard.F a.s) (Fin.last (a.s.n+2)) ∣ a.bad)
    {coins tail : List Bool} {W : Word} (hit : source c a q coins = some (.row W,tail))
    (norms : ∀ z ∈ W, ValidNorm (BitYSetup.Field.Guard.F a.s) z) :
    (∀ t : ZMod p, FifthSourcePublicRow.publicColumn (BitYSetup.Field.Guard.F a.s) W p t = 0) ∧
      (W.map fun z => ((FieldIncidences.norm (BitYSetup.Field.Guard.F a.s) z.point).factorization p : ZMod 2)).sum = 0 := by
  exact FifthSourcePublicRow.columnsOfReturned _ _ a.bad prime good leading norms
    (fun t => (FifthSourcePublicRow.numericalColumn_eq _ _ p t norms).trans
      (root_zero c a geometry prime entered above good t hit))

end MainHybridParityCm

#print axioms MainHybridParityCm.root_zero
#print axioms MainHybridParityCm.root_columns
