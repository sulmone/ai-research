module

public import MainHybridParityCm
public import MainReachedFrameNormCm

@[expose] public section

/-! Verify all Main hybrid atoms against the original resident field.
Each ordered child is a marked root of that same field. -/
noncomputable section
namespace MainHybridReturnedNormCm

open BitTape.Private.Entry (Setting)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainReturnedNormFactors (ValidNorm)
open RetimedMainCallbackCm (Plan routes)
open MainHybridReaderCm (descend branch source withChild)
open FifthSourceIncidence (pointSlope)
open FifthSourcePublicRow (publicColumn)

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 4300000

variable {N k : ℕ}

structure Geometry (c : Plan N) (a : Setting k N) : Prop where
  field : MainHybridParityCm.Geometry a
  complete : a.s.xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (a.s.n+2) a.s.xs)
  rootGap : ∀ p, p.Prime → (c.first a p).params.Y ≤ (c.first a p).s.V/2
  innerGap : ∀ h j q (s : ZMod q), q.Prime →
    (c.later a q s h j).params.Y ≤ (c.later a q s h j).s.V/2

theorem internal (c : Plan N) (a : Setting k N) (geometry : Geometry c a) :
    ∀ h j q (s : ZMod q), q.Prime → FieldIncidences.isRoot (BitYSetup.Field.Guard.F a.s) q s.val →
      ∀ coins tail W, descend c a h j q s coins = some (.row W,tail) →
      ∀ z ∈ W, ValidNorm (BitYSetup.Field.Guard.F a.s) z := by
  intro h
  induction h with
  | zero =>
    intro j q s entered marked coins tail W hit
    rw [descend] at hit
    cases hit
  | succ h ih =>
    intro j q s entered marked coins tail W hit
    rw [MainHybridReaderCm.descend_step] at hit
    by_cases range : q ≤ 2^(c.level (j+1)).bits
    · rw [ite_eq_left range] at hit
      by_cases carry : q ≤ 2^(c.level (j+1)).frame.cut
      · rw [ite_eq_left carry] at hit
        exact ih _ q s entered marked coins tail W hit
      · rw [ite_eq_right carry] at hit
        by_cases floor : (c.cut (j+1)).next = c.schedule.terminal
        · rw [ite_eq_left floor] at hit
          have box : 16 ≤ (RetimedMainFloorOrdinaryCm.request c a s h (j+1)).s.M *
              (RetimedMainFloorOrdinaryCm.request c a s h (j+1)).s.V :=
            geometry.field.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
          exact (MainFloorReturnedParityCm.returned c a s h (j+1) entered geometry.field.Q geometry.field.r box hit).1
        · rw [ite_eq_right floor] at hit
          let r := withChild (c.later a q s h (j+1)) (branch c a true h (j+1))
          have known (v : FieldIncidences.Point) (l : ℕ) (bits suffix : List Bool) (w : Word) :
              l.Prime → r.params.base < l → FieldIncidences.isRoot r.F l (pointSlope l v).val →
              r.params.child l (pointSlope l v) bits = some (.row w,suffix) → ∀ z ∈ w, ValidNorm r.F z := by
            intro p' above mark hit
            change branch c a true h (j+1) l (pointSlope l v) bits = some (.row w,suffix) at hit
            change 2^c.schedule.terminal < l at above
            rw [branch,ite_eq_right (not_le_of_gt above)] at hit
            split at hit
            · exact ih (j+1) l _ p' mark bits suffix w hit
            · cases hit
          have box : 16 ≤ r.s.M*r.s.V := geometry.field.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
          exact MainReachedFrameNormCm.frame r true entered s rfl rfl rfl geometry.field.Q geometry.field.r box
            (geometry.innerGap h (j+1) q s entered) (fun _ => marked) known hit
    · rw [ite_eq_right range] at hit
      cases hit

theorem source_norm (c : Plan N) (a : Setting k N) (geometry : Geometry c a)
    {q : ℕ} (entered : q.Prime) {coins tail : List Bool} {W : Word}
    (hit : source c a q coins = some (.row W,tail)) : ∀ z ∈ W, ValidNorm (BitYSetup.Field.Guard.F a.s) z := by
  let r := withChild (c.first a q) (branch c a false N.size.size (routes (c.tag q)))
  let s := BitPrivateTopInput.slope q a.s.Q a.s.r
  have common : r.F = BitYSetup.Field.Guard.F a.s := MainHybridParityCm.same_form a geometry.complete
  have known (v : FieldIncidences.Point) (l : ℕ) (bits suffix : List Bool) (w : Word) :
      l.Prime → r.params.base < l → FieldIncidences.isRoot r.F l (pointSlope l v).val →
      r.params.child l (pointSlope l v) bits = some (.row w,suffix) → ∀ z ∈ w, ValidNorm r.F z := by
    intro p' above mark hit
    change branch c a false N.size.size (routes (c.tag q)) l (pointSlope l v) bits = some (.row w,suffix) at hit
    change 2^c.schedule.terminal < l at above
    rw [branch,ite_eq_right (not_le_of_gt above)] at hit
    split at hit
    · rw [common] at mark ⊢
      exact internal c a geometry _ _ l _ p' mark bits suffix w hit
    · cases hit
  have box : 16 ≤ r.s.M*r.s.V := geometry.field.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  rw [←common]
  exact MainReachedFrameNormCm.frame r false entered s rfl rfl rfl geometry.field.Q geometry.field.r box
    (geometry.rootGap q entered) (by nofun) known hit

theorem root_columns (c : Plan N) (a : Setting k N) (geometry : Geometry c a)
    {p q : ℕ} (prime : p.Prime) (entered : q.Prime) (above : LatePrivateCutoffs.units c.floor N < p)
    (good : ¬ (p : ℤ) ∣ a.bad) (leading : (BitYSetup.Field.Guard.F a.s) (Fin.last (a.s.n+2)) ∣ a.bad)
    {coins tail : List Bool} {W : Word} (hit : source c a q coins = some (.row W,tail)) :
    (∀ t : ZMod p, publicColumn (BitYSetup.Field.Guard.F a.s) W p t = 0) ∧
      (W.map fun z => ((FieldIncidences.norm (BitYSetup.Field.Guard.F a.s) z.point).factorization p : ZMod 2)).sum = 0 :=
  MainHybridParityCm.root_columns c a geometry.field prime entered above good leading hit (source_norm c a geometry entered hit)

end MainHybridReturnedNormCm

#print axioms MainHybridReturnedNormCm.root_columns
