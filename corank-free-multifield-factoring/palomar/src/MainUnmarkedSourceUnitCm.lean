/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridReturnedRationalCm
public import MainStreamedDebitCm
public import Batteries.Tactic.OpenPrivate
import all RelaxedAnchorWitnessCm
import all MainFloorReturnedParityCm
import all MainReachedFrameParityCm
import all RoutedSourceSignedProduct

@[expose] public section

/-! The unmarked head retains the quotient by its source prime.
Every marked descendant keeps the full rational cofactor. -/
noncomputable section
namespace MainUnmarkedSourceUnitCm

open Finset
open BitTape.Private.Entry (Setting)
open BitYSource.Rank (Request)
open MainInternalChildLoop (orderedEntry)
open MainInternalRequestLoop (Atom Word)
open MainHybridReaderCm (descend branch source withChild)
open RetimedMainCallbackCm (Plan routes)
open RetimedMainFloorOrdinaryCm (request completed completed_eq restored reader_eq)
open FifthIncoming (fieldPrimes offsets fieldPrimeData primeCoprime)
open FifthOwnRationalPopulation (rationalCutoff)
open FifthSourceIncidence (pointSlope)
open FifthPrintedGateWiring (accepts acceptsSmooth)
open FifthRationalLedger (evalAtom evalCorrection rationalValue fieldValue)
open FifthSignedSourceWord (sourceResidue)
open RelaxedAnchorWitnessCm (TracedWitness trial_trace)
open SmallFactorStreamedTrials (read_map)
open private bounded_row from RelaxedAnchorWitnessCm
open private noChildren from MainFloorReturnedParityCm
open private box_point from MainReachedFrameParityCm
open private productOne from RoutedSourceSignedProduct
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 5800000

variable {N k Q r q : ℕ}

def RoughAt (N y : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ y → ¬p ∣ N

private theorem cofactorUnit {y n : ℕ} {fs : SmallPart.Factors}
    (rough : RoughAt N y) (checked : accepts y n fs) :
    IsUnit (SmallPart.value fs : ZMod N) := by
  rw [checked.2.2]
  apply (ZMod.isUnit_iff_coprime n N).mpr
  have smooth := acceptsSmooth checked
  exact PublicAnchorGuards.coprime_of_smooth_rough n N y
    (fun p prime divides => Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp smooth p prime divides))
    (fun p prime divides => lt_of_not_ge (fun le => rough p prime le divides))

def Neutral (N Q r : ℕ) (a : Atom) : Prop :=
  IsUnit (evalAtom N Q r a) ∧ evalCorrection N Q a * evalAtom N Q r a = 1

private theorem neutralAtom {y : ℕ} (a : Atom)
    (rough : RoughAt N y) (den : IsUnit (Q : ZMod N))
    (checked : accepts y (r * a.point.2 - Q * a.point.1) a.rational) :
    Neutral N Q r a := by
  have positive := checked.1
  have euclidean : Q * a.point.1 + 1 * SmallPart.value a.rational = r * a.point.2 := by
    rw [one_mul, checked.2.2, Nat.add_sub_of_le (by omega)]
  simpa only [Neutral, evalAtom, evalCorrection, Nat.cast_one] using
    sourceResidue a.point euclidean den (cofactorUnit (N := N) rough checked)
      (by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1 : ZMod N)))

private theorem neutralFrame (R : Request N)
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    (rough : RoughAt N R.params.y) (den : IsUnit (R.s.Q : ZMod N))
    (known : ∀ p (s : ZMod p) (bits tail : List Bool) (w : Word), p.Prime →
      R.params.base < p → R.params.child p s bits = some (.row w,tail) →
      ∀ a ∈ w, Neutral N R.s.Q R.s.r a)
    {raw alg cand : ℕ} {coins tail : List Bool} {W : Word}
    (hit : BitYSource.Frame.run (R.trial rh grh true) raw alg cand coins = some (.row W,tail)) :
    ∀ a ∈ W, Neutral N R.s.Q R.s.r a := by
  obtain ⟨i,v,rat,algebraic,children,decoded,checks,ratOk,algOk,shape,trace⟩ :=
    MainReachedFrameTraceCm.frame R true raw alg cand hit
  intro a ha
  rw [shape] at ha
  rcases List.mem_cons.mp ha with equal | later
  · subst a
    exact neutralAtom _ rough den ratOk
  · apply AuxiliaryReturnedTrace.everyJoined _ trace _ ?_ a later
    intro p seen w reached z hz
    obtain ⟨bits,left,read⟩ := reached
    obtain ⟨above,_,e,mem⟩ := orderedEntry seen
    exact known p (pointSlope p v) bits left w (algOk.2.1 (p,e) mem).1 above read z hz

private theorem neutralFloor (c : Plan N) (a : Setting k N)
    (geometry : MainHybridParityCm.Geometry a) (s : ZMod q)
    (rough : RoughAt N (RetimedMainFloorOverrideCm.rational N))
    (den : IsUnit (a.s.Q : ZMod N)) (h j : ℕ) (prime : q.Prime)
    {coins tail : List Bool} {W : Word}
    (hit : (completed c a s h j).read coins = some (.row W,tail)) :
    ∀ z ∈ W, Neutral N a.s.Q a.s.r z := by
  let R := request c a s h j
  have box : 16 ≤ R.s.M * R.s.V :=
    geometry.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  rw [completed_eq,restored,read_map,reader_eq c a s h j prime.pos geometry.Q geometry.r box] at hit
  have trace : TracedWitness R (.internal q s) W :=
    bounded_row (fun h e => trial_trace h e) _ _ _ hit
  obtain ⟨i,rat,alg,children,got,raw,ratOk,algOk,shape,child⟩ := trace
  obtain ⟨_,empty⟩ := noChildren (fun _ => rfl) child
  subst children
  let v := (BitTape.Trial.Auxiliary.task R true i).v
  change W = [⟨q,v,rat,(q,1)::alg⟩] at shape
  subst W
  intro z hz
  rw [List.mem_singleton] at hz
  subst z
  apply neutralAtom _ rough den
  change accepts R.params.y (a.s.r*v.2-a.s.Q*v.1) rat
  have jobQ : (R.job i).p.Q = a.s.Q := rfl
  have jobR : (R.job i).p.r = a.s.r := rfl
  simpa only [v, BitTape.Trial.Auxiliary.task, BitYSource.Point.Task.a,
    BitTape.Trial.Auxiliary.left, BitTape.Trial.Auxiliary.divide,
    BitTape.Trial.Auxiliary.inside, ite_eq_left (show true = true from rfl),
    jobQ, jobR, one_dvd, ite_true, Nat.div_one] using ratOk

private theorem internal (c : Plan N) (a : Setting k N)
    (geometry : MainHybridParityCm.Geometry a)
    (rough : RoughAt N (rationalCutoff N))
    (floorRough : RoughAt N (RetimedMainFloorOverrideCm.rational N))
    (den : IsUnit (a.s.Q : ZMod N)) :
    ∀ h j q (s : ZMod q), q.Prime → ∀ coins tail W,
      descend c a h j q s coins = some (.row W,tail) →
      ∀ z ∈ W, Neutral N a.s.Q a.s.r z := by
  intro h
  induction h with
  | zero =>
    intro j q s prime coins tail W hit
    rw [descend] at hit
    cases hit
  | succ h ih =>
    intro j q s prime coins tail W hit
    rw [MainHybridReaderCm.descend_step] at hit
    by_cases range : q ≤ 2^(c.level (j+1)).bits
    · rw [ite_eq_left range] at hit
      by_cases carry : q ≤ 2^(c.level (j+1)).frame.cut
      · rw [ite_eq_left carry] at hit
        exact ih _ q s prime coins tail W hit
      · rw [ite_eq_right carry] at hit
        by_cases floor : (c.cut (j+1)).next = c.schedule.terminal
        · rw [ite_eq_left floor] at hit
          exact neutralFloor c a geometry s floorRough den h (j+1) prime hit
        · rw [ite_eq_right floor] at hit
          let R := withChild (c.later a q s h (j+1)) (branch c a true h (j+1))
          apply neutralFrame R rough den _ hit
          intro p t bits left w pp above reached
          change branch c a true h (j+1) p t bits = some (.row w,left) at reached
          change 2^c.schedule.terminal < p at above
          rw [branch,ite_eq_right (not_le_of_gt above)] at reached
          split at reached
          · exact ih _ p t pp bits left w reached
          · cases reached
    · rw [ite_eq_right range] at hit
      cases hit

private theorem headIdentity {p M V : ℕ} {v : FieldIncidences.Point}
    {rat : SmallPart.Factors} {y : ℕ}
    (prime : p.Prime) (below : p < Q) (hq : Q ∈ fieldPrimes M)
    (point : v ∈ FifthChildRationalPopulation.rawBox p M V Q r (BitPrivateTopInput.slope p Q r))
    (checked : accepts y ((r*v.2-Q*v.1)/p) rat) :
    Q*v.1+p*SmallPart.value rat=r*v.2 := by
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨_,lt,_,_,line,_⟩ := Finset.mem_filter.mp point
  have q0 : (Q : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime _ _).mpr
    (primeCoprime prime (fieldPrimeData hq).1 below).symm).ne_zero
  have phase : (Q : ZMod p)*(v.1 : ZMod p)=(r : ZMod p)*(v.2 : ZMod p) := by
    rw [line]
    unfold BitPrivateTopInput.slope
    field_simp [q0]
  have divides : p ∣ r*v.2-Q*v.1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub lt.le]
    push_cast
    rw [phase,sub_self]
  rw [checked.2.2,Nat.mul_div_cancel' divides,Nat.add_sub_of_le lt.le]

/-- Soundness of the actual returned unmarked word. Marked children contribute
one to the corrected modular product, even when the floor widens its cutoff. -/
theorem word (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a)
    (rough : RoughAt N (rationalCutoff N))
    (floorRough : RoughAt N (RetimedMainFloorOverrideCm.rational N))
    (den : IsUnit (a.s.Q : ZMod N)) (prime : q.Prime) (below : q < a.s.Q)
    (tag : IsUnit (q : ZMod N)) {coins tail : List Bool} {W : Word}
    (hit : source c a q coins = some (.row W,tail)) :
    MainStreamedDebitCm.Sound N a.s.Q a.s.r q W := by
  let h := N.size.size
  let j := routes (c.tag q)
  let R := withChild (c.first a q) (branch c a false h j)
  let s := BitPrivateTopInput.slope q a.s.Q a.s.r
  let b := c.root (c.tag q)
  have read : BitYSource.Frame.run (R.trial a.rh a.grh false) b.raw b.alg b.cand coins =
      some (.row W,tail) := hit
  obtain ⟨i,v,rat,alg,children,decoded,checks,ratOk,algOk,shape,trace⟩ :=
    MainReachedFrameTraceCm.frame R false b.raw b.alg b.cand read
  have box : 16 ≤ R.s.M * R.s.V :=
    geometry.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have inside := box_point R prime s geometry.Q geometry.r box rfl rfl decoded
  have eq : a.s.Q*v.1+q*SmallPart.value rat=a.s.r*v.2 :=
    headIdentity prime below geometry.Q inside ratOk
  have head : IsUnit (evalAtom N a.s.Q a.s.r ⟨q,v,rat,alg⟩) ∧
      evalCorrection N a.s.Q ⟨q,v,rat,alg⟩ * evalAtom N a.s.Q a.s.r ⟨q,v,rat,alg⟩ =
      (q : ZMod N) :=
    sourceResidue v eq den (cofactorUnit (N := N) rough ratOk) tag
  have every : ∀ x ∈ children.flatten, Neutral N a.s.Q a.s.r x := by
    apply AuxiliaryReturnedTrace.everyJoined _ trace
    intro p seen w reached z hz
    obtain ⟨bits,left,used⟩ := reached
    obtain ⟨above,_,e,mem⟩ := orderedEntry seen
    change branch c a false h j p (pointSlope p v) bits = some (.row w,left) at used
    change 2^c.schedule.terminal < p at above
    rw [branch,ite_eq_right (not_le_of_gt above)] at used
    split at used
    · exact internal c a geometry rough floorRough den h j p _ (algOk.2.1 (p,e) mem).1
        bits left w used z hz
    · cases used
  change W = (⟨q,v,rat,alg⟩ : Atom)::children.flatten at shape
  refine ⟨?_,?_⟩
  · intro x hx
    rw [shape] at hx
    rcases List.mem_cons.mp hx with same | later
    · subst x
      exact head.1
    · exact (every x later).1
  · calc
      _ = (W.map (fun z => evalCorrection N a.s.Q z * evalAtom N a.s.Q a.s.r z)).prod := by
        rw [List.prod_map_mul]
        rfl
      _ = _ := by
        have done := productOne (fun z => evalCorrection N a.s.Q z * evalAtom N a.s.Q a.s.r z)
          children.flatten (fun z hz => (every z hz).2)
        rw [shape,List.map_cons,List.prod_cons,done,mul_one]
        exact head.2

/-- The caller's factor-list premise uses the very same reader and suffix.
Coprimality of the checked row endpoint supplies every retained prime unit. -/
theorem soundSource (c : Plan N) (a : Setting k N) (row : CappedPrivateDescendantSlotCm.Row N)
    (geometry : MainHybridParityCm.Geometry a)
    (rough : RoughAt N (rationalCutoff N))
    (floorRough : RoughAt N (RetimedMainFloorOverrideCm.rational N))
    (den : IsUnit (a.s.Q : ZMod N)) (coprime : row.original.endpoint.a.Coprime N)
    (below : ∀ e ∈ row.factors, e.1 < a.s.Q) :
    MainStreamedDebitCm.SoundSource a.s.Q a.s.r (source c a) row.factors := by
  intro e mem coins tail W reached
  have legal := row.legal e mem
  have divides : e.1 ∣ row.original.endpoint.a :=
    row.norm ▸ MainTopChildWitness.entryDivides mem legal.2
  have unit := (ZMod.isUnit_iff_coprime e.1 N).mpr (coprime.coprime_dvd_left divides)
  exact word c a geometry rough floorRough den legal.1 (below e mem) unit reached

end MainUnmarkedSourceUnitCm

#print axioms MainUnmarkedSourceUnitCm.word
#print axioms MainUnmarkedSourceUnitCm.soundSource
