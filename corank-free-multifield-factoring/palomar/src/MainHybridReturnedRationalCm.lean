/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridReturnedNormCm
public import Batteries.Tactic.OpenPrivate
import all RelaxedAnchorWitnessCm
import all MainFloorReturnedParityCm

@[expose] public section

/-! Every stored rational factor in an actual returned Main word
comes from the reached accepted report of that exact atom. -/
noncomputable section
namespace MainHybridReturnedRationalCm

open BitTape.Private.Entry (Setting)
open MainInternalChildLoop (Outcome orderedEntry)
open MainInternalRequestLoop (Word Atom)
open RetimedMainCallbackCm (Plan routes)
open MainHybridReaderCm (descend branch source withChild)
open MainHybridReturnedNormCm (Geometry)
open RetimedMainFloorOrdinaryCm (request completed completed_eq restored reader_eq)
open BitTape.Trial.Auxiliary (task)
open BitYSource.Rank (Request)
open FifthIncoming (fieldPrimes offsets)
open FifthSourceIncidence (pointSlope)
open FifthPrintedGateWiring (accepts)
open SmallFactorStreamedTrials (read_map)
open RelaxedAnchorWitnessCm (TracedWitness trial_trace)
open private bounded_row from RelaxedAnchorWitnessCm
open private noChildren from MainFloorReturnedParityCm

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 5700000

variable {N k q : ℕ}

def Certified (a : Atom) : Prop := ∀ pe∈a.rational,pe.1.Prime ∧ 0 < pe.2

theorem frame (r : Request N) (marked : Bool) {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {raw alg candidates : ℕ} {w tail : List Bool} {word : Word}
    (hit : BitYSource.Frame.run (r.trial rh grh marked) raw alg candidates w=some (.row word,tail))
    (child : ∀ p (s : ZMod p) (w t : List Bool) (L : Word),p.Prime →
      r.params.base < p → r.params.child p s w=some (.row L,t) → ∀ a∈L,Certified a) :
    ∀ a∈word,Certified a := by
  obtain ⟨_,v,rat,algebraic,children,rank,rawChecks,ratOk,algOk,shape,trace⟩ :=
    MainReachedFrameTraceCm.frame r marked raw alg candidates hit
  intro a ha
  rw [shape] at ha
  rcases List.mem_cons.mp ha with eq | old
  · subst a
    exact fun pe h => ⟨(ratOk.2.1 pe h).1,(ratOk.2.1 pe h).2.2⟩
  · have all : ∀ a∈children.flatten,Certified a := by
      apply AuxiliaryReturnedTrace.everyJoined _ trace
      intro p seen word reached atom h
      obtain ⟨bits,left,hit⟩ := reached
      obtain ⟨above,_,e,mem⟩ := orderedEntry seen
      exact child p (pointSlope p v) bits left word (algOk.2.1 (p,e) mem).1 above hit atom h
    exact all a old

theorem floor (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) (prime : q.Prime)
    (hq : a.s.Q ∈ fieldPrimes (request c a s h j).s.M)
    (hr : a.s.r ∈ offsets (request c a s h j).s.M)
    (box : 16 ≤ (request c a s h j).s.M*(request c a s h j).s.V)
    {coins tail : List Bool} {W : Word}
    (hit : (completed c a s h j).read coins=some (.row W,tail)) : ∀ z∈W,Certified z := by
  let r := request c a s h j
  rw [completed_eq,restored,read_map,reader_eq c a s h j prime.pos hq hr box] at hit
  have trace : TracedWitness r (.internal q s) W :=
    bounded_row (fun h e=>trial_trace h e) _ _ _ hit
  obtain ⟨i,rat,alg,children,got,raw,ratOk,algOk,shape,child⟩ := trace
  obtain ⟨_,empty⟩ := noChildren (fun _=>rfl) child
  subst children
  change W=[⟨q,(task r true i).v,rat,(q,1)::alg⟩] at shape
  subst W
  intro z hz
  rw [List.mem_singleton] at hz
  subst z
  exact fun pe h=>⟨(ratOk.2.1 pe h).1,(ratOk.2.1 pe h).2.2⟩

theorem internal (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a) :
    ∀ h j q (s : ZMod q),q.Prime →
      ∀ coins tail W,descend c a h j q s coins=some (.row W,tail) →
      ∀ z∈W,Certified z := by
  intro h
  induction h with
  | zero =>
    intro j q s entered coins tail W hit
    rw [descend] at hit
    cases hit
  | succ h ih =>
    intro j q s entered coins tail W hit
    rw [MainHybridReaderCm.descend_step] at hit
    by_cases range : q≤2^(c.level (j+1)).bits
    · rw [ite_eq_left range] at hit
      by_cases carry : q≤2^(c.level (j+1)).frame.cut
      · rw [ite_eq_left carry] at hit
        exact ih _ q s entered coins tail W hit
      · rw [ite_eq_right carry] at hit
        by_cases terminal : (c.cut (j+1)).next=c.schedule.terminal
        · rw [ite_eq_left terminal] at hit
          have box : 16≤(request c a s h (j+1)).s.M*(request c a s h (j+1)).s.V :=
            geometry.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
          exact floor c a s h (j+1) entered geometry.Q geometry.r box hit
        · rw [ite_eq_right terminal] at hit
          let r := withChild (c.later a q s h (j+1)) (branch c a true h (j+1))
          apply frame r true hit
          intro p t bits suffix word prime above reach
          change branch c a true h (j+1) p t bits=some (.row word,suffix) at reach
          change 2^c.schedule.terminal < p at above
          rw [branch,ite_eq_right (not_le_of_gt above)] at reach
          split at reach
          · exact ih (j+1) p t prime bits suffix word reach
          · cases reach
    · rw [ite_eq_right range] at hit
      cases hit

theorem source_factors (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a)
    {q : ℕ} {coins tail : List Bool} {W : Word}
    (hit : source c a q coins=some (.row W,tail)) : ∀ z∈W,Certified z := by
  let r := withChild (c.first a q) (branch c a false N.size.size (routes (c.tag q)))
  apply frame r false hit
  intro p t bits suffix word prime above reach
  change branch c a false N.size.size (routes (c.tag q)) p t bits=some (.row word,suffix) at reach
  change 2^c.schedule.terminal < p at above
  rw [branch,ite_eq_right (not_le_of_gt above)] at reach
  split at reach
  · exact internal c a geometry _ _ p t prime bits suffix word reach
  · cases reach

end MainHybridReturnedRationalCm

#print axioms MainHybridReturnedRationalCm.source_factors
