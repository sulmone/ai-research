module

public import MainReachedFrameTraceCm
public import RelaxedTerminalParityCm
public import AuxiliaryReturnedFactors
public import FifthSourcePublicRow
public import Batteries.Tactic.OpenPrivate
import all RelaxedTerminalParityCm
import all AuxiliaryReturnedFactors
import all FifthSourcePublicRow

@[expose] public section

/-! The reached Main frame cancels its verified high algebraic factors
against the returned words of its actual distinct ordered children. -/
noncomputable section
namespace MainReachedFrameParityCm

open MainInternalChildLoop (Outcome ordered orderedEntry)
open MainInternalRequestLoop (Word Atom)
open MainReturnedNormFactors (ValidNorm)
open BitYSource.Rank (Request)
open FifthIncoming (fieldPrimes offsets)
open FifthSourceIncidence (pointSlope)
open FifthChildRationalPopulation (rawBox)
open AuxiliaryReturnedIdealParity (boundary)
open MainWordIdealParity (word atom cancelChildren)
open private child_boundary slope_boundary marked_atom word_cons from RelaxedTerminalParityCm

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4400000

variable {N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

private theorem zip {A B : Type} {as : List A} {bs : List B} {P Q : A→B→Prop}
    (h : List.Forall₂ P as bs) (step : ∀ a ∈ as, ∀ b, P a b → Q a b) : List.Forall₂ Q as bs := by
  induction h with
  | nil => exact .nil
  | cons entry _ ih =>
    exact .cons (step _ List.mem_cons_self _ entry) (ih (fun a ha b h => step a (List.mem_cons_of_mem _ ha) b h))

private theorem box_point (r : Request N) {q : ℕ} (prime : q.Prime) (s : ZMod q)
    (hq : r.s.Q ∈ fieldPrimes r.s.M) (hr : r.s.r ∈ offsets r.s.M) (room : 16 ≤ r.s.M*r.s.V)
    (strip : r.s.q=q) (slope : r.s.slope=s.val) {i : ℕ} {v : FieldIncidences.Point}
    (decoded : PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i = some v) :
    v ∈ rawBox q r.s.M r.s.V r.s.Q r.s.r s := by
  rw [strip,slope] at decoded
  unfold PhysicalStripRank.decode at decoded
  split at decoded
  · rename_i live
    have fits := PhysicalStripRank.stripFits room
    rw [PhysicalStripRank.fullCount s prime.pos hq hr fits] at live
    rw [←Option.some.inj decoded]
    exact PhysicalStripRank.pointMem s prime.pos hq hr fits live
  · cases decoded

theorem parity (r : Request N) (marked : Bool) {q p : ℕ} (entered : q.Prime) (s : ZMod q)
    (prime : p.Prime) (above : r.params.base < p) (good : ¬ (p : ℤ) ∣ r.params.bad) (t : ZMod p)
    (parent : r.params.p=q) (strip : r.s.q=q) (slope : r.s.slope=s.val)
    (hq : r.s.Q ∈ fieldPrimes r.s.M) (hr : r.s.r ∈ offsets r.s.M) (room : 16 ≤ r.s.M * r.s.V)
    (known : ∀ (v : FieldIncidences.Point) (l : ℕ) (coins tail : List Bool) (W : Word),
      l.Prime → r.params.base < l → r.params.child l (pointSlope l v) coins = some (.row W,tail) →
        word W p t = boundary l (pointSlope l v) p t)
    {coins tail : List Bool} {W : Word} {raw alg cand : ℕ}
    (hit : BitYSource.Frame.run (r.trial rh grh marked) raw alg cand coins=some (.row W,tail)) :
    word W p t = (if marked then boundary q s p t else 0) := by
  obtain ⟨i,v,rat,algebraic,children,rank,_,_,accepted,shape,trace⟩ := MainReachedFrameTraceCm.frame r marked raw alg cand hit
  have rawPoint := box_point r entered s hq hr room strip slope rank
  have transferred : List.Forall₂ (fun l w => word w p t = if l=p ∧ pointSlope p v=t then 1 else 0)
      (ordered r.params.base r.params.bad algebraic) children := by
    apply zip trace
    intro l seen w witness
    obtain ⟨bits,suffix,hit⟩ := witness
    obtain ⟨big,_,e,mem⟩ := orderedEntry seen
    exact (known v l bits suffix w (accepted.2.1 (l,e) mem).1 big hit).trans
      (child_boundary l p v t prime)
  have cancel := cancelChildren r.params.base p r.params.bad v algebraic t above good children transferred
  rw [parent] at shape
  subst W
  cases marked
  · rw [word_cons]
    exact cancel
  · change word (⟨q,v,rat,(q,1)::algebraic⟩::children.flatten) p t = boundary q s p t
    rw [word_cons,marked_atom,add_assoc,cancel,add_zero]
    exact slope_boundary rawPoint prime t

end MainReachedFrameParityCm

#print axioms MainReachedFrameParityCm.parity
