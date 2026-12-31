module

public import MainActualFloorWorkCm
public import RelaxedTerminalParityCm
public import AuxiliaryReturnedFactors
public import Batteries.Tactic.OpenPrivate
import all RelaxedTerminalParityCm
import all AuxiliaryReturnedFactors
import all RelaxedAnchorWitnessCm
import all MainWordIdealParity

@[expose] public section

/-! The actual Main floor word has precisely its entered ideal boundary
above the common floor. Its physical report at the floor has no child. -/
noncomputable section
namespace MainFloorReturnedParityCm

open BitTape.Private.Entry (Setting)
open RetimedMainCallbackCm (Plan)
open RetimedMainFloorOrdinaryCm (request completed completed_eq restored reader_eq)
open BitTape.Trial.Auxiliary (task inside)
open FifthIncoming (fieldPrimes offsets)
open FifthChildRationalPopulation (rawBox)
open FifthSourceIncidence (pointSlope)
open MainInternalChildLoop (Outcome ordered orderedEntry)
open MainInternalRequestLoop (Word Atom)
open MainReturnedNormFactors (ValidNorm)
open MainWordIdealParity (word atom)
open AuxiliaryReturnedIdealParity (boundary)
open FifthPrintedGateWiring (accepts rawChecks)
open AuxiliaryExecutedArguments (algebraic acceptedAlgebraic)
open AuxiliaryExecutedFrame (restoreHead)
open SmallFactorStreamedTrials (read_map)
open RelaxedAnchorWitnessCm (TracedWitness trial_trace ChildRows)
open private bounded_row from RelaxedAnchorWitnessCm
open private mergeEmpty from MainWordIdealParity
open private slope_boundary marked_atom word_cons from RelaxedTerminalParityCm

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 4500000

variable {N k q : ℕ}

private theorem noChildren {child : ℕ → SmallFactorStreamedTrials.Input (Outcome N Word)}
    (stopped : ∀ q, child q = SmallFactorStreamedTrials.ret .failed)
    {qs : List ℕ} {words : List Word} (rows : ChildRows child qs words) : qs=[] ∧ words=[] := by
  cases rows with
  | nil => exact ⟨rfl,rfl⟩
  | cons hit _ =>
    obtain ⟨bits,tail,used⟩ := hit
    rw [stopped _] at used
    cases used

private theorem point_in_box (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) (prime : q.Prime)
    (hq : a.s.Q ∈ fieldPrimes (request c a s h j).s.M)
    (hr : a.s.r ∈ offsets (request c a s h j).s.M)
    (box : 16 ≤ (request c a s h j).s.M*(request c a s h j).s.V)
    (i : ℕ) (good : BitTape.Trial.got (request c a s h j) i = true) :
    (task (request c a s h j) true i).v ∈
      rawBox q (request c a s h j).s.M (request c a s h j).s.V a.s.Q a.s.r s := by
  let r := request c a s h j
  have has := ((Bool.and_eq_true _ _).mp good).1
  cases reached : (BitYPublic.Floor.Rank.decoded (r.job i).p).1 with
  | none =>
    change (BitYPublic.Floor.Rank.decoded (r.job i).p).1.isSome = true at has
    simp [reached] at has
  | some v =>
    have decoded := r.decode_eq i
    change (BitYPublic.Floor.Rank.decoded (r.job i).p).1 =
      PhysicalStripRank.decode q r.s.M r.s.V a.s.Q a.s.r s.val i at decoded
    have value : (r.job i).v = v := by
      unfold BitYSource.Rank.Job.v BitYPublic.Floor.Rank.chosen
      rw [reached]
      rfl
    rw [reached] at decoded
    unfold PhysicalStripRank.decode at decoded
    split at decoded
    · rename_i populated
      have fits := PhysicalStripRank.stripFits box
      rw [PhysicalStripRank.fullCount s prime.pos hq hr fits] at populated
      change (r.job i).v ∈ _
      rw [value, Option.some.inj decoded]
      exact PhysicalStripRank.pointMem s prime.pos hq hr fits populated
    · cases decoded

theorem returned (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) (prime : q.Prime)
    (hq : a.s.Q ∈ fieldPrimes (request c a s h j).s.M)
    (hr : a.s.r ∈ offsets (request c a s h j).s.M)
    (box : 16 ≤ (request c a s h j).s.M*(request c a s h j).s.V)
    {coins tail : List Bool} {W : Word}
    (hit : (completed c a s h j).read coins = some (.row W,tail)) :
    (∀ z ∈ W, ValidNorm (request c a s h j).F z) ∧
      ∀ p : ℕ, p.Prime → LatePrivateCutoffs.units c.floor N < p → ∀ t : ZMod p,
        word W p t = boundary q s p t := by
  let r := request c a s h j
  rw [completed_eq,restored,read_map,reader_eq c a s h j prime.pos hq hr box] at hit
  have trace : TracedWitness r (.internal q s) W :=
    bounded_row (fun h e => trial_trace h e) _ _ _ hit
  obtain ⟨i,rat,alg,children,got,raw,_,ha,shape,child⟩ := trace
  let v := (task r true i).v
  obtain ⟨_,empty⟩ := noChildren (fun _ => rfl) child
  subst children
  change W = [⟨q,v,rat,(q,1)::alg⟩] at shape
  have inside := point_in_box c a s h j prime hq hr box i got
  have cofactor : accepts r.params.Y (algebraic q r.F v) alg := by
    change accepts r.params.Y (task r true i).b alg at ha
    have eq : (task r true i).b = algebraic q r.F v := by
      simp only [task,BitTape.Trial.Auxiliary.right,ite_true,algebraic,BitTape.Trial.Auxiliary.divide,
        BitPrivateInternalInput.norm_eq,v]
      rfl
    rwa [eq] at ha
  obtain ⟨divides,checked⟩ := acceptedAlgebraic cofactor
  subst W
  refine ⟨?_,?_⟩
  · intro z member
    rw [List.mem_singleton] at member
    subst z
    exact ⟨raw.2,raw.1.pos,max r.params.Y q,AuxiliaryReturnedFactors.prependAccepted prime divides checked⟩
  · intro p primeP above t
    have lower : r.params.Y < p := by
      change (2^c.schedule.terminal : ℕ) < p
      rw [c.floor_eq]
      exact above
    have no : ∀ e ∈ alg, e.1 ≠ p := fun e he eq => (not_le_of_gt lower) (eq ▸ (ha.2.1 e he).2.1)
    have zero : MainInternalRecognizedSearch.ledgerExponent p alg=0 :=
      mergeEmpty p alg (fun ⟨e,mem,eq⟩ => no e mem eq)
    rw [word_cons,marked_atom,zero]
    simp only [word,List.map_nil,List.sum_nil,Nat.cast_zero,ite_self,add_zero]
    exact slope_boundary inside primeP t

end MainFloorReturnedParityCm

#print axioms MainFloorReturnedParityCm.returned
