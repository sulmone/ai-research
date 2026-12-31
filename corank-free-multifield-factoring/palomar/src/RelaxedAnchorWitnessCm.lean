module

public import RelaxedDescentCm

@[expose] public section

/-! An accepted auxiliary word records the reached point and both checked
ordinary cofactors. The incoming marked factor is added to its own side. -/
noncomputable section
namespace RelaxedAnchorWitnessCm

open BitTape.Trial.Auxiliary (task inside after raised)
open BitYSource.Rank (Request)
open BitYSource.Point (Task)
open BitPrivatePointInput (rawTest acceptTest reportedFactor)
open FifthPrintedGateWiring (accepts rawChecks)
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedFrame (Mode restore restoreHead)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (Input ret thenRead transform)
open ReachedAuxiliarySource (inPrimeInterval interval_iff)
open RelaxedDispatchCm (Mount)
open RelaxedDispatchCm.Mount (Ready)
open BitAuxiliaryNumberSchedule (Frame)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

def ChildRows (child : ℕ → Input (Outcome N Word)) (qs : List ℕ) (words : List Word) : Prop :=
  List.Forall₂ (fun q word => ∃ coins tail, child q coins = some (.row word, tail)) qs words

private theorem children_row (child : ℕ → Input (Outcome N Word)) (room : ℕ)
    (qs : List ℕ) {coins tail : List Bool} {words : List Word}
    (hit : BitPrivateChildrenInput.children child room qs coins = some (.row words, tail)) :
    ChildRows child qs words := by
  induction room generalizing qs coins tail words with
  | zero =>
    cases qs with
    | nil =>
      change some (Outcome.row [], coins) = some (Outcome.row words, tail) at hit
      cases hit
      exact List.Forall₂.nil
    | cons q qs => cases hit
  | succ room ih =>
    cases qs with
    | nil =>
      change some (Outcome.row [], coins) = some (Outcome.row words, tail) at hit
      cases hit
      exact List.Forall₂.nil
    | cons q qs =>
      rw [BitPrivateChildrenInput.children] at hit
      unfold thenRead at hit
      cases first : child q coins with
      | none => simp [first] at hit
      | some answer =>
        obtain ⟨reply, rest⟩ := answer
        rw [first] at hit
        cases reply with
        | failed => cases hit
        | factor d proper => cases hit
        | row word =>
          cases later : BitPrivateChildrenInput.children child room qs rest with
          | none => simp [transform, thenRead, later] at hit
          | some answer =>
            obtain ⟨reply, endCoins⟩ := answer
            cases reply with
            | failed => simp [transform, thenRead, later, ReachedFloorTrialDraft.prependWord, ret] at hit
            | factor d proper =>
              simp [transform, thenRead, later, ReachedFloorTrialDraft.prependWord, ret] at hit
            | row more =>
              have shape : word :: more = words := by
                simpa [transform, thenRead, later, ReachedFloorTrialDraft.prependWord, ret]
                  using congrArg (Option.map (fun a => a.1)) hit
              subst words
              exact List.Forall₂.cons ⟨coins, rest, first⟩ (ih qs later)

private def TaskChildren (s : Task N) (alg : SmallPart.Factors) (ws : List Word) : Prop :=
  ChildRows (fun q => s.child q (FifthSourceIncidence.pointSlope q s.v))
    (MainInternalChildLoop.ordered s.base s.bad alg) ws

private def TaskWitness (s : Task N) (word : Word) : Prop :=
  ∃ (rat alg : SmallPart.Factors) (children : List Word),
    rawChecks s.v ∧ accepts s.y s.a rat ∧ accepts s.Y s.b alg ∧
      word = ⟨s.p, s.v, rat, alg⟩ :: children.flatten ∧ TaskChildren s alg children

private theorem task_row {s : Task N} {coins tail : List Bool} {word : Word} {z : Result N Unit}
    (hit : s.play rh grh false coins = some (z, tail)) (row : z.outcome = .row word) :
    TaskWitness s word := by
  unfold Task.play BitYSource.Point.applyFrame BitPrivatePointInput.run at hit
  simp only [Bool.false_eq_true, ite_false] at hit
  by_cases raw : rawTest s.v = true
  · rw [ite_eq_left raw] at hit
    cases ratRead : s.first rh grh coins with
    | none => simp [thenRead, ratRead] at hit
    | some ratResult =>
      obtain ⟨rat, middle⟩ := ratResult
      simp only [thenRead, ratRead, BitPrivatePointInput.afterRat] at hit
      cases ratFactor : reportedFactor N rat with
      | some factor =>
        simp only [ratFactor, ret, Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl, _⟩ := hit
        cases row
      | none =>
        rw [ratFactor] at hit
        by_cases ratPass : acceptTest s.y s.a rat.factors = true
        · rw [ite_eq_left ratPass] at hit
          cases algRead : s.second rh grh middle with
          | none => simp [thenRead, algRead] at hit
          | some algResult =>
            obtain ⟨alg, next⟩ := algResult
            simp only [thenRead, algRead, BitPrivatePointInput.afterAlg] at hit
            cases algFactor : reportedFactor N alg with
            | some factor =>
              simp only [algFactor, ret, Option.some.injEq, Prod.mk.injEq] at hit
              obtain ⟨rfl, _⟩ := hit
              cases row
            | none =>
              rw [algFactor] at hit
              by_cases algPass : acceptTest s.Y s.b alg.factors = true
              · rw [ite_eq_left algPass] at hit
                cases childRead : s.children alg next with
                | none => simp [transform, thenRead, childRead] at hit
                | some childResult =>
                  obtain ⟨child, restCoins⟩ := childResult
                  simp only [transform, thenRead, childRead, ret, Option.some.injEq, Prod.mk.injEq] at hit
                  obtain ⟨rfl, _⟩ := hit
                  cases child with
                  | failed => cases row
                  | factor d proper => cases row
                  | row words =>
                    cases row
                    have trace := childRead
                    unfold Task.children BitPrivateChildrenInput.descend at trace
                    rw [BitPrivateChildrenInput.child_list] at trace
                    exact ⟨rat.factors, alg.factors, words,
                      (BitPrivatePointInput.raw_test rh grh _).mp raw,
                      (BitPrivatePointInput.accept_test rh grh _ _ _).mp ratPass,
                      (BitPrivatePointInput.accept_test rh grh _ _ _).mp algPass, rfl,
                      children_row _ _ _ trace⟩
              · simp only [ite_eq_right algPass, ret, Option.some.injEq, Prod.mk.injEq] at hit
                obtain ⟨rfl, _⟩ := hit
                cases row
        · simp only [ite_eq_right ratPass, ret, Option.some.injEq, Prod.mk.injEq] at hit
          obtain ⟨rfl, _⟩ := hit
          cases row
  · simp only [ite_eq_right raw, ret, Option.some.injEq, Prod.mk.injEq] at hit
    obtain ⟨rfl, _⟩ := hit
    cases row

def Witness (r : Request N) (m : Mode) (word : Word) : Prop :=
  ∃ i rat alg rest,
    let s := task r (inside m) i
    rawChecks s.v ∧ accepts r.params.y s.a rat ∧ accepts r.params.Y s.b alg ∧
      word = restoreHead m (⟨r.params.p, s.v, rat, alg⟩ :: rest)

def TracedWitness (r : Request N) (m : Mode) (word : Word) : Prop :=
  ∃ (i : ℕ) (rat alg : SmallPart.Factors) (children : List Word),
    let s := task r (inside m) i
    BitTape.Trial.got r i = true ∧ rawChecks s.v ∧ accepts r.params.y s.a rat ∧
      accepts r.params.Y s.b alg ∧ word = restoreHead m (⟨r.params.p, s.v, rat, alg⟩ :: children.flatten) ∧
      ChildRows (fun q => r.params.child q (FifthSourceIncidence.pointSlope q s.v))
        (MainInternalChildLoop.ordered r.params.base r.params.bad alg) children

private theorem once_row {r : Request N} {m : Mode} {coins tail : List Bool}
    {word : Word} {z : Result N Unit}
    (hit : TerminalRelaxedTrialCm.once r m rh grh coins = some (z, tail)) (row : z.outcome = .row word) :
    ∃ i, BitTape.Trial.got r i = true ∧ TaskWitness (task r (inside m) i) word := by
  unfold TerminalRelaxedTrialCm.once BitPrivateRankInput.rankThen thenRead at hit
  cases rankRead : BitPrivateRankInput.rankInput r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope coins with
  | none => simp [rankRead] at hit
  | some rankResult =>
    obtain ⟨i, rest⟩ := rankResult
    simp only [rankRead, after] at hit
    by_cases good : BitTape.Trial.got r i = true
    · rw [ite_eq_left good] at hit
      exact ⟨i, good, task_row hit row⟩
    · simp only [ite_eq_right good, BitYSource.Point.declined, Option.some.injEq, Prod.mk.injEq] at hit
      obtain ⟨rfl, _⟩ := hit
      cases row

theorem trial_trace {r : Request N} {m : Mode} {coins tail : List Bool} {word : Word} {z : Result N Unit}
    (hit : TerminalRelaxedTrialCm.trial r m rh grh coins = some (z, tail))
    (row : z.outcome = .row word) : TracedWitness r m word := by
  unfold TerminalRelaxedTrialCm.trial transform thenRead at hit
  cases raw : TerminalRelaxedTrialCm.once r m rh grh coins with
  | none => simp [raw] at hit
  | some result =>
    obtain ⟨original, rest⟩ := result
    simp only [raw, ret, Option.some.injEq, Prod.mk.injEq] at hit
    obtain ⟨rfl, rfl⟩ := hit
    change restore m original.outcome = .row word at row
    cases out : original.outcome with
    | failed =>
      rw [out] at row
      cases row
    | factor d proper =>
      rw [out] at row
      cases row
    | row old =>
      obtain ⟨i, good, rat, alg, children, checked, ratPass, algPass, head, trace⟩ := once_row raw out
      change old = ⟨r.params.p, (task r (inside m) i).v, rat, alg⟩ :: children.flatten at head
      refine ⟨i, rat, alg, children, good, checked, ratPass, algPass, ?_, trace⟩
      simpa only [out, restore, Outcome.row.injEq, head] using row.symm

private theorem bounded_row {predicate : Word → Prop} {once : Input (Result N Unit)}
    (localRow : ∀ {bits tail z word}, once bits = some (z, tail) → z.outcome = .row word → predicate word)
    (raw alg cand : ℕ) {coins tail : List Bool} {word : Word}
    (hit : BitYSource.Frame.run once raw alg cand coins = some (.row word, tail)) :
    predicate word := by
  induction raw generalizing alg cand coins with
  | zero =>
    simp [BitYSource.Frame.run, BitPrivateFrameInput.drive, transform, thenRead, ret] at hit
  | succ raw ih =>
    cases alg with
    | zero => simp [BitYSource.Frame.run, BitPrivateFrameInput.drive, transform, thenRead, ret] at hit
    | succ alg =>
      cases cand with
      | zero => simp [BitYSource.Frame.run, BitPrivateFrameInput.drive, transform, thenRead, ret] at hit
      | succ cand =>
        rw [BitYSource.Frame.again] at hit
        cases search : once coins with
        | none => simp [BitYSource.Frame.next, search] at hit
        | some pair =>
          obtain ⟨z, rest⟩ := pair
          simp only [BitYSource.Frame.next, search] at hit
          split at hit
          · exact ih _ _ hit
          · have row := congrArg (fun pair : Outcome N Word × List Bool => pair.1) (Option.some.inj hit)
            exact localRow search row

theorem frame_trace {c : Mount N} {m : Mode} {R : Frame} {rows : List Frame}
    {coins tail : List Bool} {word : Word}
    (hit : c.descend m (R :: rows) coins = some (.row word, tail)) :
    TracedWitness (c.job R m rows) m word := by
  rw [c.descend_cons] at hit
  exact bounded_row (fun h e => trial_trace h e) _ _ _ hit

theorem frame_row {c : Mount N} {m : Mode} {R : Frame} {rows : List Frame}
    {coins tail : List Bool} {word : Word}
    (hit : c.descend m (R :: rows) coins = some (.row word, tail)) :
    Witness (c.job R m rows) m word := by
  obtain ⟨i, rat, alg, children, _, raw, ratPass, algPass, head, _⟩ := frame_trace hit
  exact ⟨i, rat, alg, children.flatten, raw, ratPass, algPass, head⟩

/-- Every accepted terminal source row starts with its requested rational
mark and certifies the two cofactor reports at the actual mounted cutoffs. -/
theorem root_row {c : Mount N} {p : ℕ} {coins tail : List Bool} {word : Word}
    (hit : c.top p coins = some (.row word, tail)) :
    inPrimeInterval c.field.S.base c.field.S.first.parent p = true ∧
      Witness (c.job c.field.S.first (.source p) c.field.S.tail) (.source p) word := by
  unfold Mount.top at hit
  by_cases gate : inPrimeInterval c.field.S.base c.field.S.first.parent p = true
  · rw [ite_eq_left gate] at hit
    exact ⟨gate, frame_row hit⟩
  · simp [gate, ret] at hit

theorem source_head {c : Mount N} {p : ℕ} {coins tail : List Bool} {word : Word}
    (hit : c.top p coins = some (.row word, tail)) :
    ∃ head rest, word = head :: rest ∧ head.parent = p ∧ head.rational.head? = some (p, 1) := by
  obtain ⟨_, i, rat, alg, rest, _, _, _, eq⟩ := root_row hit
  rw [eq]
  exact ⟨_, rest, rfl, rfl, rfl⟩

/-- The accepted root has the tagged homogeneous rational value and
the actual algebraic norm for the mounted field. -/
theorem root_reports {c : Mount N} {p : ℕ} {coins tail : List Bool} {word : Word}
    (hit : c.top p coins = some (.row word, tail)) :
    ∃ (v : ℕ × ℕ) (rat alg : SmallPart.Factors) (rest : Word),
      rawChecks v ∧
      AuxiliaryExecutedArguments.height c.field.Q c.field.r v = p * SmallPart.value rat ∧
      accepts c.rational (AuxiliaryExecutedArguments.height c.field.Q c.field.r v / p) rat ∧
      accepts c.field.S.first.child (FieldIncidences.norm c.field.F v) alg ∧
      word = ⟨p, v, (p, 1) :: rat, alg⟩ :: rest := by
  obtain ⟨_, i, rat, alg, rest, raw, ratPass, algPass, head⟩ := root_row hit
  let r := c.job c.field.S.first (.source p) c.field.S.tail
  let v := (r.job i).v
  have prime : (r.job i).p.q = p := rfl
  have ratEq : (task r (inside (.source p)) i).a =
      AuxiliaryExecutedArguments.rational p c.field.Q c.field.r v := by
    simp only [task, BitTape.Trial.Auxiliary.left, inside, Bool.false_eq_true, ite_false,
      AuxiliaryExecutedArguments.rational, BitTape.Trial.Auxiliary.divide, prime, v]
    rfl
  have algEq : (task r (inside (.source p)) i).b =
      AuxiliaryExecutedArguments.algebraic 1 c.field.F v := by
    simp only [task, BitTape.Trial.Auxiliary.right, inside, Bool.false_eq_true, ite_false,
      AuxiliaryExecutedArguments.algebraic, BitTape.Trial.Auxiliary.divide, BitPrivateInternalInput.norm_eq, v]
    rfl
  change accepts c.rational (task r (inside (.source p)) i).a rat at ratPass
  change accepts c.field.S.first.child (task r (inside (.source p)) i).b alg at algPass
  rw [ratEq] at ratPass
  rw [algEq] at algPass
  obtain ⟨divides, rational⟩ := AuxiliaryExecutedArguments.acceptedRational ratPass
  obtain ⟨_, algebraic⟩ := AuxiliaryExecutedArguments.acceptedAlgebraic algPass
  exact ⟨v, rat, alg, rest, raw, by rw [rational.2.2, Nat.mul_div_cancel' divides],
    rational, by simpa only [Nat.div_one] using algebraic, head⟩

/-- If the rational screening cutoff lies below the tagged prime, the
checked quotient contains no further copy of that prime. -/
theorem no_extra_root_factor {c : Mount N} {p : ℕ} {coins tail : List Bool} {word : Word}
    (below : c.rational < p) (hit : c.top p coins = some (.row word, tail)) :
    ∃ v rat alg rest, word = ⟨p, v, (p, 1) :: rat, alg⟩ :: rest ∧
      ¬ p ∣ (AuxiliaryExecutedArguments.height c.field.Q c.field.r v / p) := by
  have interval := (root_row hit).1
  have prime := ((interval_iff c.field.rh c.field.grh _ _ _).mp interval).1
  obtain ⟨v, rat, alg, rest, _, _, rational, _, head⟩ := root_reports hit
  refine ⟨v, rat, alg, rest, head, ?_⟩
  intro target
  have smooth := FifthPrintedGateWiring.acceptsSmooth rational
  exact (not_le_of_gt below) (Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp smooth p prime target))

end RelaxedAnchorWitnessCm

#print axioms RelaxedAnchorWitnessCm.root_row
#print axioms RelaxedAnchorWitnessCm.source_head
#print axioms RelaxedAnchorWitnessCm.root_reports
#print axioms RelaxedAnchorWitnessCm.no_extra_root_factor
#print axioms RelaxedAnchorWitnessCm.frame_trace
