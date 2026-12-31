module

public import RelaxedTerminalParityCm

@[expose] public section

/-! All atoms in the reached terminal word carry full verified factors.
This turns above-floor slope cancellation into the public ideal and norm
column identities for the mounted polynomial. -/
noncomputable section
namespace RelaxedReturnedColumnsCm

open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word Atom)
open MainReturnedNormFactors (ValidNorm)
open AuxiliaryReturnedFactors (ValidRational restored restoredCons)
open AuxiliaryExecutedFrame (Mode)
open BitTape.Trial.Auxiliary (task inside)
open BitAuxiliaryNumberSchedule (Frame)
open FifthSourceIncidence (pointSlope)
open ReachedAuxiliarySource (inPrimeInterval interval_iff)
open RelaxedAnchorWitnessCm (frame_trace ChildRows)
open RelaxedDispatchCm (Mount)
open RelaxedDispatchCm.Mount (Ready)
open SmallFactorStreamedTrials (ret)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {N W : ℕ} {c : Mount N}

private theorem arguments (R : Frame) (m : Mode) (rows : List Frame) (i : ℕ) :
    let r := c.job R m rows
    let s := task r (inside m) i
    s.a = AuxiliaryExecutedArguments.rational m.tag c.field.Q c.field.r s.v ∧
    s.b = AuxiliaryExecutedArguments.algebraic m.parent c.field.F s.v := by
  let r := c.job R m rows
  have q : (r.job i).p.q = m.prime := rfl
  change (task r (inside m) i).a = _ ∧ (task r (inside m) i).b = _
  cases m <;> simp only [task, BitTape.Trial.Auxiliary.left, BitTape.Trial.Auxiliary.right,
    inside, Bool.false_eq_true, ite_true, ite_false, AuxiliaryExecutedArguments.rational,
    AuxiliaryExecutedArguments.algebraic, BitTape.Trial.Auxiliary.divide, q, BitPrivateInternalInput.norm_eq] <;>
    exact ⟨rfl, rfl⟩

private theorem children_success {rows : List Frame} {q : ℕ} {s : ZMod q}
    {coins tail : List Bool} {word : Word}
    (hit : c.children rows q s coins = some (.row word, tail)) :
    q.Prime ∧ c.descend (.internal q s) (BitTape.Public.lookup q rows) coins = some (.row word, tail) := by
  unfold Mount.children at hit
  by_cases live : inPrimeInterval c.field.S.base c.field.S.first.child q = true
  · rw [ite_eq_left live] at hit
    exact ⟨((interval_iff c.field.rh c.field.grh _ _ _).mp live).1, hit⟩
  · simp [live, ret] at hit

private theorem descent_valid (c : Mount N) (B : ℕ) (cutoff : c.rational ≤ B) (positive : 1 ≤ B)
    (depth : ℕ) :
    ∀ (rows : List Frame), rows.length ≤ depth → ∀ m : Mode, m.prime.Prime → m.tag ≤ B →
      ∀ (coins tail : List Bool) (result : Word), c.descend m rows coins = some (.row result, tail) →
      ∀ a ∈ result, ValidNorm c.field.F a ∧ ValidRational B c.field.Q c.field.r a := by
  induction depth with
  | zero =>
    intro rows small m _ _ coins tail result hit
    have empty : rows = [] := List.length_eq_zero_iff.mp (by omega)
    subst rows
    rw [Mount.descend] at hit
    cases hit
  | succ depth ih =>
    intro rows small m parent bound coins tail result hit
    cases rows with
    | nil =>
      rw [Mount.descend] at hit
      cases hit
    | cons R rows =>
      obtain ⟨i, rat, alg, children, _, raw, rational, algebraic, shape, trace⟩ := frame_trace hit
      let v := (task (c.job R m rows) (inside m) i).v
      obtain ⟨ratEq, algEq⟩ := arguments (c := c) R m rows i
      rw [ratEq] at rational
      rw [algEq] at algebraic
      have head := AuxiliaryReturnedFactors.head m c.field.F parent v raw rat alg rational algebraic
      change ChildRows (fun q => c.children rows q (pointSlope q v))
        (ordered c.field.S.base c.field.bad alg) children at trace
      have childrenValid (q : ℕ) (w : Word)
          (ran : ∃ coins tail, c.children rows q (pointSlope q v) coins = some (.row w, tail)) :
          ∀ a ∈ w, ValidNorm c.field.F a ∧ ValidRational B c.field.Q c.field.r a := by
        obtain ⟨childCoins, childTail, reached⟩ := ran
        obtain ⟨prime, returned⟩ := children_success reached
        have room := (BitTape.Public.suffix q rows).length_le.trans
          (show rows.length ≤ depth by simpa using small)
        exact ih _ room (.internal q (pointSlope q v)) prime positive _ _ _ returned
      change result = AuxiliaryExecutedFrame.restoreHead m
        (⟨m.prime, v, rat, alg⟩ :: children.flatten) at shape
      rw [shape, restoredCons]
      intro a mem
      rcases List.mem_cons.mp mem with same | remaining
      · subst a
        exact ⟨head.1, AuxiliaryReturnedFactors.acceptsUp (max_le cutoff bound) head.2⟩
      · exact AuxiliaryReturnedTrace.everyJoined _ trace _ (fun q _ w => childrenValid q w) _ remaining

/-- The accepted word gives full algebraic norms and full homogeneous
rational products for every atom, not only the root atom. -/
theorem root_verified {p : ℕ} {coins tail : List Bool} {result : Word}
    (hit : c.top p coins = some (.row result, tail)) :
    ∀ a ∈ result, ValidNorm c.field.F a ∧ ValidRational
      (max c.rational (max p 1)) c.field.Q c.field.r a := by
  unfold Mount.top at hit
  by_cases live : inPrimeInterval c.field.S.base c.field.S.first.parent p = true
  · rw [ite_eq_left live] at hit
    have prime := ((interval_iff c.field.rh c.field.grh _ _ _).mp live).1
    exact descent_valid c _ (le_max_left _ _) ((le_max_right p 1).trans (le_max_right _ _)) _
      (c.field.S.first :: c.field.S.tail) le_rfl (.source p) prime
      ((le_max_left p 1).trans (le_max_right _ _)) _ _ _ hit
  · simp [live, ret] at hit

def highRational (floor : ℕ) (word : Word) : SmallPart.Factors :=
  (word.flatMap Atom.rational).filter fun pe => decide (floor < pe.1)

/-- Above the floor, the terminal word carries its requested rational mark
and the remaining factors from the ordinary reports. Every remaining key
is at most the independently mounted rational cutoff. -/
theorem rational_residuals {p : ℕ} {coins tail : List Bool} {result : Word}
    (hit : c.top p coins = some (.row result, tail)) :
    ∃ residual : SmallPart.Factors,
      highRational c.field.S.base result = (p, 1) :: residual ∧
        ∀ pe ∈ residual, pe.1.Prime ∧ c.field.S.base < pe.1 ∧ pe.1 ≤ c.rational ∧ 0 < pe.2 := by
  have root := (RelaxedAnchorWitnessCm.root_row hit).1
  have above := ((interval_iff c.field.rh c.field.grh _ _ _).mp root).2.1
  unfold Mount.top at hit
  rw [ite_eq_left root] at hit
  obtain ⟨i, rat, alg, children, _, _, rational, _, shape, trace⟩ := frame_trace hit
  let v := (task (c.job c.field.S.first (.source p) c.field.S.tail) (inside (.source p)) i).v
  change ChildRows (fun q => c.children c.field.S.tail q (pointSlope q v))
    (ordered c.field.S.base c.field.bad alg) children at trace
  have childValid : ∀ a ∈ children.flatten,
      ValidRational (max c.rational 1) c.field.Q c.field.r a := by
    apply AuxiliaryReturnedTrace.everyJoined _ trace
    intro q _ w reached a mem
    obtain ⟨coins, tail, done⟩ := reached
    obtain ⟨prime, ran⟩ := children_success done
    exact (descent_valid c _ (le_max_left _ _) (le_max_right _ _) _
      (BitTape.Public.lookup q c.field.S.tail) le_rfl (.internal q (pointSlope q v)) prime
      (le_max_right _ _) _ _ w ran a mem).2
  let remaining := rat ++ children.flatten.flatMap Atom.rational
  let residual := remaining.filter fun pe => decide (c.field.S.base < pe.1)
  refine ⟨residual, ?_, ?_⟩
  · change result = ⟨p, v, (p, 1) :: rat, alg⟩ :: children.flatten at shape
    rw [shape]
    exact List.filter_cons_of_pos (decide_eq_true above)
  · intro pe mem
    obtain ⟨listed, large⟩ := List.mem_filter.mp mem
    have strong : pe.1.Prime ∧ pe.1 ≤ max c.rational 1 ∧ 0 < pe.2 := by
      rcases List.mem_append.mp listed with direct | rest
      · obtain ⟨prime, upper, exponent⟩ := rational.2.1 _ direct
        exact ⟨prime, upper.trans (le_max_left _ _), exponent⟩
      · obtain ⟨a, row, factor⟩ := List.mem_flatMap.mp rest
        exact (childValid a row).2.1 pe factor
    exact ⟨strong.1, of_decide_eq_true large,
      (le_max_iff.mp strong.2.1).resolve_right (not_le_of_gt strong.1.one_lt), strong.2.2⟩

theorem rational_unary_of_cutoff {p : ℕ} {coins tail : List Bool} {result : Word}
    (cut : c.rational ≤ c.field.S.base) (hit : c.top p coins = some (.row result, tail)) :
    highRational c.field.S.base result = [(p, 1)] := by
  obtain ⟨residual, law, bounded⟩ := rational_residuals hit
  have empty : residual = [] := by
    cases residual with
    | nil => rfl
    | cons factor rest =>
      obtain ⟨_, above, below, _⟩ := bounded factor List.mem_cons_self
      exact ((not_lt_of_ge (below.trans cut)) above).elim
  simpa only [empty] using law

/-- Above the recursive floor, both public good ideal and norm columns
vanish on the actual returned word at the mounted field. -/
theorem root_columns (ready : Ready c W) (geometry : RelaxedTerminalParityCm.Geometry c)
    {p q : ℕ} (prime : p.Prime) (above : c.field.S.base < p) (good : ¬ (p : ℤ) ∣ c.field.bad)
    (leading : c.field.F (Fin.last c.field.d) ∣ c.field.bad)
    {coins tail : List Bool} {result : Word} (hit : c.top q coins = some (.row result, tail)) :
    (∀ s : ZMod p, FifthSourcePublicRow.publicColumn c.field.F result p s = 0) ∧
      (result.map fun a => ((FieldIncidences.norm c.field.F a.point).factorization p : ZMod 2)).sum = 0 := by
  have known : ∀ a ∈ result, ValidNorm c.field.F a := fun a mem => (root_verified hit a mem).1
  exact FifthSourcePublicRow.columnsOfReturned c.field.F result c.field.bad prime good leading known
    (fun s => (FifthSourcePublicRow.numericalColumn_eq c.field.F result p s known).trans
      (RelaxedTerminalParityCm.root_zero ready geometry prime above good s hit))

end RelaxedReturnedColumnsCm

#print axioms RelaxedReturnedColumnsCm.root_verified
#print axioms RelaxedReturnedColumnsCm.root_columns
#print axioms RelaxedReturnedColumnsCm.rational_residuals
#print axioms RelaxedReturnedColumnsCm.rational_unary_of_cutoff
