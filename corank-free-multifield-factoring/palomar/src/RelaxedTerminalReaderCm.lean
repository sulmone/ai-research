module

public import TerminalExitCm
public import BitTapeFairPrefix
import all BitTapeFairPrefix

public section

/-! A finite fair reader for the exact relaxed terminal queue, with the
same reached rank, report, child and quota choices as the tape program. -/
noncomputable section
namespace RelaxedTerminalReaderCm

open FairStoppedSuffix (Reader)
open FairCursorLaw (mapped)
open SmallFactorStreamedTrials (Input read_bind read_map transform ret thenRead)
open BitTape.Trial.Auxiliary (task inside after raised)
open BitYSource.Rank (Request)
open BitYSource.Point (Task)
open BitAuxiliaryNumberSchedule (Frame)
open AuxiliaryExecutedFrame (Mode)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FifthRecursiveSourceTransaction (Result)
open ReachedAuxiliarySource (inPrimeInterval)
open RelaxedDispatchCm (Mount)
open RelaxedTerminalQueueCm (committed collect)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {N : ℕ}

private def childrenReader (s : Task N) (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word))
    (a : FifthPrintedGateWiring.Report) : Reader (Outcome N (List Word)) :=
  ReachedFloorTrialDraft.childrenReader (fun q => child q (FifthSourceIncidence.pointSlope q s.v))
    s.room (BitPrivateChildrenInput.childList s.base s.bad a.factors)

private def pointReader (s : Task N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) : Reader (Result N Unit) :=
  ReachedFloorTrialDraft.pointReader N s.p s.y s.Y s.a s.b s.v
    (ReachedFloorTrialDraft.rational rh grh N s.y s.a)
    (ReachedFloorTrialDraft.rational rh grh N s.Y s.b) (childrenReader s child)

private theorem point_eq (s : Task N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (ordinary : s.fast = false)
    (live : s.live = true) (same : ∀ q z, (child q z).read = s.child q z) :
    (pointReader s rh grh child).read = s.play rh grh false := by
  funext coins
  have rational : s.first rh grh = (ReachedFloorTrialDraft.rational rh grh N s.y s.a).read :=
    BitPrivateReportInput.rational_eq rh grh _ (BitCantorBudgetedTrial.exact_trial rh grh) _ _ _
  have algebraic : s.second rh grh = (ReachedFloorTrialDraft.rational rh grh N s.Y s.b).read := by
    rw [Task.second, live, ite_eq_left rfl, ordinary]
    exact BitPrivateReportInput.rational_eq rh grh _ (BitCantorBudgetedTrial.exact_trial rh grh) _ _ _
  have children : s.children = fun a => (childrenReader s child a).read := by
    funext a
    unfold Task.children BitPrivateChildrenInput.descend childrenReader
    rw [← BitPrivateChildrenInput.children_eq]
    congr 1
    funext q
    exact (same q _).symm
  unfold Task.play BitYSource.Point.applyFrame
  simp only [Bool.false_eq_true, ite_false]
  rw [rational, algebraic, children, BitPrivatePointInput.run_eq rh grh]
  rfl

private def rankReader (r : Request N) : Reader ℕ :=
  mapped (SmallFactorFairBlocks.digit ((ReachedStripDigit.population r.s.q r.s.M r.s.V
    r.s.Q r.s.r r.s.slope) - 1).size) Fin.val

private theorem rank_eq (r : Request N) :
    (rankReader r).read = BitPrivateRankInput.rankInput r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope := by
  rw [rankReader, BitPrivateRankInput.rankInput, read_map, SmallFactorStreamedTrials.digit_agrees]

def onceReader (r : Request N) (m : Mode) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) : Reader (Result N Unit) :=
  (rankReader r).bind fun i =>
    if BitTape.Trial.got r i then pointReader (task r (inside m) i) rh grh child
    else .done ⟨⟨none, false, false, false⟩, (), .failed⟩

theorem once_eq (r : Request N) (m : Mode) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (ordinary : r.params.fast = false)
    (live : r.params.live = true) (same : ∀ q z, (child q z).read = r.params.child q z) :
    (onceReader r m rh grh child).read = TerminalRelaxedTrialCm.once r m rh grh := by
  unfold onceReader TerminalRelaxedTrialCm.once BitPrivateRankInput.rankThen
  rw [read_bind, rank_eq]
  congr 1
  funext i
  unfold after
  split
  · exact point_eq _ rh grh child ordinary live same
  · rfl

def frameReader (r : Request N) (m : Mode) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (raw alg cand : ℕ) : Reader (Outcome N Word) :=
  mapped (ReachedFloorCounterDraft.drive (mapped (onceReader r m rh grh child) (raised m))
    raw alg cand) Prod.snd

theorem frame_eq (r : Request N) (m : Mode) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (ordinary : r.params.fast = false)
    (live : r.params.live = true) (same : ∀ q z, (child q z).read = r.params.child q z)
    (raw alg cand : ℕ) :
    (frameReader r m rh grh child raw alg cand).read =
      BitYSource.Frame.run (TerminalRelaxedTrialCm.trial r m rh grh) raw alg cand := by
  unfold frameReader BitYSource.Frame.run TerminalRelaxedTrialCm.trial
  rw [read_map, ← BitPrivateFrameInput.drive_eq, read_map, once_eq r m rh grh child ordinary live same]

def descendReader (c : Mount N) (m : Mode) : List Frame → Reader (Outcome N Word)
  | [] => .done .failed
  | R :: rows =>
    let child (q : ℕ) (s : ZMod q) : Reader (Outcome N Word) :=
      if inPrimeInterval c.field.S.base c.field.S.first.child q then
        descendReader c (.internal q s) (BitTape.Public.lookup q rows)
      else .done .failed
    frameReader (c.job R m rows) m c.field.rh c.field.grh child c.field.raw c.field.alg
      (BitTape.Public.Field.cand N)
termination_by rows => rows.length
decreasing_by exact (BitTape.Public.suffix q rows).length_le.trans_lt (by simp)

private theorem descend_eq_at (c : Mount N) (depth : ℕ) :
    ∀ (m : Mode) (rows : List Frame), rows.length ≤ depth →
      (descendReader c m rows).read = c.descend m rows := by
  induction depth with
  | zero =>
    intro m rows small
    have empty : rows = [] := List.length_eq_zero_iff.mp (by omega)
    subst rows
    rw [descendReader, Mount.descend]
    rfl
  | succ depth ih =>
    intro m rows small
    cases rows with
    | nil => rw [descendReader, Mount.descend]; rfl
    | cons R rest =>
      rw [descendReader, c.descend_cons]
      apply frame_eq _ _ _ _ _ rfl rfl
      intro q s
      change (if inPrimeInterval c.field.S.base c.field.S.first.child q then
          descendReader c (.internal q s) (BitTape.Public.lookup q rest) else Reader.done .failed).read =
        c.children rest q s
      unfold Mount.children
      split
      · exact ih _ _ ((BitTape.Public.suffix q rest).length_le.trans (by simpa using small))
      · rfl

theorem descend_eq (c : Mount N) (m : Mode) (rows : List Frame) :
    (descendReader c m rows).read = c.descend m rows :=
  descend_eq_at c rows.length m rows le_rfl

def rootReader (c : Mount N) (p : ℕ) : Reader (Outcome N Word) :=
  if inPrimeInterval c.field.S.base c.field.S.first.parent p then
    descendReader c (.source p) (c.field.S.first :: c.field.S.tail)
  else .done .failed

theorem root_eq (c : Mount N) (p : ℕ) : (rootReader c p).read = c.top p := by
  unfold rootReader Mount.top
  split
  · exact descend_eq c _ _
  · rfl

def collectReader (c : Mount N) (w : ℕ) :
    List ℕ → List BitTape.Cell → Reader (RelaxedTerminalQueueCm.Result N)
  | [], ledger => .done (.done ledger)
  | p :: ps, ledger => (rootReader c p).bind fun outcome =>
      match outcome with
      | .row word => collectReader c w ps (committed w p word ledger)
      | reply => .done (.halted p ps reply ledger)

theorem collect_eq (c : Mount N) (w : ℕ) (ps : List ℕ) (ledger : List BitTape.Cell) :
    (collectReader c w ps ledger).read = collect c w ps ledger := by
  induction ps generalizing ledger with
  | nil => rfl
  | cons p ps ih =>
    rw [collectReader, read_bind, root_eq, collect]
    funext coins
    unfold thenRead
    cases reached : c.top p coins with
    | none => rfl
    | some answer =>
      obtain ⟨out, rest⟩ := answer
      cases out <;> simp [ih, Reader.read]

private theorem complete {α : Type} (r : Reader α) (coins : List Bool) (fits : r.depth ≤ coins.length) :
    ∃ o tail, r.read coins = some (o, tail) := by
  induction r generalizing coins with
  | done a => exact ⟨a, coins, rfl⟩
  | draw left right ihLeft ihRight =>
    cases coins with
    | nil =>
      change max left.depth right.depth + 1 ≤ 0 at fits
      omega
    | cons bit coins =>
      change max left.depth right.depth + 1 ≤ coins.length + 1 at fits
      have leftFits := (le_max_left _ _).trans (Nat.le_of_succ_le_succ fits)
      have rightFits := (le_max_right _ _).trans (Nat.le_of_succ_le_succ fits)
      cases bit
      · exact ihLeft coins leftFits
      · exact ihRight coins rightFits

def reached (c : Mount N) (requests : List (List ℕ)) (ledger : List BitTape.Cell) :
    Reader (RelaxedTerminalQueueCm.Result N) :=
  collectReader c (AnchorBandBody.codeWidth requests) (AnchorBandBody.keys requests) ledger

def failed (c : Mount N) (requests : List (List ℕ)) (ledger : List BitTape.Cell) :
    Set BitTape.Stream :=
  {w | let r := reached c requests ledger
       ∃ out tail, r.read (List.ofFn (BitZFair.cut r.depth w)) = some (out, tail) ∧
         TerminalExitCm.rejected out = true}

theorem failed_determined (c : Mount N) (requests : List (List ℕ)) (ledger : List BitTape.Cell) :
    BitTape.Fair.Determined (reached c requests ledger).depth (failed c requests ledger) := by
  intro w v agree h
  obtain ⟨out, tail, hit, bad⟩ := h
  have same : BitZFair.cut (reached c requests ledger).depth w =
      BitZFair.cut (reached c requests ledger).depth v := by
    funext i
    exact agree i.val i.isLt
  exact ⟨out, tail, same ▸ hit, bad⟩

theorem failed_measurable (c : Mount N) (requests : List (List ℕ)) (ledger : List BitTape.Cell) :
    MeasurableSet (failed c requests ledger) :=
  (failed_determined c requests ledger).measurable

private theorem deepest {α : Type} (r : Reader α) :
    ∃ bits out, bits.length = r.depth ∧ r.read bits = some (out, []) := by
  induction r with
  | done a => exact ⟨[], a, rfl, rfl⟩
  | draw left right ihLeft ihRight =>
    rcases le_total right.depth left.depth with h | h
    · obtain ⟨bits, out, count, read⟩ := ihLeft
      exact ⟨false :: bits, out, by simp [Reader.depth, max_eq_left h, count], read⟩
    · obtain ⟨bits, out, count, read⟩ := ihRight
      exact ⟨true :: bits, out, by simp [Reader.depth, max_eq_right h, count], read⟩

private theorem drawLength {I Q : Type} {rule : BitTape.Draw.Rule I BitTape.Cell Q}
    {q r : Q} {start done : BitTape.Store I BitTape.Cell} {bits : List Bool} {cost : ℕ}
    (exec : BitTape.Draw.Runs rule q start r done bits cost) : bits.length ≤ cost := by
  induction exec with
  | refl => exact le_rfl
  | single b eq =>
    have used := congrArg (fun x : Q × BitTape.Store I BitTape.Cell × List Bool => x.2.2.length) eq
    unfold BitTape.Draw.step at used
    dsimp only at used
    split at used <;> simp_all
    omega
  | trans _ _ first second =>
    simp only [List.length_append]
    omega
  | mono _ more ih => exact ih.trans more

/-- The physical bound already pays for the maximum number of required
coin cells, so the same budget bounds the finite failure cylinder. -/
theorem depth_le_price {W : ℕ} {c : Mount N} (ready : c.Ready W) (algCost : ℕ)
    (reports : ∀ R, c.field.Active R → RelaxedDescentCm.reportUnit c W *
      LateInternalGatePrices.genus R.child ≤ algCost)
    (requests : List (List ℕ)) (widthFits : AnchorBandBody.codeWidth requests ≤ W)
    (ledger : List BitTape.Cell) :
    (reached c requests ledger).depth ≤ TerminalExitCm.price c W algCost requests := by
  obtain ⟨coins, out, count, hit⟩ := deepest (reached c requests ledger)
  have reachedHit : collect c (AnchorBandBody.codeWidth requests) (AnchorBandBody.keys requests)
      ledger coins = some (out, []) := by
    simpa only [reached, collect_eq] using hit
  obtain ⟨used, eq, ran⟩ := TerminalExitCm.run ready algCost reports requests widthFits ledger reachedHit
  have bound := drawLength ran
  rw [List.append_nil] at eq
  rw [← count, eq]
  exact bound

/-- On every infinite fair stream, the physical terminal phase reaches
the same result and status as its finite reader. -/
theorem stream_exec {W : ℕ} {c : Mount N} (ready : c.Ready W) (algCost : ℕ)
    (reports : ∀ R, c.field.Active R → RelaxedDescentCm.reportUnit c W *
      LateInternalGatePrices.genus R.child ≤ algCost)
    (requests : List (List ℕ)) (widthFits : AnchorBandBody.codeWidth requests ≤ W)
    (ledger : List BitTape.Cell) (w : BitTape.Stream) :
    ∃ used state,
      TerminalExitCm.block.Exec
        (TerminalExitCm.bank (TerminalRequestsCm.input c requests ledger) [] [] [])
        state used (TerminalExitCm.price c W algCost requests) ∧
      BitTape.Draw.Covers w 0 used ∧
      (TerminalExitCm.passed (BitTape.peek state) = false ↔ w ∈ failed c requests ledger) := by
  let r := reached c requests ledger
  let coins := List.ofFn (BitZFair.cut r.depth w)
  obtain ⟨out, tail, hit⟩ := complete r coins (by simp [coins])
  have reachedHit : collect c (AnchorBandBody.codeWidth requests) (AnchorBandBody.keys requests)
      ledger coins = some (out, tail) := by
    simpa only [r, reached, collect_eq] using hit
  obtain ⟨used, used_eq, ran⟩ := TerminalExitCm.run ready algCost reports requests widthFits ledger reachedHit
  have coversCoins : BitTape.Draw.Covers w 0 coins := by
    change BitTape.Draw.Covers w 0 (List.ofFn (BitZFair.cut r.depth w))
    rw [BitTape.Fair.covers_ofFn]
    congr 1
    funext i
    simp [BitTape.Fair.drop]
  have together : BitTape.Draw.Covers w 0 (used ++ tail) := used_eq ▸ coversCoins
  have covers : BitTape.Draw.Covers w 0 used := (BitTape.Draw.covers_append.mp together).1
  refine ⟨used, _, ran, covers, ?_⟩
  rw [TerminalExitCm.passed_eq]
  constructor
  · intro guard
    exact ⟨out, tail, hit, by simpa using guard⟩
  · rintro ⟨result, left, badHit, bad⟩
    have equal := Option.some.inj (hit.symm.trans badHit)
    have same : out = result := congrArg Prod.fst equal
    have rejected : TerminalExitCm.rejected out = true := by
      rw [same]
      exact bad
    simp [rejected]

end RelaxedTerminalReaderCm

#print axioms RelaxedTerminalReaderCm.collect_eq
#print axioms RelaxedTerminalReaderCm.stream_exec
#print axioms RelaxedTerminalReaderCm.failed_measurable
#print axioms RelaxedTerminalReaderCm.depth_le_price
