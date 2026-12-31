module

public import WideDirectCoefficientCm
public import RelaxedDispatchCm
public import TerminalAuxiliaryCm

@[expose] public section

/-! Use the patched dispatcher and the separate-cutoff trial in Brown's
charged recursive stack with a finite mounted itinerary. -/
noncomputable section
namespace WideDirectDescentCm

open BitTape
open BitTape.Public (Field budget)
open BitTape.Private.Source (Ticket Work bill output outTree)
open BitTape.Trial.Auxiliary (runner space exponent work)
open BitTape.ScreenReport (block all_exec)
open BitAuxiliaryNumberSchedule (Frame)
open AuxiliaryExecutedFrame (Mode)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open ReachedAuxiliarySource (inPrimeInterval interval_iff)
open BitXCode (T num)
open BitYCost (Call)
open LateInternalGatePrices (genus)
open RelaxedDispatchCm (Mount)
open RelaxedDispatchCm.Mount (dispatch)
open WideDirectCoefficientCm (Ready read)
local notation "coefficient" => WideDirectCoefficientCm.code
open BitTape.TreeIO (width)
open BitTape.Trial (request)

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {N W : ℕ} {c : Mount N}

private theorem paramsWidth (s : BitYSource.Point.Params N) (y : ℕ)
    (child : BitYSource.Kids.Branch N) :
    width (BitYSource.Point.params {s with y, child}) + width (num s.y) =
      width (BitYSource.Point.params s) + width (num y) := by
  simp only [BitYSource.Point.params, TreeIO.pair_width]
  omega

private theorem requestWidth (ctx : T) (r : BitYSource.Rank.Request N) (y : ℕ)
    (child : BitYSource.Kids.Branch N) :
    width (request ctx {r with params := {r.params with y, child}}) + width (num r.params.y) =
      width (request ctx r) + width (num y) := by
  have same := paramsWidth {r.params with g := .nil} y child
  simp only [request, TreeIO.pair_width]
  dsimp only at same ⊢
  omega

/-- The wider request differs from Brown's serialized frame only at the
rational cutoff. Its live continuation has the same width. -/
private theorem frame_width (ready : Ready c W) {R : Frame} {rows : List Frame} {m : Mode}
    (active : c.field.Active R) (later : c.field.Later rows) (primeSize : m.prime.size ≤ W)
    (positive : 0 < m.prime) :
    width (BitTape.Private.Source.dispatchTree (c.frame R m rows)) ≤ c.span W := by
  have stock := Field.frame_width ready.sized active later primeSize positive
  have rat := Genus.width_num c.rational
  have same := requestWidth (c.field.resume m rows) (c.field.job R m rows)
    c.rational (c.children rows)
  change width (request (c.field.resume m rows) (c.job R m rows)) + _ = _ at same
  unfold Mount.span
  simp only [Mount.frame, Field.frame, Field.raw, Field.alg, Field.cand,
    BitTape.Private.Source.dispatchTree, BitTape.Private.Source.frame,
    BitTape.Private.Source.spec, TreeIO.pair_width] at stock ⊢
  rw [show (c.job R m rows).params.room = (c.field.job R m rows).params.room from rfl]
  omega

private theorem job_ok (ready : Ready c W) {R : Frame} {rows : List Frame} {m : Mode}
    (active : c.field.Active R) (later : c.field.Later rows) (primeSize : m.prime.size ≤ W)
    (positive : 0 < m.prime) :
    BitTape.Trial.Ok coefficient (c.field.resume m rows) (c.job R m rows) (c.span W) := by
  have width := frame_width ready active later primeSize positive
  have span : Field.span W ≤ c.span W := by unfold Mount.span; omega
  have rational : c.rational.size ≤ c.span W := by unfold Mount.span; omega
  have old : (c.field.job R m rows).sized (Field.span W) := by
    have key := (Field.strip_width ready.sized active primeSize positive).1
    have cap := ready.sized.base
    have child := (ready.sized.levels R active).2.2
    have degree := ready.sized.deg
    have coeff := ready.sized.coeff
    have cost := ready.sized.K
    simp only [BitYSource.Rank.Request.sized, Field.job, Field.span]
    exact ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨read ready m rows, ?_, ?_, ready.sized.eligible, le_rfl⟩
  · simp only [Mount.frame, BitTape.Private.Source.dispatchTree, BitTape.Private.Source.frame,
      BitTape.Private.Source.spec, TreeIO.pair_width] at width
    omega
  · exact ⟨old.1.trans span, old.2.1.trans span, rational, old.2.2.2.trans span⟩

def engine : Draw.Block Pair.Port := BitTape.Private.Source.program dispatch (runner coefficient block)

def engineExponent : ℕ := (BitTape.Private.Source.realize dispatch (runner coefficient block)).choose

def reportUnit (c : Mount N) (W : ℕ) : ℕ :=
  (N.size + c.span W + 2) ^ exponent coefficient BitTape.ScreenReport.exponent

def desk (c : Mount N) (W : ℕ) : ℕ :=
  space (exponent coefficient BitTape.ScreenReport.exponent) N (c.span W)

def area (c : Mount N) (W H : ℕ) : ℕ :=
  budget W + 110 + c.span W + output N (desk c W) H + N.size + 1

def fixed (c : Mount N) (W H : ℕ) : ℕ := (area c W H + H + 2) ^ engineExponent

def rawCost (c : Mount N) (W : ℕ) : ℕ :=
  work (exponent coefficient BitTape.ScreenReport.exponent) N (c.span W) +
    reportUnit c W * genus c.rational

def fare (c : Mount N) (W H algCost : ℕ) : ℕ → ℕ
  | 0 => fixed c W H
  | h + 1 => bill (fixed c W H) (rawCost c W) algCost (fare c W H algCost h)
      c.field.raw c.field.alg (Field.cand N) (N.size + 1)

private theorem fixed_le (c : Mount N) (W H algCost h : ℕ) :
    fixed c W H ≤ fare c W H algCost h := by
  cases h with
  | zero => exact le_rfl
  | succ h => exact Nat.le_add_right _ _

private theorem ticket (ready : Ready c W) {R : Frame} {rows : List Frame} {m : Mode}
    (active : c.field.Active R) (later : c.field.Later rows) (primeSize : m.prime.size ≤ W)
    (positive : 0 < m.prime) :
    Ticket (runner coefficient block) (c.field.resume m rows) (c.job R m rows) false
      (TerminalRelaxedTrialCm.trial (c.job R m rows) m c.field.rh c.field.grh)
      (rawCost c W) (reportUnit c W * genus R.child) (desk c W) :=
  TerminalRelaxedTrialCm.ticket all_exec (job_ok ready active later primeSize positive)

private theorem branchWork (ready : Ready c W) (H algCost : ℕ)
    (reportBound : ∀ R, c.field.Active R → reportUnit c W * genus R.child ≤ algCost)
    (h : ℕ) (rows : List Frame) (depth : rows.length ≤ h)
    (ordered : ∀ R rest, rows = R :: rest → c.field.Active R ∧ c.field.Later rest)
    (m : Mode) (primeSize : m.prime.size ≤ W) (positive : 0 < m.prime)
    (key : T) (short : width key ≤ area c W H)
    (dispatchCall : Call dispatch key (BitTape.Private.Source.dispatchTree (c.issue m rows))
      (area c W H)) :
    Work dispatch (runner coefficient block) N (area c W H) (desk c W) (fixed c W H)
      h key (c.descend m rows) (fare c W H algCost h) := by
  have budgetFits : budget W + 110 ≤ area c W H := by unfold area; omega
  have spanFits : c.span W ≤ area c W H := by unfold area; omega
  have oldFits : Field.span W ≤ area c W H := (BitTape.Public.span_budget W).trans (by omega)
  induction h generalizing rows m key with
  | zero =>
    have empty : rows = [] := List.length_eq_zero_iff.mp (by omega)
    subst rows
    rw [Mount.descend]
    exact Work.fail (BitTape.Private.Source.boundary_fail short dispatchCall)
  | succ h ih =>
    cases rows with
    | nil =>
      rw [Mount.descend]
      exact Work.extend (Work.fail (BitTape.Private.Source.boundary_fail short dispatchCall))
        (Nat.zero_le _) (fixed_le _ _ _ _ _)
    | cons R rest =>
      obtain ⟨active, later⟩ := ordered R rest rfl
      have boundary : BitTape.Private.Source.Boundary dispatch key (c.frame R m rest) (area c W H) :=
        ⟨short, (frame_width ready active later primeSize positive).trans spanFits, dispatchCall⟩
      have children : ∀ (q : ℕ) (s : ZMod q), q.Prime → q.size ≤ 3 * N.size + 1 →
          Work dispatch (runner coefficient block) N (area c W H) (desk c W)
            (fixed c W H) h (c.field.child m rest q s) (c.children rest q s) (fare c W H algCost h) := by
        intro q s qPrime qSize
        have fits := qSize.trans ready.childLabels
        have price := Nat.add_le_add_right (Field.next_bound ready.sized fits later) 110
        have next := (c.child_call m rest q s).mono (price.trans budgetFits)
        have short := (Field.child_width ready.sized later primeSize s qPrime.pos qSize).trans oldFits
        unfold Mount.children
        unfold Mount.next at next
        cases live : inPrimeInterval c.field.S.base c.field.S.first.child q <;>
          simp only [live, Bool.false_eq_true, ↓reduceIte] at next ⊢
        · exact Work.extend (Work.fail (BitTape.Private.Source.boundary_fail short next))
            (Nat.zero_le _) (fixed_le _ _ _ _ _)
        · have suffix := BitTape.Public.suffix q rest
          have lim := suffix.length_le.trans (show rest.length ≤ h by simpa using depth)
          have sub := suffix.trans later
          have later' : ∀ R' rest', BitTape.Public.lookup q rest = R' :: rest' →
              c.field.Active R' ∧ c.field.Later rest' := by
            intro R' rest' eq
            rw [eq] at sub
            exact ⟨List.mem_cons_of_mem _ (sub.subset List.mem_cons_self),
              (List.suffix_cons _ _).trans sub⟩
          exact ih _ lim later' (.internal q s) fits qPrime.pos _ short next
      have step := Work.serve (U := fare c W H algCost h)
        (show (c.job R m rest).params.room ≤ N.size + 1 from le_rfl) boundary
        (ticket ready active later primeSize positive) children
      rw [c.descend_cons]
      refine step.extend le_rfl ?_
      exact BitTape.Private.Source.bill_mono le_rfl le_rfl (reportBound R active)
        le_rfl le_rfl le_rfl le_rfl le_rfl

def depth (c : Mount N) : ℕ := c.field.S.tail.length + 1

def price (c : Mount N) (W algCost : ℕ) : ℕ :=
  fare c W (depth c) algCost (depth c) + fixed c W (depth c)

theorem rootWork (ready : Ready c W) (algCost : ℕ)
    (reportBound : ∀ R, c.field.Active R → reportUnit c W * genus R.child ≤ algCost)
    (p : ℕ) (primeSize : p.size ≤ W) :
    Work dispatch (runner coefficient block) N (area c W (depth c)) (desk c W)
      (fixed c W (depth c)) (depth c) (c.field.root p) (c.top p)
      (fare c W (depth c) algCost (depth c)) := by
  have budgetFits : budget W + 110 ≤ area c W (depth c) := by unfold area; omega
  have short : width (c.field.root p) ≤ area c W (depth c) :=
    (Field.root_width ready.sized primeSize).trans ((BitTape.Public.span_budget W).trans (by omega))
  have root := (c.root_call p).mono
    ((Nat.add_le_add_right (Field.root_bound ready.sized primeSize) 110).trans budgetFits)
  unfold Mount.top
  unfold Mount.initial at root
  cases live : inPrimeInterval c.field.S.base c.field.S.first.parent p <;>
    simp only [live, Bool.false_eq_true, ↓reduceIte] at root ⊢
  · exact Work.extend (Work.fail (BitTape.Private.Source.boundary_fail short root))
      (Nat.zero_le _) (fixed_le _ _ _ _ _)
  · have prime := (interval_iff c.field.rh c.field.grh _ _ _).mp live
    refine branchWork ready _ algCost reportBound (depth c) (c.field.S.first :: c.field.S.tail)
      (by simp [depth]) ?_ (.source p) primeSize prime.1.pos _ short root
    intro R rest eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact ⟨List.mem_cons_self, List.suffix_refl _⟩

/-- The actual bounded interpreter follows the separate-cutoff descent
and leaves the unused fair suffix exactly where the reached reader does. -/
theorem run (ready : Ready c W) (algCost : ℕ)
    (reportBound : ∀ R, c.field.Active R → reportUnit c W * genus R.child ≤ algCost)
    (p : ℕ) (primeSize : p.size ≤ W) {bits tail : List Bool} {result : Outcome N Word}
    (hit : c.top p bits = some (result, tail)) :
    ∃ used, bits = used ++ tail ∧ width (outTree result) ≤ area c W (depth c) ∧
      engine.Exec (TreeIO.state (c.field.root p) true)
        (TreeIO.state (outTree result) false) used (price c W algCost) :=
  (BitTape.Private.Source.realize dispatch (runner coefficient block)).choose_spec
    (by unfold area; omega) (by unfold area; omega) (rootWork ready algCost reportBound p primeSize) hit

end WideDirectDescentCm

#print axioms WideDirectDescentCm.run
