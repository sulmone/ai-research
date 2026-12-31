module

public import BitTapeSharpSources
import all BitTapeSharpSources

@[expose] public section

/-! A physical single-field auxiliary descent for a caller's mounted schedule. -/
noncomputable section
namespace TerminalAuxiliaryCm

open BitTape
open BitTape.Public (Field budget coefficient)
open BitTape.Private.Source (Ticket Work bill output outTree)
open BitTape.Trial.Auxiliary (runner trial space exponent work)
open BitTape.ScreenReport (block all_exec)
open BitAuxiliaryNumberSchedule (Frame)
open AuxiliaryExecutedFrame (Mode)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (ret)
open ReachedAuxiliarySource (inPrimeInterval interval_iff)
open BitXCode (T)
open BitYCost (Call)
open LateInternalGatePrices (genus)

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

variable {N W : ℕ} {f : Field N}

/-- Physical data and coefficient lookup for the selected field and its mounted schedule. -/
structure Ready (f : Field N) (W : ℕ) : Prop where
  sized : f.Bound W
  childLabels : 3 * N.size + 1 ≤ W
  read : ∀ m rows, Call coefficient (f.resume m rows) f.code (Field.span W)

def engineExponent : ℕ :=
  (BitTape.Private.Source.realize Field.dispatch (runner coefficient block)).choose

def reportUnit (N W : ℕ) : ℕ :=
  (N.size + Field.span W + 2) ^ exponent coefficient BitTape.ScreenReport.exponent

def desk (N W : ℕ) : ℕ :=
  space (exponent coefficient BitTape.ScreenReport.exponent) N (Field.span W)

def area (N W H : ℕ) : ℕ :=
  budget W + output N (desk N W) H + N.size + 1

def fixed (N W H : ℕ) : ℕ := (area N W H + H + 2) ^ engineExponent

def rawCost (f : Field N) (W : ℕ) : ℕ :=
  work (exponent coefficient BitTape.ScreenReport.exponent) N (Field.span W) +
    reportUnit N W * genus f.S.base

def fare (f : Field N) (W H algCost : ℕ) : ℕ → ℕ
  | 0 => fixed N W H
  | h + 1 => bill (fixed N W H) (rawCost f W) algCost (fare f W H algCost h)
      f.raw f.alg (Field.cand N) (N.size + 1)

private theorem fixed_le (f : Field N) (W H algCost h : ℕ) :
    fixed N W H ≤ fare f W H algCost h := by
  cases h with
  | zero => exact le_rfl
  | succ h => exact Nat.le_add_right _ _

/-- Price Brown's actual rank/screen block using the supplied cutoffs for both reports. -/
private theorem ticket (ready : Ready f W) {R : Frame} {rows : List Frame} {m : Mode}
    (active : f.Active R) (later : f.Later rows) (primeSize : m.prime.size ≤ W)
    (positive : 0 < m.prime) :
    Ticket (runner coefficient block) (f.resume m rows) (f.job R m rows) false
      (trial (f.job R m rows) m f.rh f.grh) (rawCost f W)
      (reportUnit N W * genus R.child) (desk N W) := by
  intro bits tail out hit
  obtain ⟨plan, used, rest, split, finish, labels, width, exec⟩ :=
    BitTape.Trial.Auxiliary.run all_exec (f.fits R m rows (ready.sized.big R active))
      (Field.job_ok ready.sized active later primeSize positive (ready.read m rows)) hit
  refine ⟨plan, used, rest, split, finish, labels, width, exec.mono ?_⟩
  change work _ _ _ + (reportUnit N W * genus f.S.base +
    BitYSource.Frame.expense (reportUnit N W * genus R.child) 0 (some (out, tail))) ≤ _
  rw [← Nat.add_assoc]
  exact le_rfl

/-- Build the stack work certificate with a common algebraic-screen ceiling. -/
private theorem branchWork (ready : Ready f W) (H algCost : ℕ)
    (reportBound : ∀ R, f.Active R → reportUnit N W * genus R.child ≤ algCost)
    (h : ℕ) (rows : List Frame) (depth : rows.length ≤ h)
    (ordered : ∀ R rest, rows = R :: rest → f.Active R ∧ f.Later rest)
    (m : Mode) (primeSize : m.prime.size ≤ W) (positive : 0 < m.prime)
    (key : T) (short : TreeIO.width key ≤ area N W H)
    (dispatch : Call Field.dispatch key (BitTape.Private.Source.dispatchTree (f.issue m rows))
      (area N W H)) :
    Work Field.dispatch (runner coefficient block) N (area N W H) (desk N W) (fixed N W H)
      h key (f.branch m rows) (fare f W H algCost h) := by
  have budgetFits : budget W ≤ area N W H := by unfold area; omega
  induction h generalizing rows m key with
  | zero =>
    have empty : rows = [] := List.length_eq_zero_iff.mp (by omega)
    subst rows
    exact Work.fail (BitTape.Private.Source.boundary_fail short dispatch)
  | succ h ih =>
    cases rows with
    | nil =>
      exact Work.extend (Work.fail (BitTape.Private.Source.boundary_fail short dispatch))
        (Nat.zero_le _) (fixed_le _ _ _ _ _)
    | cons R rest =>
      obtain ⟨active, later⟩ := ordered R rest rfl
      have span : Field.span W ≤ area N W H :=
        (BitTape.Public.span_budget W).trans budgetFits
      have boundary : BitTape.Private.Source.Boundary Field.dispatch key (f.frame R m rest)
          (area N W H) :=
        ⟨short, (Field.frame_width ready.sized active later primeSize positive).trans span, dispatch⟩
      have children : ∀ (q : ℕ) (s : ZMod q), q.Prime → q.size ≤ 3 * N.size + 1 →
          Work Field.dispatch (runner coefficient block) N (area N W H) (desk N W)
            (fixed N W H) h (f.child m rest q s) (f.below rest q s) (fare f W H algCost h) := by
        intro q s qPrime qSize
        have fits := qSize.trans ready.childLabels
        have child := (f.child_call m rest q s).mono
          ((Field.next_bound ready.sized fits later).trans budgetFits)
        have short := (Field.child_width ready.sized later primeSize s qPrime.pos qSize).trans span
        rw [Field.lower]
        unfold Field.next at child
        cases live : inPrimeInterval f.S.base f.S.first.child q <;> rw [live] at child
        · exact Work.extend (Work.fail (BitTape.Private.Source.boundary_fail short child))
            (Nat.zero_le _) (fixed_le _ _ _ _ _)
        · have suffix := BitTape.Public.suffix q rest
          have lim := suffix.length_le.trans (show rest.length ≤ h by simpa using depth)
          have sub := suffix.trans later
          have next : ∀ R' rest', BitTape.Public.lookup q rest = R' :: rest' →
              f.Active R' ∧ f.Later rest' := by
            intro R' rest' eq
            rw [eq] at sub
            exact ⟨List.mem_cons_of_mem _ (sub.subset List.mem_cons_self),
              (List.suffix_cons _ _).trans sub⟩
          exact ih _ lim next (.internal q s) fits qPrime.pos _ short child
      have step := Work.serve (U := fare f W H algCost h)
        (show (f.job R m rest).params.room ≤ N.size + 1 from le_rfl) boundary
        (ticket ready active later primeSize positive) children
      change Work _ _ _ _ _ _ _ _ (f.step R m rest) _
      rw [Field.step_eq]
      refine step.extend le_rfl ?_
      exact BitTape.Private.Source.bill_mono le_rfl le_rfl (reportBound R active)
        le_rfl le_rfl le_rfl le_rfl le_rfl

def depth (f : Field N) : ℕ := f.S.tail.length + 1

def price (f : Field N) (W algCost : ℕ) : ℕ :=
  fare f W (depth f) algCost (depth f) + fixed N W (depth f)

private theorem rootWork (ready : Ready f W) (algCost : ℕ)
    (reportBound : ∀ R, f.Active R → reportUnit N W * genus R.child ≤ algCost)
    (p : ℕ) (primeSize : p.size ≤ W) :
    Work Field.dispatch (runner coefficient block) N (area N W (depth f)) (desk N W)
      (fixed N W (depth f)) (depth f) (f.root p) (f.top p)
      (fare f W (depth f) algCost (depth f)) := by
  have budgetFits : budget W ≤ area N W (depth f) := by unfold area; omega
  have short := (Field.root_width ready.sized primeSize).trans
    ((BitTape.Public.span_budget W).trans budgetFits)
  have dispatch := (f.root_call p).mono
    ((Field.root_bound ready.sized primeSize).trans budgetFits)
  rw [Field.upper]
  unfold Field.initial at dispatch
  cases live : inPrimeInterval f.S.base f.S.first.parent p <;> rw [live] at dispatch
  · exact Work.extend (Work.fail (BitTape.Private.Source.boundary_fail short dispatch))
      (Nat.zero_le _) (fixed_le _ _ _ _ _)
  · have prime := (interval_iff f.rh f.grh _ _ _).mp live
    refine branchWork ready _ algCost reportBound (depth f) (f.S.first :: f.S.tail)
      (by simp [depth]) ?_ (.source p) primeSize prime.1.pos _ short dispatch
    intro R rest eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact ⟨List.mem_cons_self, List.suffix_refl _⟩

/-- The production interpreter reads exactly the consumed prefix of the mounted
single-field descent and returns Brown's checked outcome on its physical tape. -/
theorem run (ready : Ready f W) (algCost : ℕ)
    (reportBound : ∀ R, f.Active R → reportUnit N W * genus R.child ≤ algCost)
    (p : ℕ) (primeSize : p.size ≤ W) {bits tail : List Bool} {result : Outcome N Word}
    (hit : f.top p bits = some (result, tail)) :
    ∃ used, bits = used ++ tail ∧ TreeIO.width (outTree result) ≤ area N W (depth f) ∧
      BitTape.Sharp.auxiliary.Exec (TreeIO.state (f.root p) true)
        (TreeIO.state (outTree result) false) used (price f W algCost) := by
  exact (BitTape.Private.Source.realize Field.dispatch (runner coefficient block)).choose_spec
    (by unfold area; omega) (by unfold area; omega) (rootWork ready algCost reportBound p primeSize) hit

open BitTape.Public (Resident)

/-- Select a resident polynomial that keeps its original coefficients and auxiliary
sampling setup when the caller changes the mounted descent schedule. -/
def mounted {k : ℕ} [NeZero N] {l : BitTape.Probe.Cache.Load k N}
    {x : l.D.Probes} {u : List Bool} (r : Resident l x u)
    (i : Fin (BitPublicPivotCursor.draws l.D).length) (geometry : Resident.Geometry l i)
    (S : BitAuxiliaryNumberSchedule.Schedule) : Field N :=
  { r.field i geometry with S := S }

/-- The checked coefficient loader accepts the modified schedule in every frame context. -/
theorem mounted_ready {k : ℕ} [NeZero N] {l : BitTape.Probe.Cache.Load k N}
    {x : l.D.Probes} {u : List Bool} (r : Resident l x u)
    (i : Fin (BitPublicPivotCursor.draws l.D).length) (geometry : Resident.Geometry l i)
    (S : BitAuxiliaryNumberSchedule.Schedule) (sized : (mounted r i geometry S).Bound W)
    (childLabels : 3 * N.size + 1 ≤ W) (room : BitTape.Public.formTime k N + 10 ≤ Field.span W) :
    Ready (mounted r i geometry S) W := by
  refine ⟨sized, childLabels, ?_⟩
  intro m rows
  exact (BitTape.Public.coefficient_call (r.readForm i) m _ _ rows).mono room

end TerminalAuxiliaryCm

#print axioms TerminalAuxiliaryCm.run
#print axioms TerminalAuxiliaryCm.mounted_ready
