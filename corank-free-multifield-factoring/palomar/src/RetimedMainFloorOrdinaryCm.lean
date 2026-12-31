module

public import RetimedMainFloorOverrideCm
public import MainTerminalPortCm
public import BitTapePrivateSourceEngine
import all BitTapePrivateSourceEngine

public section

/-! The Lane 3 ordinary floor parameters in Brown's physical request:
a widened box, separate rational width, the algebraic floor, zero child
room, and the same finite quota in all three counters. -/
noncomputable section
namespace RetimedMainFloorOrdinaryCm

open BitTape BitXCode BitYCost
open BitYSource.Rank (Request Job)
open BitYPublic.Floor.Rank (decoded chosen)
open BitTape.Private.Entry (Setting)
open BitTape.Private.Source (Dispatched dispatchTree childRequest Work Done bill)
open BitTape.TreeIO (width)
open BitTape.Trial.Auxiliary (context raised runner exponent work space)
open RetimedMainCallbackCm (Plan)
open RetimedMainFloorOverrideCm (widened search rational mountInput mount_call)
open FairStoppedSuffix (Reader)
open FairCursorLaw (mapped)
open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (ret read_map)
open FifthIncoming (fieldPrimes offsets)
open LateInternalGatePrices (genus)
open BitPrivatePointInput (rawTest)

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {N k q : ℕ}

@[expose] def quota (B : ℚ) (N : ℕ) : ℕ := LatePrivateCutoffs.units (B-1/100000) N

@[expose] def request (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) : Request N :=
  let r := widened (c.later a q s h j) (search N c.floor) (rational N)
  {r with params := {r.params with room := 0, fast := false, live := true}}

@[expose] def resident (a : Setting k N) (h j : ℕ) : T := (a.ctx true h j).right

@[expose] def floorContext (a : Setting k N) (s : ZMod q) (h j : ℕ) : T :=
  context (.internal q s) (resident a h j)

@[expose] def key (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) : T :=
  .pair (.pair .nil .nil) (.pair
    (mountInput (floorContext a s h j) (c.later a q s h j) (search N c.floor) (rational N))
    (num (quota c.floor N)))

@[expose] def issued (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) : Dispatched N :=
  let Q := quota c.floor N
  .frame (floorContext a s h j) (request c a s h j) Q Q Q

private def exactBody : T :=
  let req := T.arg
  let p := req.snd.snd.snd
  let flags := (T.literal (num 0)).mk ((T.literal (.bit false)).mk
    ((T.literal (.bit true)).mk p.snd.snd.snd.snd.snd.snd.snd.snd))
  let exact := p.fst.mk (p.snd.fst.mk (p.snd.snd.fst.mk
    (p.snd.snd.snd.fst.mk (p.snd.snd.snd.snd.fst.mk flags))))
  let next := req.fst.mk (req.snd.fst.mk (req.snd.snd.fst.mk exact))
  let q := T.outer.fst.snd.snd
  let counters := q.mk (q.mk (q.mk (.literal (num 0))))
  next.mk counters

private def body : T :=
  let input := T.arg
  let mounted := T.app (.literal RetimedMainFloorOverrideCm.mount) input.snd.fst
  .branch input.fst.fst (.app (.lam exactBody) mounted.fst) (.literal .nil)

def dispatch := T.pair body .nil

theorem root_call (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) :
    Call dispatch (key c a s h j) (dispatchTree (issued c a s h j)) 530 := by
  apply Call.body
  let ρ := BitTape.TreeIO.frame body (key c a s h j) .nil
  have x : Within .arg ρ (key c a s h j) 2 := .arg
  have run := (mount_call (floorContext a s h j) (c.later a q s h j) (search N c.floor) (rational N)).run
    Within.literal x.right.left
  let r := widened (c.later a q s h j) (search N c.floor) (rational N)
  let env := TreeIO.frame exactBody (BitTape.Trial.request (floorContext a s h j) r) ρ
  have req : Within .arg env (BitTape.Trial.request (floorContext a s h j) r) 2 := .arg
  have old : Within .outer env ρ 3 := .outer
  have p := req.right.right.right
  have flags := (Within.literal (y:=num 0)).mk ((Within.literal (y:=T.bit false)).mk
    ((Within.literal (y:=T.bit true)).mk p.right.right.right.right.right.right.right.right))
  have exact := p.left.mk (p.right.left.mk (p.right.right.left.mk
    (p.right.right.right.left.mk (p.right.right.right.right.left.mk flags))))
  have updated := req.left.mk (req.right.left.mk (req.right.right.left.mk exact))
  have quota := old.left.right.right
  have counts := quota.mk (quota.mk (quota.mk (Within.literal (y:=num 0))))
  have applied := Within.app Within.lam run.left (updated.mk counts)
  exact (x.left.left.no applied).mono (by omega)

theorem stop_call (a : Setting k N) (s : ZMod q) (h j p : ℕ) (t : ZMod p) :
    Call dispatch (childRequest (floorContext a s h j) p t) .nil 20 := by
  apply Call.body
  let ρ := BitTape.TreeIO.frame body (childRequest (floorContext a s h j) p t) .nil
  have x : Within .arg ρ (childRequest (floorContext a s h j) p t) 2 := .arg
  exact (x.left.left.yes Within.literal).mono (by decide)

@[expose] def reader (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) :
    Reader (FifthRecursiveSourceTransaction.Result N Unit) :=
  let r := request c a s h j
  Wave3GTerminalTrial.trial a.rh a.grh q r.s.M r.s.V r.s.Q r.s.r r.params.y
    r.params.Y s r.F r.params.bad 0 (fun _ => .done .failed)

theorem reader_eq (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ)
    (qpos : 0 < q) (hq : a.s.Q ∈ fieldPrimes (request c a s h j).s.M)
    (hr : a.s.r ∈ offsets (request c a s h j).s.M)
    (box : 16 ≤ (request c a s h j).s.M * (request c a s h j).s.V) :
    (reader c a s h j).read =
      TerminalRelaxedTrialCm.once (request c a s h j) (.internal q s) a.rh a.grh := by
  let r := request c a s h j
  change (Wave3GTerminalTrial.trial a.rh a.grh q r.s.M r.s.V r.s.Q r.s.r r.params.y
    r.params.Y s r.F r.params.bad 0 (fun _ => .done .failed)).read =
      TerminalRelaxedTrialCm.once r (.internal q s) a.rh a.grh
  have hQ : r.s.Q ∈ fieldPrimes r.s.M := hq
  have hR : r.s.r ∈ offsets r.s.M := hr
  rw [Wave3GTerminalTrial.trial_read a.rh a.grh (V:=r.s.V) r.params.y r.params.Y s r.F r.params.bad
      0 (fun _ => .done .failed) qpos hQ hR box]
  rw [TerminalRelaxedTrialCm.once_eq (r:=r) (m:=.internal q s) rfl rfl rfl rfl]
  congr 1
  funext i coins
  let decode := PhysicalStripRank.decode q r.s.M r.s.V r.s.Q r.s.r s.val i
  have decodedPoint : (decoded (r.job i).p).1 = decode :=
    BitPrivateStripDecodePrice.decode_value q r.s.M r.s.V r.s.Q r.s.r s.val i
  change (match decode with
    | none => ret _
    | some v => BitAuxiliaryTrialCursor.point a.rh a.grh N q r.params.y r.params.Y
      (AuxiliaryExecutedArguments.rational 1 r.s.Q r.s.r v)
      (AuxiliaryExecutedArguments.algebraic q r.F v) v (fun alg =>
        BitAuxiliaryTrialCursor.children (fun _ => ret .failed) 0
          (ordered r.params.Y r.params.bad alg.factors))) coins = _
  cases found : decode with
  | none =>
    rw [BitTape.Trial.got, decodedPoint, found]
    rfl
  | some v =>
    have point : (r.job i).v = v := by
      unfold Job.v chosen
      rw [decodedPoint, found]
      rfl
    rw [BitTape.Trial.got, decodedPoint, found, point]
    cases raw : rawTest v
    · simp only [Option.isSome_some, Bool.true_and, Bool.false_eq_true, ite_false]
      unfold BitAuxiliaryTrialCursor.point BitPrivatePointInput.run
      rw [raw]
      rfl
    · simp only [Option.isSome_some, Bool.true_and, ite_true]
      rfl

@[expose] def restored (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) :=
  mapped (reader c a s h j) (raised (.internal q s))

@[expose] def completed (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) : Reader (Outcome N Word) :=
  let n := quota c.floor N
  mapped (ReachedFloorCounterDraft.drive (restored c a s h j) n n n) Prod.snd

theorem completed_eq (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) :
    (completed c a s h j).read = BitYSource.Frame.run (restored c a s h j).read
      (quota c.floor N) (quota c.floor N) (quota c.floor N) := by
  rw [completed, read_map, ←BitPrivateFrameInput.drive_eq]
  rfl

@[expose] def localRunner (entry : T) := runner entry ScreenReport.block
def engine (entry : T) := BitTape.Private.Source.program dispatch (localRunner entry)

def fixed (entry : T) (W : ℕ) :=
  (W+1+2)^(BitTape.Private.Source.realize dispatch (localRunner entry)).choose

@[expose] def unit (entry : T) (N U : ℕ) := (N.size+U+2)^exponent entry ScreenReport.exponent

@[expose] def trialSpace (entry : T) (N U : ℕ) := space (exponent entry ScreenReport.exponent) N U

@[expose] def rawFare (entry : T) (N U y : ℕ) :=
  work (exponent entry ScreenReport.exponent) N U + unit entry N U * genus y

@[expose] def reportFare (entry : T) (N U Y : ℕ) :=
  unit entry N U * genus Y

def price (entry : T) (N U W y Y : ℕ) (B : ℚ) :=
  let b := quota B N
  bill (fixed entry W) (rawFare entry N U y) (reportFare entry N U Y) (fixed entry W) b b b 0

/-- The literal ordinary padded-rank reader, restored field atom, and
three equal printed retry counters execute on one unread fair suffix. -/
theorem run (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ)
    (qpos : 0 < q) (hq : a.s.Q ∈ fieldPrimes (request c a s h j).s.M)
    (hr : a.s.r ∈ offsets (request c a s h j).s.M)
    (box : 16 ≤ (request c a s h j).s.M * (request c a s h j).s.V)
    {entry : T} {U W : ℕ}
    (ok : BitTape.Trial.Ok entry (floorContext a s h j) (request c a s h j) U)
    (size : N.size+1 ≤ W) (stack : BitTape.Private.Source.output N (trialSpace entry N U) 1 ≤ W)
    (rootWide : width (key c a s h j) ≤ W) (frameWide : width (dispatchTree (issued c a s h j)) ≤ W)
    (childWide : ∀ (p : ℕ) (t : ZMod p), p.Prime → p.size ≤ 3*N.size+1 →
      width (childRequest (floorContext a s h j) p t) ≤ W) (dispatchWide : 530 ≤ W) :
    let r := request c a s h j
    Done (engine entry) N W (key c a s h j) (completed c a s h j).read
      (price entry N U W r.params.y r.params.Y c.floor + fixed entry W) := by
  intro r
  have root : BitTape.Private.Source.Boundary dispatch (key c a s h j) (issued c a s h j) W :=
    ⟨rootWide, frameWide, (root_call c a s h j).mono dispatchWide⟩
  have next (p : ℕ) (t : ZMod p) (prime : p.Prime) (small : p.size ≤ 3*N.size+1) :
      Work dispatch (localRunner entry) N W (trialSpace entry N U) (fixed entry W) 0
        (childRequest (floorContext a s h j) p t) (ret .failed) (fixed entry W) :=
    .fail (BitTape.Private.Source.boundary_fail (childWide p t prime small)
      ((stop_call a s h j p t).mono (by omega)))
  have exactReader : (restored c a s h j).read =
      TerminalRelaxedTrialCm.trial r (.internal q s) a.rh a.grh := by
    rw [restored, read_map, reader_eq c a s h j qpos hq hr box]
    rfl
  have ticket : BitTape.Private.Source.Ticket (localRunner entry) (floorContext a s h j) r false
      (restored c a s h j).read (rawFare entry N U r.params.y) (reportFare entry N U r.params.Y)
      (trialSpace entry N U) := by
    rw [exactReader]
    intro w t z hit
    exact TerminalRelaxedTrialCm.ticket (rh:=a.rh) (grh:=a.grh) (m:=.internal q s)
      ScreenReport.all_exec ok hit
  have work : Work dispatch (localRunner entry) N W (trialSpace entry N U) (fixed entry W) 1
      (key c a s h j) (BitYSource.Frame.run (restored c a s h j).read
        (quota c.floor N) (quota c.floor N) (quota c.floor N))
      (price entry N U W r.params.y r.params.Y c.floor) :=
    Work.serve (h:=0) ok.2.2.2.2 root ticket next
  rw [completed_eq]
  intro bits tail result seen
  exact (BitTape.Private.Source.realize dispatch (localRunner entry)).choose_spec size stack work seen

end RetimedMainFloorOrdinaryCm

#print axioms RetimedMainFloorOrdinaryCm.reader_eq
#print axioms RetimedMainFloorOrdinaryCm.run
