/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandRationalCarrierCm
public import BandCensusNumeralsCm
public import ExpandedRadixRecoveryCm
public import BitTapePackWire
public import AddressGroupAmplificationCm
public import Batteries.Tactic.OpenPrivate
import all BitTapePackWire

public section

/-! Walk the padded index interval of one fixed physical strip. Each retained
frame stores its exact rank beside the rational carrier. The archive is on
its own tape, so an evaluator lap never copies the accumulated archive. -/
noncomputable section
namespace NarrowCarrierRankWalkCm

open BitTape BitXCode BitYCost BitTape.Packing BitTape.Packing.Wire
open BitTape.TreeIO (state tape width frame)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open Filter BitYBackend

set_option maxRecDepth 29000
set_option maxHeartbeats 5200000

@[expose] def header (request : T) (i fuel slots : ℕ) : T :=
  .pair (num i) (.pair (num fuel) (.pair (num slots) request))

@[expose] def reply : Option (T × T) → T
  | none => .nil
  | some (a, b) => .pair a b

@[expose] def kept (i : ℕ) (answer : Option (T × T)) (slots : ℕ) : Option T :=
  if slots = 0 then none else answer.map (fun v => .pair (num i) (.pair v.1 v.2))

@[expose] def remaining (answer : Option (T × T)) (slots : ℕ) : ℕ :=
  if answer.isSome then slots - 1 else slots

@[expose] def packet (request : T) (i fuel slots : ℕ) (answer : Option (T × T)) : T :=
  .pair (header request (i+1) fuel (remaining answer slots))
    ((kept i answer slots).getD .nil)

private def openRankBody : T :=
  (T.arg.fst.mk T.arg.snd.snd.snd).mk (.literal (.bit true))

def openRank : T := .pair openRankBody .nil

private def packetCode (cap payload : T) : T :=
  let old := T.arg.snd
  let next := T.app succCode old.fst
  let fuel := T.app predCode old.snd.fst
  (next.mk (fuel.mk (cap.mk old.snd.snd.snd))).mk payload

private def rejectCode : T := packetCode T.arg.snd.snd.snd.fst (.literal .nil)
private def acceptCode : T := packetCode (T.app predCode T.arg.snd.snd.snd.fst)
  (T.arg.snd.fst.mk T.arg.fst)

private def closeRankBody : T :=
  (T.branch T.arg.fst rejectCode (T.branch T.arg.snd.snd.snd.fst rejectCode acceptCode)).mk
    (.literal (.bit true))

def closeRank : T := .pair closeRankBody .nil

theorem open_called (request : T) (i fuel slots : ℕ) :
    Call openRank (header request i fuel slots) (.pair (.pair (num i) request) (.bit true)) 24 := by
  apply Call.body
  exact ((Within.arg.left.mk Within.arg.right.right.right).mk Within.literal).mono (by decide)

@[expose] def visits (i fuel slots : ℕ) := 80*(i.size+(fuel+1).size+slots.size+1)

theorem close_called (request : T) (i fuel slots : ℕ) (answer : Option (T × T)) :
    Call closeRank (.pair (reply answer) (header request i (fuel+1) slots))
      (.pair (packet request i fuel slots answer) (.bit true)) (visits i fuel slots) := by
  apply Call.body
  let env := frame closeRankBody (.pair (reply answer) (header request i (fuel+1) slots)) .nil
  have x : Within .arg env (.pair (reply answer) (header request i (fuel+1) slots)) 2 := .arg
  have next := BitYPre.succ_apply x.right.left
  have down := BitYSource.Frame.pred_run x.right.right.left
  have req := x.right.right.right.right
  have cap := x.right.right.right.left
  have rejected := (next.mk (down.mk (cap.mk req))).mk (Within.literal (y:=T.nil))
  cases answer with
  | none =>
    change Within closeRankBody env (.pair (packet request i fuel slots none) (.bit true)) _
    simp only [packet,remaining,Option.isSome_none,Bool.false_eq_true,ite_false,kept]
    have path := x.left.no (b:=T.branch T.arg.snd.snd.snd.fst rejectCode acceptCode) rejected
    simpa [closeRankBody,rejectCode,packetCode,header]
      using ((path.mk Within.literal (y:=.bit true)).mono (j:=visits i fuel slots) (by
        unfold visits
        omega))
  | some a =>
    obtain ⟨a,b⟩ := a
    have y : Within T.arg.fst env (.pair a b) _ := x.left
    cases slots with
    | zero =>
      rw [num_zero] at cap
      change Within closeRankBody env (.pair (packet request i fuel 0 (some (a,b))) (.bit true)) _
      have path := y.yes (a:=rejectCode) (cap.no (b:=acceptCode) rejected)
      exact (path.mk Within.literal).mono (by
        unfold visits
        omega)
    | succ slots =>
      have fewer := BitYSource.Frame.pred_run cap
      have accepted := (next.mk (down.mk (fewer.mk req))).mk (x.right.left.mk y)
      have path := y.yes (a:=rejectCode) (cap.positive (a:=rejectCode) (by omega) accepted)
      exact (path.mk Within.literal).mono (by
        unfold visits
        omega)

def scanRank (entry : T) (bulk : Bool) :=
  Suspend.step openRank closeRank (BandRationalCarrierCm.block entry bulk)

theorem ranked {N : ℕ} {entry ctx : T} {R : Request N} {field i fuel slots work : ℕ}
    {answer : Option (T × T)} {coins : List Bool}
    (bulk : Bool)
    (run : (BandRationalCarrierCm.block entry bulk).Exec
      (state (Trial.drawn (.pair (num field) ctx) R i) true) (state (reply answer) false) coins work) :
    let req := Trial.request (.pair (num field) ctx) R
    (scanRank entry bulk).Exec
      (state (header req i (fuel+1) slots) true)
      (state (packet req i fuel slots answer) true) coins
      (Suspend.roundFee openRank closeRank (header req i (fuel+1) slots)
        (Trial.drawn (.pair (num field) ctx) R i) (reply answer) (packet req i fuel slots answer)
        true true 24 (visits i fuel slots) work) := by
  exact Suspend.go (open_called _ _ _ _) run (close_called _ _ _ _ _)

theorem accepted_rank {N : ℕ} {entry ctx : T} {R : Request N} {limit field i work : ℕ}
    {coins : List Bool} {report : Report} (bulk : Bool)
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size ≤ BitYSource.Rank.width R.s) (got : Trial.got R i=true)
    (run : BandParentCm.block.Exec (state (BandCandidateCm.splitJobs bulk R (R.job i).v).left true)
      (state (BandCandidateArchiveCm.reply true report) false) coins work) :
    ∃ cost, (BandRationalCarrierCm.block entry bulk).Exec
      (state (Trial.drawn (.pair (num field) ctx) R i) true)
      (state (reply (some (BandCandidateCm.metadata bulk field R i, ScreenReport.output report))) false)
      coins cost := by
  simpa only [reply,BandRationalCarrierCm.carrier,ite_true] using
    BandRationalCarrierCm.reached bulk ready rank got run

/-- Batch charging from the measured raw and retained populations and the
subexponential ordinary-report and controller costs. -/
theorem bit_rate {X : ℕ → Type} {B margin η loss : ℝ}
    {requests addr raw inner retained rationalFee algebraicFee : Cost X}
    (mp : 0 ≤ margin) (saving : η ≤ loss)
    (req : Rate B requests) (groups : Rate 0 addr)
    (rawRate : Rate (B+margin/8) raw) (innerRate : Rate η inner)
    (retainedRate : Rate (B-loss+margin/8) retained)
    (rationalRate : Rate 0 rationalFee) (algebraicRate : Rate 0 algebraicFee) :
    Rate (2*B+margin/4) (fun N x =>
      (addr N x * (requests N x * (raw N x * rationalFee N x))) +
      (addr N x * (requests N x * (inner N x * (retained N x * algebraicFee N x))))) := by
  have outer := groups.left (req.mul (rawRate.right rationalRate))
  have inside := groups.left (req.mul (innerRate.mul (retainedRate.right algebraicRate)))
  exact (outer.widen (by linarith only [mp])).add (inside.widen (by linarith only [mp,saving]))

abbrev Tape := Pair.Port ⊕ (Pair.Port ⊕ Unit)

@[expose] def archive : Tape := .inr (.inr ())
@[expose] def live : Tape := .inl .second

@[expose] def bank (main scratch : Store Pair.Port Cell) (rows : List Cell) : Store Tape Cell
  | .inl p => main p
  | .inr (.inl p) => scratch p
  | .inr (.inr _) => rows

@[expose] def storage (data : T) (running : Bool) (rows : List Cell) : Store Tape Cell :=
  bank (state data running) (fun _ => []) rows

private def mainLink : Link Pair.Port Tape := ExpandedRadixRecoveryCm.injection Sum.inl Sum.inl_injective
private def otherLink : Link Pair.Port Tape := ExpandedRadixRecoveryCm.injection
  (fun i => Sum.inr (Sum.inl i)) (Sum.inr_injective.comp Sum.inl_injective)

private theorem mainDraw {P : Draw.Block Pair.Port} {m f : Store Pair.Port Cell} {coins : List Bool} {n : ℕ}
    (h : P.Exec m f coins n) (s : Store Pair.Port Cell) (rows : List Cell) :
    (mainLink.drawSub P).Exec (bank m s rows) (bank f s rows) coins n :=
  mainLink.drawRun h (fun _ => rfl) (fun _ => rfl) (by
    rintro (i|_) h'
    · cases (h'.symm.trans (mainLink.forward i (.inl i) rfl))
    · rename_i j; cases j <;> rfl)

private theorem mainRun {P : Block Pair.Port} {m f : Store Pair.Port Cell} {n : ℕ}
    (h : P.Exec m f n) (s : Store Pair.Port Cell) (rows : List Cell) :
    (mainLink.subcall P).Exec (bank m s rows) (bank f s rows) n :=
  mainLink.subrun h (fun _ => rfl) (fun _ => rfl) (by
    rintro (i|_) h'
    · cases (h'.symm.trans (mainLink.forward i (.inl i) rfl))
    · rename_i j; cases j <;> rfl)

private theorem otherRun {P : Block Pair.Port} {m f : Store Pair.Port Cell} {n : ℕ}
    (h : P.Exec m f n) (s : Store Pair.Port Cell) (rows : List Cell) :
    (otherLink.subcall P).Exec (bank s m rows) (bank s f rows) n :=
  otherLink.subrun h (fun _ => rfl) (fun _ => rfl) (by
    rintro (_|(i|_)) h'
    · rfl
    · cases (h'.symm.trans (otherLink.forward i (.inr (.inl i)) rfl))
    · rfl)

private def scratchX : Tape := .inr (.inl .x)
private def scratchFlag : Tape := .inr (.inl .second)

private def loadScratch := Block.copy (.inl .x) scratchX (by nofun)
private def armScratchRule (_ : View Tape Cell) (i : Tape) : Cmd Cell :=
  if i = scratchFlag then .push (.bit true) else .stay
private def armScratch := Order.Control.one armScratchRule

private def extractBody : T :=
  let row := T.arg.snd
  row.mk (T.branch row (.literal (.bit false)) (.literal (.bit true)))

private def extract : T := .pair extractBody .nil

private theorem extraction (request : T) (i fuel slots : ℕ) (answer : Option (T×T)) :
    Call extract (packet request i fuel slots answer)
      (.pair ((kept i answer slots).getD .nil) (.bit (kept i answer slots).isSome)) 20 := by
  apply Call.body
  let env := frame extractBody (packet request i fuel slots answer) .nil
  have x : Within .arg env (packet request i fuel slots answer) 2 := .arg
  have y : Within T.arg.snd env ((kept i answer slots).getD .nil) 3 := x.right
  cases answer with
  | none =>
    have h : kept i none slots = none := by simp [kept]
    simp only [h,Option.getD_none] at y ⊢
    exact (y.mk (y.no (b:=T.literal (.bit true)) Within.literal)).mono (by decide)
  | some row =>
    obtain ⟨a,b⟩ := row
    cases slots with
    | zero =>
      simp only [kept,ite_true,Option.getD_none,Option.isSome_none] at y ⊢
      exact (y.mk (y.no (b:=T.literal (.bit true)) Within.literal)).mono (by decide)
    | succ slots =>
      simp only [kept,Nat.succ_ne_zero,ite_false,Option.map_some,Option.getD_some,Option.isSome_some] at y ⊢
      exact (y.mk (y.yes (a:=T.literal (.bit false)) Within.literal)).mono (by decide)

private def catLink : Link Once.Port Tape where
  toSlot | .x => some scratchX | .out => some archive
  fromSlot | .inr (.inl .x) => some .x | .inr (.inr ()) => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_|(i|_)) j h
    · cases h
    · cases i <;> cases h
      rfl
    · cases h
      rfl

private def archiveIf (v : View Tape Cell) : Bool := (v scratchFlag).isSome
private def append := Draw.Block.choose archiveIf (catLink.subcall Cat.block).draw (Block.clear scratchX).draw

private def keepTapes : Tape → Bool
  | .inr (.inl _) => false
  | _ => true

private def restartBody : T :=
  let h := T.arg.fst
  h.mk (T.branch h.snd.fst (.literal (.bit false)) (.literal (.bit true)))
private def restart : T := .pair restartBody .nil

private theorem restart_called (request : T) (i fuel slots : ℕ) (answer : Option (T×T)) :
    Call restart (packet request i fuel slots answer)
      (.pair (header request (i+1) fuel (remaining answer slots)) (.bit (fuel != 0))) 20 := by
  apply Call.body
  let env := frame restartBody (packet request i fuel slots answer) .nil
  have x : Within .arg env (packet request i fuel slots answer) 2 := .arg
  have c : Within T.arg.fst.snd.fst env (num fuel) 5 := x.left.right.left
  cases fuel with
  | zero =>
    rw [num_zero] at c
    exact (x.left.mk (c.no (b:=T.literal (.bit true)) Within.literal)).mono (by decide)
  | succ n =>
    exact (x.left.mk (c.positive (by omega) Within.literal)).mono (by decide)

@[expose] def retainedCells (entry : Option T) (rows : List Cell) : List Cell :=
  (entry.toList.flatMap tape) ++ rows

private theorem saved (main : Store Pair.Port Cell) (row : Option T) (rows : List Cell) :
    ∃ price, append.Exec (bank main (state (row.getD .nil) row.isSome) rows)
      (bank main (state .nil row.isSome |> fun s i => if i = .x then [] else s i)
        (retainedCells row rows)) [] price ∧ price ≤ 2*width (row.getD .nil)+4 := by
  cases row with
  | none =>
    let m := bank main (state .nil false) rows
    let s := bank main (fun i => if i = .x then [] else state .nil false i) rows
    have clear : (Block.clear scratchX).Exec m s ((tape .nil).length+2) :=
      Block.clear_exec _ rfl rfl (by
        rintro (_|(i|_)) h
        · rfl
        · cases i <;> first | rfl | exact (h rfl).elim
        · rfl)
    refine ⟨_, Draw.Block.choose_no (P:=(catLink.subcall Cat.block).draw) (show archiveIf (peek m)=false from rfl) clear.draw, ?_⟩
    simp only [Option.getD_none, TreeIO.tape_len]
    omega
  | some row =>
    let m := bank main (state row true) rows
    let s := bank main (fun i => if i = .x then [] else state .nil true i) (tape row++rows)
    have joined : (catLink.subcall Cat.block).Exec m s (2*(tape row).length+2) :=
      catLink.subrun (Cat.exec (tape row) rows)
        (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
        (by
          rintro (_|(i|_)) h
          · rfl
          · cases i <;> first | rfl | cases h
          · cases h)
    have moved := Draw.Block.choose_yes (D:=(Block.clear scratchX).draw)
      (show archiveIf (peek m)=true from rfl) joined.draw
    refine ⟨2*(tape row).length+4, ?_, by simp⟩
    simpa [append, m, s, retainedCells, Nat.add_assoc] using moved

def lap (entry : T) (bulk : Bool) : Draw.Block Tape :=
  (mainLink.drawSub (scanRank entry bulk)).seq
    ((loadScratch.seq armScratch).draw.seq
      ((otherLink.subcall (TreeIO.body extract)).draw.seq
        (append.seq ((Sweep.program keepTapes).draw.seq (mainLink.subcall (TreeIO.body restart)).draw))))

def loop (entry : T) (bulk : Bool) : Draw.Block Tape := (lap entry bulk).again live

def lapBound (request : T) (i fuel cap work : ℕ) (answer : Option (T×T)) :=
  work + (3*width (packet request i fuel cap answer)+4) +
    TreeIO.bill extract (packet request i fuel cap answer) ((kept i answer cap).getD .nil)
      (kept i answer cap).isSome 20 +
    2*width ((kept i answer cap).getD .nil)+4 +
    TreeIO.bill restart (packet request i fuel cap answer) (header request (i+1) fuel (remaining answer cap))
      (fuel != 0) 20 + 12

theorem lap_exec {entry request : T} {bulk : Bool} {i fuel cap work : ℕ} {answer : Option (T×T)}
    {coins : List Bool} (rows : List Cell)
    (h : (scanRank entry bulk).Exec (state (header request i (fuel+1) cap) true)
      (state (packet request i fuel cap answer) true) coins work) :
    ∃ total, (lap entry bulk).Exec (storage (header request i (fuel+1) cap) true rows)
      (storage (header request (i+1) fuel (remaining answer cap)) (fuel != 0)
        (retainedCells (kept i answer cap) rows)) coins total ∧
    total ≤ lapBound request i fuel cap work answer := by
  let p := packet request i fuel cap answer
  let row := kept i answer cap
  let out := retainedCells row rows
  let scratch : Store Pair.Port Cell := fun i => if i = .x then tape p else []
  have opened := mainDraw h (fun _ => []) rows
  have copied : loadScratch.Exec (storage p true rows)
      (bank (state p true) scratch rows) (3*(tape p).length+4) :=
    Block.copy_exec _ _ (by nofun) rfl rfl rfl (by
      rintro (_|(i|_)) h'
      · rfl
      · cases i <;> first | rfl | exact (h' rfl).elim
      · rfl)
  have armed : armScratch.Exec (bank (state p true) scratch rows)
      (bank (state p true) (state p true) rows) 1 := by
    apply Order.Control.exec
    rintro (_|(i|_))
    · rfl
    · cases i <;> rfl
    · rfl
  have split := otherRun (TreeIO.one (extraction request i fuel cap answer)) (state p true) rows
  obtain ⟨price, appended, capPrice⟩ := saved (state p true) row rows
  let intermediate := bank (state p true) (fun i => if i = .x then [] else state .nil row.isSome i) out
  have wiped := Sweep.exec keepTapes intermediate 1 (by
    rintro (_|(i|_)) no
    · cases no
    · change (if i = Pair.Port.x then ([] : List Cell) else state .nil row.isSome i).length ≤ 1
      cases i <;> cases row.isSome <;> decide
    · cases no)
  have keptStates : Sweep.retain keepTapes intermediate = storage p true out := by
    funext i
    rcases i with (_|(_|_)) <;> rfl
  rw [keptStates] at wiped
  have again := mainRun (TreeIO.one (restart_called request i fuel cap answer)) (fun _ => []) out
  have whole := opened.seq ((copied.seq armed).draw.seq
    (split.draw.seq (appended.seq (wiped.draw.seq again.draw))))
  simp only [List.append_nil] at whole
  refine ⟨_, whole, ?_⟩
  simp only [TreeIO.tape_len,lapBound]
  dsimp only [p,row] at *
  omega

inductive Trace (entry request : T) (bulk : Bool) :
    ℕ → ℕ → ℕ → List Cell → List Cell → List Bool → ℕ → Prop
  | done (i cap : ℕ) (rows : List Cell) : Trace entry request bulk i 0 cap rows rows [] 0
  | step {i fuel cap work price later : ℕ} {answer : Option (T × T)}
      {rows out : List Cell} {coins tail : List Bool}
      (screen : (scanRank entry bulk).Exec (state (header request i (fuel+1) cap) true)
        (state (packet request i fuel cap answer) true) coins work)
      (paid : lapBound request i fuel cap work answer ≤ price)
      (next : Trace entry request bulk (i+1) fuel (remaining answer cap)
        (retainedCells (kept i answer cap) rows) out tail later) :
      Trace entry request bulk i (fuel+1) cap rows out (coins++tail) (price+2+later)

theorem reached {entry request : T} {bulk : Bool} {i fuel cap cost : ℕ}
    {rows out : List Cell} {coins : List Bool} (h : Trace entry request bulk i fuel cap rows out coins cost) :
    ∃ spare, (loop entry bulk).Exec (storage (header request i fuel cap) (fuel != 0) rows)
      (storage (header request (i+fuel) 0 spare) false out) coins (cost+1) := by
  have go : ∃ spare, (lap entry bulk).Travel live (storage (header request i fuel cap) (fuel != 0) rows)
      (storage (header request (i+fuel) 0 spare) false out) coins cost := by
    induction h with
    | done i cap rows => exact ⟨cap,Draw.Runs.refl _ _⟩
    | @step i fuel cap work price later answer rows out coins tail screen paid _ ih =>
      obtain ⟨step,exec,bound⟩ := lap_exec rows screen
      have nonempty : storage (header request i (fuel+1) cap) true rows live ≠ [] := by nofun
      obtain ⟨spare,rest⟩ := ih
      have path := ((exec.mono (bound.trans paid)).travel (i:=live) nonempty).trans rest
      have pos : (fuel + 1 != (0:ℕ)) = true := by simp
      exact ⟨spare,by
        simpa only [pos,show (i+1)+fuel=i+(fuel+1) by omega] using path⟩
  obtain ⟨spare,run⟩ := go
  exact ⟨spare,run.exit rfl⟩

theorem census {N : ℕ} {entry ctx : T} {R : Request N} {bulk : Bool} {cap cost : ℕ}
    {rows : List Cell} {coins : List Bool}
    (trace : Trace entry (Trial.request ctx R) bulk 0 (BandCensusNumeralsCm.count R.s) cap [] rows coins cost) :
    ∃ spare, (loop entry bulk).Exec
      (storage (header (Trial.request ctx R) 0 (BandCensusNumeralsCm.count R.s) cap)
        (BandCensusNumeralsCm.count R.s != 0) [])
      (storage (header (Trial.request ctx R) (BandCensusNumeralsCm.count R.s) 0 spare) false rows)
      coins (cost+1) := by
  simpa only [Nat.zero_add] using reached trace

open BitPrivateBudgetedRank (Strip)
open BitYFeasible (Num)
open BitYPublic.Floor.Strip (tree size arg_q arg_V)
open FifthChildRationalPopulation (rankSpace rankSpaceBounds rawBox)
open FifthIncoming (fieldPrimes offsets)
open Real IntegerInputScales
open FifthOwnRationalPopulation (timeTop)

@[expose] def rawBudget (V q : ℕ) : ℕ := 4*(V^2/q)+2

@[expose] def fuel (s : Strip) := min (BandCensusNumeralsCm.count s) (rawBudget s.V s.q)

private theorem fuel_num : Num tree size fuel := by
  let count := (Num.const 2).pow BitYSource.Rank.width_num BitYSource.Rank.width_small
  let budget := ((Num.const 4).mul ((arg_V.mul arg_V).div arg_q)).add (Num.const 2)
  refine (count.sub (count.sub budget)).eq ?_
  intro s
  unfold fuel rawBudget BandCensusNumeralsCm.count
  rw [pow_two]
  have exactMin (a b : ℕ) : a-(a-b) = min a b := by omega
  exact exactMin _ _

def fuelCode : T := .pair
  (.mk (BitYSeed.body fuel_num.fast) (.literal (.bit true))) .nil

def fuelPrice (s : Strip) :=
  TreeIO.bill fuelCode (tree s) (num (fuel s)) true ((size s+2)^BitYSeed.exp fuel_num.fast+2)

theorem mounted_fuel (s : Strip) :
    (TreeIO.body fuelCode).Exec (state (tree s) true) (state (num (fuel s)) true) (fuelPrice s) :=
  TreeIO.one (Call.body ((BitYSeed.priced fuel_num.fast s _).mk Within.literal))

theorem fuel_fits (s : Strip) (i : ℕ) (h : i < fuel s) : i.size ≤ BitYSource.Rank.width s :=
  BandCensusNumeralsCm.rank_fit s i (h.trans_le (min_le_left _ _))

theorem full_on_primitive (s : Strip) (qp : 0 < s.q) (canonical : s.slope < s.q) (hQ : s.Q ∈ fieldPrimes s.M)
    (hr : s.r ∈ offsets s.M)
    (fit : PhysicalStripFibres.low s.M s.V ≤ PhysicalStripFibres.high s.M s.V)
    {v : ℕ × ℕ} (hit : v ∈ rawBox s.q s.M s.V s.Q s.r (s.slope : ZMod s.q))
    (primitive : v.1.Coprime v.2) :
    fuel s = BandCensusNumeralsCm.count s := by
  have upper := FifthChildRationalPopulation.determinantCard qp (s.slope : ZMod s.q)
    (rawBox s.q s.M s.V s.Q s.r (s.slope : ZMod s.q))
    (fun w hw => by
      obtain ⟨h, _, _, _, sl, _⟩ := Finset.mem_filter.mp hw
      obtain ⟨a, b⟩ := Finset.mem_product.mp h
      exact ⟨(Finset.mem_range.mp a).le,(Finset.mem_Ioc.mp b).1,
        (Finset.mem_Ioc.mp b).2.trans (by omega),sl⟩) hit primitive
  have countEq : (s.slope : ZMod s.q).val = s.slope % s.q := ZMod.val_natCast s.q s.slope
  let n := (rawBox s.q s.M s.V s.Q s.r (s.slope : ZMod s.q)).card
  have exactCount : ReachedStripDigit.population s.q s.M s.V s.Q s.r s.slope = n := by
    unfold ReachedStripDigit.population
    have h := PhysicalStripRank.fullCount (s.slope : ZMod s.q) qp hQ hr fit
    rwa [countEq,Nat.mod_eq_of_lt canonical] at h
  have small : BandCensusNumeralsCm.count s ≤ rawBudget s.V s.q := by
    change rankSpace (ReachedStripDigit.population s.q s.M s.V s.Q s.r s.slope) ≤ _
    rw [exactCount]
    have pos : 0 < n := Finset.card_pos.mpr ⟨v,hit⟩
    exact (rankSpaceBounds pos).2.trans (by unfold rawBudget; dsimp only [n]; omega)
  exact min_eq_left small

theorem paid_census {N : ℕ} {entry ctx : T} {R : Request N} {bulk : Bool} {cap cost : ℕ}
    {rows : List Cell} {coins : List Bool}
    (trace : Trace entry (Trial.request ctx R) bulk 0 (fuel R.s) cap [] rows coins cost) :
    ∃ spare, (loop entry bulk).Exec
      (storage (header (Trial.request ctx R) 0 (fuel R.s) cap) (fuel R.s != 0) [])
      (storage (header (Trial.request ctx R) (fuel R.s) 0 spare) false rows) coins (cost+1) := by
  simpa only [Nat.zero_add] using reached trace

theorem raw_budget_rate {X : ℕ → Type} {q V : Cost X} {u W B margin : ℝ}
    (sign : 0 ≤ B+margin/8) (gap : 2*W-u ≤ B+margin/8)
    (height : Rate W V)
    (low : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      ∀ x : X N, exp ((u-δ)*H N) ≤ (q N x:ℝ)) :
    Rate (B+margin/8) (fun N x => rawBudget (V N x) (q N x)) := by
  have quotient : Rate (B+margin/8) (fun N x => (V N x)^2/q N x) := by
    refine ⟨sign,fun ξ xp => ?_⟩
    have dp : 0 < ξ/3 := by positivity
    filter_upwards [height.bound (ξ/3) dp, low (ξ/3) dp, timeTop.eventually_ge_atTop 0]
      with N vs qs hn
    intro x
    have qpos : 0 < (q N x : ℝ) := (exp_pos _).trans_le (qs x)
    have qn : 0 < q N x := by exact_mod_cast qpos
    have d : (((V N x)^2/q N x : ℕ):ℝ) ≤ (V N x:ℝ)^2/(q N x:ℝ) := by
      apply (le_div_iff₀ qpos).2
      exact_mod_cast Nat.div_mul_le_self ((V N x)^2) (q N x)
    calc
      _ ≤ _ := d
      _ ≤ (exp ((W+ξ/3)*H N))^2 / exp ((u-ξ/3)*H N) :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (vs x) 2) qpos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (exp_pos _) (qs x))
      _ = exp ((2*W-u+ξ)*H N) := by
        rw [←exp_nat_mul,←exp_sub]
        congr 1
        push_cast
        ring
      _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [gap]) hn)
  exact ((Rate.c 4).left quotient).add ((Rate.c 2).widen sign)

/-- The archive contents, in descending physical-rank order. -/
@[expose] def archiveOf (i cap : ℕ) (rows : List Cell) : List (Option (T × T)) → List Cell
  | [] => rows
  | answer::rest => archiveOf (i+1) (remaining answer cap)
      (retainedCells (kept i answer cap) rows) rest

@[expose] def allAccepted (i : ℕ) (rows : List Cell) : List (Option (T × T)) → List Cell
  | [] => rows
  | answer::rest => allAccepted (i+1)
      (retainedCells (answer.map (fun v => .pair (num i) (.pair v.1 v.2))) rows) rest

theorem no_truncation {answers : List (Option (T × T))} {i cap : ℕ} {rows : List Cell}
    (fits : answers.countP Option.isSome ≤ cap) :
    archiveOf i cap rows answers = allAccepted i rows answers := by
  induction answers generalizing i cap rows with
  | nil => rfl
  | cons answer rest ih =>
    cases answer with
    | none => simpa [archiveOf,allAccepted,remaining,kept,retainedCells] using
        (ih (i:=i+1) (rows:=rows) (by simpa using fits))
    | some pair =>
      have h : rest.countP Option.isSome+1 ≤ cap := by simpa using fits
      have room : cap ≠ 0 := by omega
      have tail : rest.countP Option.isSome ≤ cap-1 := by omega
      simpa [archiveOf,allAccepted,remaining,kept,room] using (ih (i:=i+1) tail)

/-- A transcript fixes the local fare once for a strip. Each step consumes
exactly its recorded rational-screen coins and appends at most one frame. -/
inductive Transcript (entry request : T) (bulk : Bool) (fare : ℕ) :
    ℕ → ℕ → List (Option (T × T)) → List Bool → Prop
  | done (i cap : ℕ) : Transcript entry request bulk fare i cap [] []
  | step {i cap work : ℕ} {answer : Option (T×T)} {rest : List (Option (T×T))}
      {coins tail : List Bool}
      (screen : (scanRank entry bulk).Exec (state (header request i (rest.length+1) cap) true)
        (state (packet request i rest.length cap answer) true) coins work)
      (paid : lapBound request i rest.length cap work answer ≤ fare)
      (next : Transcript entry request bulk fare (i+1) (remaining answer cap) rest tail) :
      Transcript entry request bulk fare i cap (answer::rest) (coins++tail)

theorem Transcript.trace {entry request : T} {bulk : Bool} {fare i cap : ℕ}
    {answers : List (Option (T×T))} {coins : List Bool}
    (h : Transcript entry request bulk fare i cap answers coins) (rows : List Cell) :
    Trace entry request bulk i answers.length cap rows (archiveOf i cap rows answers)
      coins (answers.length*(fare+2)) := by
  induction h generalizing rows with
  | done i cap =>
    simpa only [List.length_nil,Nat.zero_mul,archiveOf] using Trace.done (entry:=entry) (request:=request)
      (bulk:=bulk) i cap rows
  | @step i cap work answer rest coins tail screen paid _ ih =>
    have s := Trace.step (price:=fare) screen paid (ih (retainedCells (kept i answer cap) rows))
    simpa only [List.length_cons,archiveOf,Nat.succ_mul, Nat.add_comm (rest.length*(fare+2))] using s

theorem complete_census {N : ℕ} {entry ctx : T} {R : Request N} {bulk : Bool} {cap fare : ℕ}
    {answers : List (Option (T×T))} {coins : List Bool}
    (transcript : Transcript entry (Trial.request ctx R) bulk fare 0 cap answers coins)
    (len : answers.length = fuel R.s) (fits : answers.countP Option.isSome ≤ cap) :
    ∃ spare, (loop entry bulk).Exec
      (storage (header (Trial.request ctx R) 0 (fuel R.s) cap) (fuel R.s != 0) [])
      (storage (header (Trial.request ctx R) (fuel R.s) 0 spare) false (allAccepted 0 [] answers))
      coins (fuel R.s*(fare+2)+1) := by
  have h := transcript.trace []
  rw [no_truncation fits, len] at h
  exact paid_census h

theorem primitive_rank {N : ℕ} (R : Request N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (qp : 0 < R.s.q) (canonical : R.s.slope < R.s.q) (hQ : R.s.Q ∈ fieldPrimes R.s.M)
    (hr : R.s.r ∈ offsets R.s.M)
    (fit : PhysicalStripFibres.low R.s.M R.s.V ≤ PhysicalStripFibres.high R.s.M R.s.V)
    {v : ℕ×ℕ} (hv : v ∈ rawBox R.s.q R.s.M R.s.V R.s.Q R.s.r (R.s.slope : ZMod R.s.q))
    (prime : v.2.Prime) (primitive : v.1.Coprime v.2) :
    ∃ i < fuel R.s, (R.job i).v = v ∧ Trial.got R i = true := by
  let s : ZMod R.s.q := R.s.slope
  have sv : s.val = R.s.slope := (ZMod.val_natCast R.s.q _).trans (Nat.mod_eq_of_lt canonical)
  let numbering := PhysicalStripRank.numbering s qp hQ hr fit
  obtain ⟨j, found⟩ := numbering.surjective ⟨v,hv⟩
  have chosen : PhysicalStripRank.point R.s.q R.s.M R.s.V R.s.Q R.s.r s.val j = v :=
    (PhysicalStripRank.numbering_point s qp hQ hr fit j).symm.trans (congrArg Subtype.val found)
  have located : (BitYPublic.Floor.Rank.decoded (R.job j).p).1 = some v := by
    change (BitYPublic.Floor.Rank.decoded (R.point ↑j)).1 = some v
    rw [R.decode_eq, ←sv, PhysicalStripRank.decode, PhysicalStripRank.fullCount s qp hQ hr fit]
    simp only [ite_eq_left j.isLt, chosen]
  have point : (R.job j).v = v := by
    unfold BitYSource.Rank.Job.v BitYPublic.Floor.Rank.chosen
    rw [located]
    rfl
  have obs : Trial.got R j = true := by
    unfold Trial.got
    rw [located,point]
    simpa only [Option.isSome_some,Bool.true_and] using (BitPrivatePointInput.raw_test rh grh v).mpr ⟨prime,primitive⟩
  have full := full_on_primitive R.s qp canonical hQ hr fit hv primitive
  have pos : 0 < (rawBox R.s.q R.s.M R.s.V R.s.Q R.s.r s).card := Finset.card_pos.mpr ⟨v,hv⟩
  refine ⟨j, j.isLt.trans_le ?_,point,obs⟩
  rw [full]
  change _ ≤ rankSpace (ReachedStripDigit.population R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope)
  rw [←sv]
  unfold ReachedStripDigit.population
  rw [PhysicalStripRank.fullCount s qp hQ hr fit]
  exact (rankSpaceBounds pos).1

theorem coefficient_saving {u η : ℝ} (up : 0 < u) (top : u ≤ 103/100)
    (pool : η ≤ Coppersmith.eta_copp) : η ≤ 1/(3*Coppersmith.kappa_u*u) := by
  open Coppersmith in
  have eta : eta_copp ≤ (1251:ℝ)/10000 := by
    unfold eta_copp
    linarith only [b_copp_bounds.2,a_copp_bounds.1]
  open Coppersmith in
  have denom : 3*kappa_u*u ≤ (434:ℝ)/100 := by
    have first := mul_le_mul_of_nonneg_left top kappa_u_pos.le
    have second := mul_le_mul_of_nonneg_right kappa_u_bounds.2.le (by norm_num : (0:ℝ) ≤ 103/100)
    linarith only [first,second]
  open Coppersmith in
  exact (pool.trans eta).trans ((by norm_num : (1251:ℝ)/10000 ≤ 1/(434/100:ℝ)).trans
    (one_div_le_one_div_of_le (mul_pos (mul_pos (by norm_num) kappa_u_pos) up) denom))

private theorem units_rate {X : ℕ → Type} {a : ℚ} (pos : 0 < (a:ℝ)) :
    Rate (X:=X) (a:ℝ) (fun N _ => LatePrivateCutoffs.units a N) := by
  refine ⟨pos.le, ?_⟩
  intro δ dp
  have h := (LatePrivateCutoffs.units_limit pos).eventually (Iio_mem_nhds (lt_add_of_pos_right (a:ℝ) dp))
  filter_upwards [h, timeTop.eventually_gt_atTop 0] with N upper hp
  intro _
  rw [←Real.exp_log (show 0 < (LatePrivateCutoffs.units a N:ℝ) by
    unfold LatePrivateCutoffs.units
    exact Nat.cast_pos.mpr (Nat.pow_pos (by decide))), exp_le_exp]
  exact (div_lt_iff₀ hp).mp upper |>.le

/-- Include the physical travel and exit charges in the raw phase. The
algebraic phase pays only for the retained cutoff at each coefficient slot. -/
theorem paid_batch_rate {X : ℕ → Type} {q V requests rationalFare algebraicFare : Cost X}
    {u W B margin : ℝ} {η cap : ℚ}
    (mp : 0 ≤ margin) (width : 2*W-u ≤ B+margin/8) (up : 0 < u) (top : u ≤ 103/100)
    (ηp : 0 < (η:ℝ)) (capPos : 0 < (cap:ℝ))
    (pool : (η:ℝ) ≤ Coppersmith.eta_copp)
    (capBound : (cap:ℝ) ≤ B-1/(3*Coppersmith.kappa_u*u)+margin/8)
    (req : Rate B requests) (height : Rate W V)
    (low : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      ∀ x : X N, exp ((u-δ)*H N) ≤ (q N x:ℝ))
    (rationalRate : Rate 0 rationalFare) (algebraicRate : Rate 0 algebraicFare) :
    Rate (2*B+margin/4) (fun N x =>
      (AddressGroupAmplificationCm.groups N *
        (requests N x * (rawBudget (V N x) (q N x)*(rationalFare N x+2)+1))) +
      (AddressGroupAmplificationCm.groups N *
        (requests N x * (LatePrivateCutoffs.units η N *
          (LatePrivateCutoffs.units cap N * algebraicFare N x))))) := by
  have groups : Rate (X:=X) 0 (fun N _ => AddressGroupAmplificationCm.groups N) :=
    (Rate.c 8).left Rate.bits
  have raw := raw_budget_rate (add_nonneg req.sign (by positivity)) width height low
  have paidRaw := (raw.right (rationalRate.add (Rate.c 2))).add ((Rate.c 1).widen raw.sign)
  have outer := groups.left (req.mul paidRaw)
  have inner : Rate (X:=X) (η:ℝ) (fun N _ => LatePrivateCutoffs.units η N) :=
    units_rate ηp
  have retained : Rate (X:=X) (cap:ℝ) (fun N _ => LatePrivateCutoffs.units cap N) :=
    units_rate capPos
  have inside := groups.left (req.mul (inner.mul (retained.right algebraicRate)))
  have save := coefficient_saving up top pool
  exact (outer.widen (by linarith only [mp])).add (inside.widen (by linarith only [capBound,save,mp]))

/-- The exact lap overhead is subexponential when the local words and
rational-screen work are. No rate hypothesis is needed for the archive. -/
theorem local_fare_rate {X : ℕ → Type} (request : ∀ N, X N → T)
    (rank remainingSlots cap screenWork : Cost X) (answer : ∀ N, X N → Option (T×T))
    (paid : Rate 0 screenWork)
    (stateWidth : Rate 0 (fun N x =>
      width (packet (request N x) (rank N x) (remainingSlots N x) (cap N x) (answer N x))))
    (rowWidth : Rate 0 (fun N x => width ((kept (rank N x) (answer N x) (cap N x)).getD .nil)))
    (headerWidth : Rate 0 (fun N x => width (header (request N x) (rank N x+1)
      (remainingSlots N x) (remaining (answer N x) (cap N x))))) :
    Rate 0 (fun N x => lapBound (request N x) (rank N x) (remainingSlots N x)
      (cap N x) (screenWork N x) (answer N x)) := by
  let data N x := packet (request N x) (rank N x) (remainingSlots N x) (cap N x) (answer N x)
  let row N x := kept (rank N x) (answer N x) (cap N x)
  let next N x := header (request N x) (rank N x+1) (remainingSlots N x)
    (remaining (answer N x) (cap N x))
  have project : Rate 0 (fun N x => TreeIO.bill extract (data N x) ((row N x).getD .nil) (row N x).isSome 20) := by
    refine (((stateWidth.add rowWidth).add (Rate.c 22)).pow (TreeIO.each extract).choose).mono ?_
    exact Eventually.of_forall fun N x =>
      (Nat.le_add_right _ 2).trans ((TreeIO.each extract).choose_spec
        (data N x) ((row N x).getD .nil) (row N x).isSome 20)
  have finish : Rate 0 (fun N x => TreeIO.bill restart (data N x) (next N x) (remainingSlots N x != 0) 20) := by
    refine (((stateWidth.add headerWidth).add (Rate.c 22)).pow (TreeIO.each restart).choose).mono ?_
    exact Eventually.of_forall fun N x =>
      (Nat.le_add_right _ 2).trans ((TreeIO.each restart).choose_spec
        (data N x) (next N x) (remainingSlots N x != 0) 20)
  have copyCost := ((Rate.c 3).left stateWidth).add (Rate.c 4)
  have appendCost := (Rate.c 2).left rowWidth
  exact ((((((paid.add copyCost).add project).add appendCost).add (Rate.c 4)).add finish).add (Rate.c 12))

end NarrowCarrierRankWalkCm

#print axioms NarrowCarrierRankWalkCm.ranked
#print axioms NarrowCarrierRankWalkCm.accepted_rank
#print axioms NarrowCarrierRankWalkCm.reached
#print axioms NarrowCarrierRankWalkCm.mounted_fuel
#print axioms NarrowCarrierRankWalkCm.full_on_primitive
#print axioms NarrowCarrierRankWalkCm.complete_census
#print axioms NarrowCarrierRankWalkCm.primitive_rank
#print axioms NarrowCarrierRankWalkCm.raw_budget_rate
#print axioms NarrowCarrierRankWalkCm.bit_rate

#print axioms NarrowCarrierRankWalkCm.paid_batch_rate

#print axioms NarrowCarrierRankWalkCm.local_fare_rate
