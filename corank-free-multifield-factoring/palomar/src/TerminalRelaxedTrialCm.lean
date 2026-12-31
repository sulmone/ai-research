module

public import BitTapeAuxFinish
public import BitTapePrivateSourceWork
import all BitTapeAuxFinish
import all BitTapePrivateSourceWork

@[expose] public section

/-! The reached auxiliary rank and report screen with independent rational,
algebraic, and child cutoffs. The tape controller is Brown's existing runner.
The execution proofs specialize Brown's auxiliary screen and finish proofs to
the reached rank reader without first identifying it with the printed law. -/
noncomputable section
namespace TerminalRelaxedTrialCm

open BitTape
open BitTape.Trial (Ok request Plan finish labels tree fare got trialRoom bill gates gates_run)
open BitTape.Trial.Auxiliary hiding once trial run screen atPoint
open BitTape.ScreenReport (All)
open BitTape.TreeIO (state width)
open BitXCode (T num)
open BitYSource
open BitYSource.Rank (Request)
open BitYSource.Point (Task)
open BitPrivateRankInput (rankThen)
open BitPrivatePointInput (rawTest)
open SmallFactorStreamedTrials (Input transform thenRead)
open AuxiliaryExecutedFrame (Mode)
open FifthRecursiveSourceTransaction (Result)

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 70000

variable {N M d : ℕ} {r : Request N} {ctx entry : T} {P : Draw.Block Pair.Port}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {m : Mode}
  {bits t : List Bool} {z : Result N Unit}

/-- Read the reached rank and then use the request's own report cutoffs. -/
def once (r : Request N) (m : Mode) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :=
  rankThen r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope (after r (inside m) rh grh)

def trial (r : Request N) (m : Mode) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :=
  transform (once r m rh grh) (raised m)

theorem task_cutoffs (r : Request N) (m : Mode) (rank : ℕ) :
    (task r (inside m) rank).y = r.params.y ∧
      (task r (inside m) rank).Y = r.params.Y ∧
      (task r (inside m) rank).base = r.params.base := ⟨rfl, rfl, rfl⟩

/-- The rational screen uses `y`, the algebraic screen uses `Y`, and
only algebraic labels above `base` are sent down to the child reader. -/
def atPoint (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (r : Request N)
    (m : Mode) (v : ℕ × ℕ) :=
  BitAuxiliaryTrialCursor.point rh grh N m.prime r.params.y r.params.Y
    (AuxiliaryExecutedArguments.rational m.tag r.s.Q r.s.r v)
    (AuxiliaryExecutedArguments.algebraic m.parent r.F v) v
    (fun alg => BitAuxiliaryTrialCursor.children
      (fun q => r.params.child q (FifthSourceIncidence.pointSlope q v))
      r.params.room (MainInternalChildLoop.ordered r.params.base r.params.bad alg.factors))

theorem agree_point (stripPrime : r.s.q = m.prime) (parentPrime : r.params.p = m.prime)
    (ordinary : r.params.fast = false) (live : r.params.live = true)
    (i : ℕ) (coins : List Bool) :
    (task r (inside m) i).play rh grh false coins = atPoint rh grh r m (r.job i).v coins := by
  have q : (r.job i).p.q = m.prime := stripPrime
  let s := task r (inside m) i
  have args :
      s.a = AuxiliaryExecutedArguments.rational m.tag r.s.Q r.s.r (r.job i).v ∧
      s.b = AuxiliaryExecutedArguments.algebraic m.parent r.F (r.job i).v := by
    cases m <;> simp only [s, task, left, right, inside, Bool.false_eq_true, ite_true, ite_false,
      AuxiliaryExecutedArguments.rational, AuxiliaryExecutedArguments.algebraic, divide, q,
      BitPrivateInternalInput.norm_eq] <;> exact ⟨rfl, rfl⟩
  have rational : s.first rh grh = BitAuxiliaryTrialCursor.rational rh grh N s.y s.a :=
    report _ _ _ _ _ _
  have algebraic : s.second rh grh = BitAuxiliaryTrialCursor.rational rh grh N s.Y s.b := by
    have live' : s.live = true := live
    have ordinary' : s.fast = false := ordinary
    rw [Task.second, live', ite_eq_left rfl, ordinary', report]
  have children : s.children = (fun alg => BitAuxiliaryTrialCursor.children
      (fun q => r.params.child q (FifthSourceIncidence.pointSlope q (r.job i).v))
      r.params.room (MainInternalChildLoop.ordered r.params.base r.params.bad alg.factors)) := by
    funext alg
    change BitPrivateChildrenInput.children _ r.params.room
      (BitPrivateChildrenInput.childList r.params.base r.params.bad alg.factors) = _
    rw [BitPrivateChildrenInput.child_list, kids]
    rfl
  have prime : s.p = m.prime := parentPrime
  change s.play rh grh false coins = _
  rw [Task.play, rational, algebraic, children, prime, args.1, args.2]
  rfl

/-- The reached-rank law keeps the same rank reader and uses the two
ordinary report targets together with the independent child cutoff. -/
theorem once_eq (stripPrime : r.s.q = m.prime) (parentPrime : r.params.p = m.prime)
    (ordinary : r.params.fast = false) (live : r.params.live = true) :
    once r m rh grh = rankThen r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope (fun i coins =>
      if got r i then atPoint rh grh r m (r.job i).v coins else Point.declined N false coins) := by
  unfold once
  congr 1
  funext i coins
  unfold after
  rw [agree_point stripPrime parentPrime ordinary live]

/-- On Brown's existing requests this uses the same law as the printed trial. -/
theorem standard_eq (fits : Fits r m) : trial r m rh grh = BitTape.Trial.Auxiliary.trial r m rh grh := by
  rw [trial, BitTape.Trial.Auxiliary.trial, once, start fits]

private theorem screen (reader : All P d)
    (ok : Ok entry ctx r M) (hit : once r m rh grh bits = some (z, t)) :
    ∃ (v : Plan) (a u : List Bool), bits = a ++ u ∧
      finish false r v u = some (z, t) ∧
      (∀ q ∈ labels v, q.Prime ∧ q.size ≤ 3 * N.size + 1) ∧
      width (tree v) ≤ (N.size + M + 2) ^ exponent entry d ∧
      (BitTape.Trial.Auxiliary.block entry P (inside m)).Exec (state (request ctx r) true) (state (tree v) false) a
        (fare (exponent entry d) M r (some (z, t))) := by
  let l := inside m
  unfold once BitPrivateRankInput.rankThen thenRead at hit
  rcases ei : BitPrivateRankInput.rankInput r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope bits
      with _|⟨i,tail⟩ <;> rw [ei] at hit
  · contradiction
  change after r l rh grh i tail = some (z,t) at hit
  unfold after at hit
  have hi := Rank.drawn (s:=r.s) ei
  obtain ⟨a,eq,read⟩ := BitTape.Trial.Sample.run ok.2.2.1 ok.2.1 ei
  have start := read.seq (decode l ok hi).draw
  rw [List.append_nil] at start
  let m := width (request ctx r)
  have size := size_bound entry l d N M m ok.2.1
  have charge := cost_bound entry l d N M m ok.2.1 (task r l i) (some (z,t)) r rfl
  unfold outputAt at start
  cases ht : got r i <;> rw [ht] at start hit
  · have sw : width (tree (.early false))≤trialRoom N (target l M) := by
      rw [show width (tree (.early false))=3 by rfl];unfold trialRoom;omega
    refine ⟨.early false,a,tail,eq,hit,by simp [labels],sw.trans size,?_⟩
    have go := start.seq (Suspend.bypass (P:=gates P false) (y:=tree (.early false)))
    rw [List.append_nil] at go
    exact go.mono ((show startup entry l M m + 1 ≤
      startup entry l M m + (bill false d (target l M) (task r l i) (some (z,t))+2+1) by omega).trans charge)
  · have valid : Point.Width (task r l i) (target l M) := by
      have h : Point.Width (task r l i) (pointCap l M) := point_width r l ok.2.2.1 i hi
      have u : pointCap l M≤target l M := by unfold target;omega
      exact ⟨h.point.trans u,h.base.trans u,h.y.trans u,h.Y.trans u,h.a.trans u,h.b.trans u⟩
    have guard : rawTest (task r l i).v=true := (Bool.and_eq_true _ _ |>.mp ht).2
    obtain ⟨v,b,u,he,e,labels,sz,go⟩ := gates_run (r:=r) (s:=task r l i)
      (rh:=rh) (grh:=grh) (l:=false) (bits:=tail) reader (payload_size l ok hi)
      valid ok.2.2.2.1 guard rfl (show (task r l i).play rh grh false tail=some (z,t) from hit)
    refine ⟨v,a++b,u,by rw [eq,he,List.append_assoc],e,labels,sz.trans size,?_⟩
    exact (start.seq (Suspend.once go)).mono charge

/-- The existing physical rank/screen controller executes this reached trial. -/
theorem run {z : Result N Unit} (reader : All P d)
    (ok : Ok entry (context m ctx) r M) (hit : trial r m rh grh bits=some (z,t)) :
    ∃ (v : Plan) (a u : List Bool), bits=a++u ∧
      finish false r v u=some (z,t) ∧
      (∀ q∈labels v,q.Prime ∧ q.size≤3*N.size+1) ∧
      width (tree v) ≤ space (exponent entry d) N M ∧
      (runner entry P).Exec (state (request (context m ctx) r) true) (state (tree v) false) a
        (work (exponent entry d) N M + fare (exponent entry d) M r (some (z,t))) := by
  unfold trial transform thenRead at hit
  rcases eo : once r m rh grh bits with _|⟨y,t'⟩ <;> rw [eo] at hit
  · contradiction
  cases hit
  obtain ⟨v,a,u,eq,res,valid,size,ev⟩ := screen reader ok eo
  let b := exponent entry d
  let W := space b N M
  have big : M+200≤W := by unfold W space;omega
  have resp : width (tree (fixup m v))≤W := by
    have p : width (num m.prime)≤M := by
      have q := ok.2.1
      simp only [request,context,TreeIO.pair_width] at q
      omega
    have q := increase m v
    unfold W b space
    omega
  refine ⟨fixup m v,a,u,eq,?_,?_,resp,?_⟩
  · rw [patched]
    unfold transform thenRead
    rw [res]
    rfl
  · cases v <;> exact valid
  have sz : width (tree v)≤W := size.trans (by unfold W space b;omega)
  have old : width (request (context m ctx) r)≤W := ok.2.1.trans (by omega)
  have go := Suspend.active (ask_run _) ev (close_run m ctx r v) old old sz resp (by omega) (by omega)
  have more := select_exec (Q:=fun l=>Suspend.step ask (close l) (BitTape.Trial.Auxiliary.block entry P l)) go ok.2.1
  apply more.mono
  have cost : fare b M r (some (raised m y,t))=fare b M r (some (y,t)) := rfl
  rw [cost]
  unfold work
  change TreeIO.fee route (2*M+20)+(Suspend.price ask (close (inside m)) W + _) + 5 ≤ _
  cases inside m <;> dsimp only [W,b] <;> omega

/-- Supply the existing recursive interpreter's local-trial contract with a
request whose rational screen and child cutoff can be chosen independently. -/
theorem ticket (reader : All P d) (ok : Ok entry (context m ctx) r M) :
    BitTape.Private.Source.Ticket (runner entry P) (context m ctx) r false (trial r m rh grh)
      (work (exponent entry d) N M +
        (N.size + M + 2) ^ exponent entry d * LateInternalGatePrices.genus r.params.y)
      ((N.size + M + 2) ^ exponent entry d * reportScale r.params.fast r.params.base r.params.Y)
      (space (exponent entry d) N M) := by
  intro bits tail result hit
  simpa only [fare, Nat.add_assoc] using run reader ok hit

end TerminalRelaxedTrialCm

#print axioms TerminalRelaxedTrialCm.run
#print axioms TerminalRelaxedTrialCm.task_cutoffs
#print axioms TerminalRelaxedTrialCm.agree_point
#print axioms TerminalRelaxedTrialCm.once_eq
#print axioms TerminalRelaxedTrialCm.standard_eq
#print axioms TerminalRelaxedTrialCm.ticket
