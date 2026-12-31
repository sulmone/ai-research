module

public import PanelCmCost
public import BitTapeNodeCost
import all BitTapeNodeCost

@[expose] public section

/-! Reuse the production splitter's input preservation and divisor
output code with the budget-parameterized panel. -/
noncomputable section
namespace BitTape.NodeCm
open BitTape.Compact (Stack)
open BitTape.Node (normalized panelLink prepare init prepare_exec fee small_fee allowance trace ratio)
open BitTape.Node (finish finish_exec fromRoot reply correct)
open NativeLiteralPrimeTest (test)
open DFS (source result Correct RunsNode)
open BitYFeasible (Small)
open MeasureTheory
open BitZFair (law)
open scoped ENNReal
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

variable {f : ℕ → ℕ → ℕ}

def search (P : EngineCm f) := ((PanelCm.sample P).again .x).seq Node.normalize.draw
def block (P : EngineCm f) : DFS.Node :=
  (Node.prepare.draw.seq (panelLink.drawSub (search P))).seq finish.draw

theorem run {P : EngineCm f} {N : ℕ} {a : ℕ} {u : Option ℕ} {xs : List Bool}
    (h : ((PanelCm.sample P).again .x).Exec (Panel.start N) (Panel.win N u) xs a)
    (le : ∀ d, u=some d → d<N) :
    (block P).Exec (DFS.source N) (DFS.result N (reply N (u.getD 0))) xs (a+fee N (u.getD 0)) := by
  have b := h.seq (normalized N u le).draw
  rw [List.append_nil] at b
  have j := panelLink.drawRun b (m:=init N) (s:=fromRoot N (u.getD 0))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i e; cases i <;> first | rfl | cases e)
  have c := ((prepare_exec N).draw.seq j).seq (finish_exec N (u.getD 0)).draw
  rw [List.nil_append,List.append_nil] at c
  exact c.mono (by unfold Node.fee;omega)

theorem complete {P : EngineCm f} {N : ℕ} {xs : List Bool} {s : Store Compact.Stack Cell}
    {a : ℕ} (pr : test N=true ↔ N.Prime) (v : Panel.valid N s)
    (h : ((PanelCm.sample P).again .x).Exec (Panel.start N) s xs a) :
    ∃ o, Correct N o ∧ (block P).Exec (source N) (result N o) xs (a+allowance N) := by
  obtain ⟨u,rfl,safe⟩ := v
  have lt : ∀ d, u=some d → d<N := by
    intro d e
    subst u
    exact safe.2.1
  have le : u.getD 0 ≤ N := by
    cases u with
    | none => exact Nat.zero_le _
    | some d => exact (lt d rfl).le
  refine ⟨_,?_,(run h lt).mono (Nat.add_le_add_left (small_fee.choose_spec ⟨N,_,le⟩) _)⟩
  cases u with
  | none => exact pr.mp safe
  | some d => exact correct N safe

def attempts (P : EngineCm f) (N : ℕ) :=
  (Restart.repeated (PanelCm.sample P) .flag (Panel.start N)).expected
    (Restart.initial (PanelCm.sample P) (Panel.start N))

theorem splitter (P : EngineCm f) {N : ℕ} (pos : 0<N) (pr : test N=true ↔ N.Prime)
    (fin : attempts P N ≠ ∞) :
    RunsNode (block P) N (6*attempts P N+↑(6+2*allowance N)) := by
  apply trace (Machine.elapsed_measurable _ _)
  filter_upwards [(PanelCm.bound P pos).ae fin] with w hw
  obtain ⟨s,xs,a,v,g,c,t⟩ := hw
  obtain ⟨o,j,r⟩ := complete pr v g
  exact ⟨o,xs,a,j,r,c,t⟩

def budget (P : EngineCm f) (N : ℕ) := 6*(2*PanelCm.base P N*(1+2*N.size)+1+1)+(6+2*allowance N)
theorem budget_small (P : EngineCm f) : Small Nat.size (budget P) := by
  have x : Small Nat.size Nat.size := .scale
  have y := x.add (.const 2)
  have a := ((Small.const 2).mul (y.pow (PanelCm.degree P))).mul ((Small.const 1).add ((Small.const 2).mul x))
  exact ((Small.const 6).mul ((a.add (.const 1)).add (.const 1))).add
    ((Small.const 6).add ((Small.const 2).mul (y.pow small_fee.choose)))

theorem retry (P : EngineCm f) {N : ℕ} (pos : 0<N) (q : 0<PanelCm.probability P N) :
    attempts P N ≤ ENNReal.ofReal (((PanelCm.meanPrice P N:ℝ)+1)/PanelCm.probability P N) := by
  refine ((PanelCm.bound P pos).ready.affine.expected_le q le_rfl).trans ?_
  apply ENNReal.ofReal_le_ofReal
  simp only [Nat.cast_one,one_mul]
  have a := ENNReal.toReal_mono (by finiteness) (PanelCm.average P pos)
  rw [ENNReal.toReal_natCast] at a
  exact div_le_div_of_nonneg_right (add_le_add a le_rfl) q.le

theorem cost (P : EngineCm f) (pr : ∀ N, test N=true ↔ Nat.Prime N) :
    ∃ d : ℕ, ∀ N : ℕ, 1<N → DFS.RunsNode (block P) N
      (ENNReal.ofReal (((N.size:ℝ)+2)^d / PanelCm.probability P N)) := by
  obtain ⟨d,h⟩ := budget_small P
  refine ⟨d,?_⟩
  intro N large
  have pos : 0<N := by omega
  have q := PanelCm.positive P large (pr N)
  have a := retry P pos q
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top a
  apply (splitter P pos (pr N) fin).mono
  refine (ratio q (PanelCm.prob_le P N) a).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ q.le
  have b : 6*(PanelCm.meanPrice P N+1)+(6+2*allowance N) ≤ (N.size+2)^d := by
    apply le_trans _ (h N)
    unfold budget PanelCm.meanPrice
    have := Panel.count_le pos
    gcongr
  exact_mod_cast b

end BitTape.NodeCm

#print axioms BitTape.NodeCm.cost
