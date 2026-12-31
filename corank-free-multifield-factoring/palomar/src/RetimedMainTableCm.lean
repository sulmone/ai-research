module

public import RetimedMainWalkCm

@[expose] public section

/-! Serialize the finite Main itinerary and read its actual levels. -/
noncomputable section
namespace RetimedMainTableCm

open BitXCode (T num leCode)
open BitYCost (Call Within)
open BitYSource (RLevel)
open BitYPre (le_apply)
open RetimedMainCallbackCm (Plan)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000

variable {N M : ℕ}

def levelTree (c : Plan N) (j : ℕ) : T :=
  .pair (num (c.level j).bits) (.pair (BitYNumber.FrameTree (c.level j).frame) .nil)

theorem level_repr (c : Plan N) (j : ℕ) : RLevel (c.level j) (levelTree c j) :=
  ⟨rfl, BitYNumber.Frame_repr _, trivial⟩

def scan (c : Plan N) (start : ℕ) : ℕ → T
  | 0 => .literal .nil
  | len+1 =>
    T.branch ((leCode.app .arg).app (.literal (num start))) (scan c (start+1) len)
      (.literal (levelTree c start))

def selector (c : Plan N) : T := .pair (scan c 0 (N.size.size+6)) .nil

def tickPrice (N : ℕ) := 38*(N.size.size+5).size + 42

def price (N : ℕ) := 1 + (N.size.size+6) * tickPrice N

private theorem scan_call (c : Plan N) {j : ℕ} (top : j ≤ N.size.size+5)
    (start len : ℕ) (lo : start ≤ j) (hi : j < start+len) (ρ : T)
    (arg : Within .arg ρ (num j) 2) :
    Within (scan c start len) ρ (levelTree c j) (1+len*tickPrice N) := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    rw [scan]
    have test := le_apply arg (Within.literal (y:=num start))
    have length := Nat.size_le_size top
    have fee (s : ℕ) : 38*min j.size s.size+42 ≤ tickPrice N := by
      have z := min_le_left j.size s.size
      unfold tickPrice
      omega
    have charge : 1+len*tickPrice N+tickPrice N = 1+(len+1)*tickPrice N := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    by_cases atStart : j ≤ start
    · rw [decide_eq_true atStart] at test
      have eq : start = j := Nat.le_antisymm lo atStart
      rw [eq] at test
      rw [eq]
      have b := fee j
      rw [←charge]
      exact (test.yes Within.literal).mono (by omega)
    · rw [decide_eq_false atStart] at test
      have b := fee start
      rw [←charge]
      exact (test.no (ih (start+1) (by omega) (by omega))).mono (by omega)

theorem read_level (c : Plan N) (j : ℕ) (top : j ≤ N.size.size+5) :
    Call (selector c) (num j) (levelTree c j) (price N) := by
  apply Call.body
  exact scan_call c top 0 (N.size.size+6) (Nat.zero_le _) (by omega)
    (.pair (num j) (selector c)) Within.arg

theorem table (c : Plan N) (fit : ∀ j ≤ N.size.size+5, (c.level j).bits ≤ M ∧
    (c.level j).frame.lower ≤ M ∧ (c.level j).frame.cut ≤ M) :
    RetimedMainWalkCm.Table c (selector c) (M+price N) := by
  constructor
  · intro j lim
    exact ⟨_, (read_level c j lim).mono (by omega), level_repr c j⟩
  · intro j lim
    obtain ⟨a,b,d⟩ := fit j lim
    exact ⟨by omega,by omega,by omega⟩

end RetimedMainTableCm

#print axioms RetimedMainTableCm.table
