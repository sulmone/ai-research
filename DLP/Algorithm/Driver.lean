module

public import DLP.Doubling
public import DLP.Engine

@[expose] public section

namespace DLP.Algorithm

open Groundwork Groundwork.Prog

/-- A search state either gives a result or requests a prefix and supplies a
continuation for each outcome of its zero test. -/
abbrev Command (C : Type) := Option ℕ ⊕ (ℕ × C × C)

def answer {C : Type} (zero hit : C) (nonzero : Bool) : C :=
  if nonzero then hit else zero

/-- A finite trace of the adaptive queries, counting each call exactly once. -/
inductive Dialogue {C : Type} (command : C → Command C) (test : ℕ → Bool) :
    C → ℕ → Option ℕ → Prop where
  | halt {s r} : command s = .inl r → Dialogue command test s 0 r
  | query {s q zero hit n r} : command s = .inr (q, zero, hit) →
      Dialogue command test (answer zero hit (test q)) n r →
      Dialogue command test s (n + 1) r

section Driver

variable {C : Type} [HasSize C]

/-- Only the active engine configuration is kept. On return the engine state is
discarded before the next call is initialized. -/
abbrev DriverState (C σ : Type) := ((List Bool × C × C) × σ) ⊕ Option ℕ

def launch (engine : Stepped (List Bool × ℕ) Bool)
    (command : List Bool × C → Command C) (x : List Bool) (s : C) : DriverState C engine.σ :=
  (command (x, s)).elim Sum.inr fun q => .inl ((x, q.2.1, q.2.2), engine.init (x, q.1))

def driverStep (engine : Stepped (List Bool × ℕ) Bool)
    (command : List Bool × C → Command C) : DriverState C engine.σ → DriverState C engine.σ :=
  fun s => s.elim
    (fun p => (engine.out p.2).elim
      (.inl (p.1, engine.step p.2))
      (fun bit => launch engine command p.1.1 (answer p.1.2.1 p.1.2.2 bit)))
    Sum.inr

def driver (engine : Stepped (List Bool × ℕ) Bool) (command : List Bool × C → Command C)
    (start : List Bool → C) : Stepped (List Bool) (Option ℕ) where
  σ := DriverState C engine.σ
  init x := launch engine command x (start x)
  step := driverStep engine command
  out s := s.elim (fun _ => none) some

section Poly

variable [Enc C] [Carried C] (engine : Stepped (List Bool × ℕ) Bool) [IsPolyT engine]
    (command : List Bool × C → Command C) (hcommand : PolyT command)

omit [HasSize C] [Carried C] in
include hcommand in
theorem launch_poly : PolyT (fun x : List Bool × C => launch engine command x.1 x.2) := by
  have := IsPolyT.init (M := engine)
  change PolyT (fun x : List Bool × C => (command x).elim Sum.inr
    (fun q => .inl ((x.1, q.2.1, q.2.2), engine.init (x.1, q.1))))
  fun_prop

@[instance_reducible] def driver_isPolyT (start : List Bool → C) (hstart : PolyT start) :
    IsPolyT (driver engine command start) where
  enc := inferInstanceAs (Enc (DriverState C engine.σ))
  carried := inferInstanceAs (Carried (DriverState C engine.σ))
  init := by
    change PolyT (fun x => launch engine command x (start x))
    exact (launch_poly engine command hcommand).comp (by fun_prop : PolyT (fun x => (x, start x)))
  step := by
    have := IsPolyT.step (M := engine)
    have := IsPolyT.out (M := engine)
    have := launch_poly engine command hcommand
    unfold driver driverStep answer
    dsimp only
    fun_prop
  out := by
    change PolyT (fun s : DriverState C engine.σ => s.elim (fun _ => none) some)
    fun_prop

end Poly

private theorem engine_reaches_in_driver (engine : Stepped (List Bool × ℕ) Bool)
    (command : List Bool × C → Command C) (start : List Bool → C)
    {x : List Bool} {zero hit : C} {r : Option ℕ} {bit : Bool} {s : engine.σ}
    {t T fuel room : ℕ}
    (run : engine.Reaches room bit s t) (bound : size ((x, zero, hit) : List Bool × C × C) + room + 1 ≤ fuel)
    (next : (driver engine command start).Reaches fuel r
      (launch engine command x (answer zero hit bit)) T) :
    (driver engine command start).Reaches fuel r (.inl ((x, zero, hit), s)) (t + 1 + T) := by
  induction run with
  | @halt s t ho hs =>
    have h : (driver engine command start).Reaches fuel r (.inl ((x, zero, hit), s)) (T + 1) := by
      refine .step rfl ?_ ?_
      · change size ((x, zero, hit) : List Bool × C × C) + size s + 1 ≤ fuel
        omega
      · change (driver engine command start).Reaches fuel r
          ((engine.out s).elim _ _) T
        rw [ho]
        exact next
    exact h.mono (by omega) le_rfl
  | @step s t ho hs run ih =>
    have h : (driver engine command start).Reaches fuel r (.inl ((x, zero, hit), s))
        (t + 1 + T + 1) := by
      refine .step rfl ?_ ?_
      · change size ((x, zero, hit) : List Bool × C × C) + size s + 1 ≤ fuel
        omega
      · change (driver engine command start).Reaches fuel r ((engine.out s).elim _ _) _
        rw [ho]
        exact ih
    exact h.mono (by omega) le_rfl

/-- Time adds across engine calls and one handoff per call. Space uses a single
engine allowance plus the retained input and two continuation states. -/
theorem driver_runs (engine : Stepped (List Bool × ℕ) Bool)
    (command : List Bool × C → Command C) (start : List Bool → C)
    {x : List Bool} {test : ℕ → Bool} {n T S D M : ℕ} {r : Option ℕ} {admissible : C → Prop}
    (trace : Dialogue (fun s => command (x, s)) test (start x) n r)
    (initial : admissible (start x))
    (runs : ∀ q ≤ M, engine.Runs (x, q) T S (test q))
    (commands : ∀ s q zero hit, admissible s → command (x, s) = .inr (q, zero, hit) →
      q ≤ M ∧ size zero + size hit ≤ D ∧ admissible zero ∧ admissible hit)
    (result : size r ≤ D) :
    (driver engine command start).Runs x (n * (T + 1)) (size x + D + S + 1) r := by
  change (driver engine command start).Reaches _ r (launch engine command x (start x)) _
  generalize start x = s at trace initial ⊢
  induction trace with
  | @halt s r h =>
    unfold launch
    simp only [h, Sum.elim_inl, Nat.zero_mul]
    exact .halt rfl (by change size r + 1 ≤ size x + D + S + 1; omega)
  | @query s q zero hit n r h trace ih =>
    obtain ⟨hq, hc, hzero, hhit⟩ := commands s q zero hit initial h
    have ha : admissible (answer zero hit (test q)) := by
      unfold answer
      split <;> assumption
    have hh : size ((x, zero, hit) : List Bool × C × C) + S + 1 ≤ size x + D + S + 1 := by
      simp only [size_prod]
      omega
    unfold launch at *
    simp only [h, Sum.elim_inr]
    rw [Nat.succ_mul]
    exact (engine_reaches_in_driver engine command start (runs q hq) hh (ih result ha)).mono
      (by omega) le_rfl

end Driver

/-- The doubling state carries the remaining fuel and current prefix, and the
bisection state carries fuel and both endpoints. -/
abbrev Search := (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)

def prefixCommand (M fuel : ℕ) (state : Search) : Command Search :=
  state.elim
    (fun p => if p.1 = 0 then .inl none
      else .inr (p.2, .inl (p.1 - 1, min M (2 * p.2)), .inr (fuel, 0, p.2)))
    (fun p => if p.2.2 = p.2.1 + 1 then .inl (some (p.2.2 - 1))
      else if p.1 = 0 then .inl none
      else
        let m := (p.2.1 + p.2.2) / 2
        .inr (m, .inr (p.1 - 1, m, p.2.2), .inr (p.1 - 1, p.2.1, m)))

/-- Each continuation uses only prefix endpoints and the allotted number of rounds. -/
def Search.Valid (M K : ℕ) (s : Search) : Prop :=
  s.elim (fun p => p.1 ≤ K + 1 ∧ p.2 ≤ M)
    (fun p => p.1 ≤ K ∧ p.2.1 ≤ M ∧ p.2.2 ≤ M)

theorem prefixCommand_valid {M K q : ℕ} {s zero hit : Search}
    (hs : Search.Valid M K s) (h : prefixCommand M K s = .inr (q, zero, hit)) :
    q ≤ M ∧ Search.Valid M K zero ∧ Search.Valid M K hit := by
  cases s with
  | inl p =>
    simp only [prefixCommand, Sum.elim_inl] at h
    split at h
    · contradiction
    · cases h
      exact ⟨hs.2, ⟨(Nat.sub_le _ _).trans hs.1, min_le_left _ _⟩,
        ⟨le_rfl, Nat.zero_le _, hs.2⟩⟩
  | inr p =>
    simp only [prefixCommand, Sum.elim_inr] at h
    split at h
    · contradiction
    split at h
    · contradiction
    cases h
    have hm : (p.2.1 + p.2.2) / 2 ≤ M := by
      have h₁ := hs.2.1
      have h₂ := hs.2.2
      omega
    exact ⟨hm, ⟨(Nat.sub_le _ _).trans hs.1, hm, hs.2.2⟩,
      ⟨(Nat.sub_le _ _).trans hs.1, hs.2.1, hm⟩⟩

theorem Search.size_le {M K b : ℕ} {s : Search} (hs : s.Valid M K)
    (hM : M < 2 ^ b) (hK : K + 1 < 2 ^ (b + 1)) :
    size s ≤ 3 * b + 5 := by
  have hm (i : ℕ) (hi : i ≤ M) : size i ≤ b + 1 := by
    rw [size_nat]
    exact Nat.add_le_add_right (Nat.size_le.2 (hi.trans_lt hM)) 1
  have hk (i : ℕ) (hi : i ≤ K + 1) : size i ≤ b + 2 := by
    rw [size_nat]
    exact Nat.add_le_add_right (Nat.size_le.2 (hi.trans_lt hK)) 1
  rcases s with ⟨n,m⟩ | ⟨n,l,u⟩
  · have h₁ := hk n hs.1
    have h₂ := hm m hs.2
    simp only [size_inl, size_prod]
    omega
  · have h₁ := hk n (hs.1.trans (Nat.le_succ _))
    have h₂ := hm l hs.2.1
    have h₃ := hm u hs.2.2
    simp only [size_inr, size_prod]
    omega

theorem prefixCommand_poly {limit fuel : List Bool → ℕ}
    (hlimit : PolyT limit) (hfuel : PolyT fuel) :
    PolyT (fun x : List Bool × Search => prefixCommand (limit x.1) (fuel x.1) x.2) := by
  unfold prefixCommand
  fun_prop

private theorem bisect_dialogue (c : ℕ → ℕ) (M K : ℕ) :
    ∀ n l u,
      Dialogue (prefixCommand M K) (fun m => c m != 0) (.inr (n, l, u))
        (bisectQ c n l u).1 ((bisectQ c n l u).2.map (· - 1)) := by
  intro n
  induction n with
  | zero =>
    intro l u
    by_cases h : u = l + 1
    · simpa [bisectQ, h] using (Dialogue.halt (command := prefixCommand M K)
        (test := fun m => c m != 0) (s := .inr (0,l,u)) (r := some (u-1))
        (by simp [prefixCommand, h]))
    · simpa [bisectQ, h] using (Dialogue.halt (command := prefixCommand M K)
        (test := fun m => c m != 0) (s := .inr (0,l,u)) (r := none)
        (by simp [prefixCommand, h]))
  | succ n ih =>
    intro l u
    by_cases h : u = l + 1
    · simpa [bisectQ, h] using (Dialogue.halt (command := prefixCommand M K)
        (test := fun m => c m != 0) (s := .inr (n+1,l,u)) (r := some (u-1))
        (by simp [prefixCommand, h]))
    · let m := (l + u) / 2
      have hc : prefixCommand M K (.inr (n+1,l,u)) =
          .inr (m, .inr (n,m,u), .inr (n,l,m)) := by simp [prefixCommand, h, m]
      by_cases he : c m = 0
      · have h' : answer (C := Search) (.inr (n,m,u)) (.inr (n,l,m)) (c m != 0) = .inr (n,m,u) := by
          simp [answer, he]
        have hq := Dialogue.query hc (test := fun m => c m != 0) (h' ▸ ih m u)
        simpa [bisectQ, h, m, show c ((l+u)/2) = 0 from he] using hq
      · have h' : answer (C := Search) (.inr (n,m,u)) (.inr (n,l,m)) (c m != 0) = .inr (n,l,m) := by
          simp [answer, he]
        have hq := Dialogue.query hc (test := fun m => c m != 0) (h' ▸ ih l m)
        simpa [bisectQ, h, m, show c ((l+u)/2) ≠ 0 from he] using hq

theorem recover_dialogue (c : ℕ → ℕ) (M : ℕ) :
    Dialogue (prefixCommand M (Nat.clog 2 M)) (fun m => c m != 0) (.inl (Nat.clog 2 M + 1, 1))
      (recoverQ c M).1 (recover c M) := by
  let K := Nat.clog 2 M
  have hd : ∀ n t, let d := dbl c M n t
      Dialogue (prefixCommand M K) (fun m => c m != 0) (.inl (n, Lseq M t))
        (d.1 + (recoverAux c M d.2).1) ((recoverAux c M d.2).2.map (· - 1)) := by
    intro n
    induction n with
    | zero =>
      intro t
      simpa [dbl, recoverAux] using (Dialogue.halt (command := prefixCommand M K)
        (test := fun m => c m != 0) (s := .inl (0,Lseq M t)) (r := none) (by simp [prefixCommand]))
    | succ n ih =>
      intro t
      let L := Lseq M t
      have hc : prefixCommand M K (.inl (n+1,L)) =
          .inr (L, .inl (n, Lseq M (t+1)), .inr (K,0,L)) := by simp [prefixCommand, L, Lseq]
      by_cases he : c L = 0
      · have h' : answer (C := Search) (.inl (n,Lseq M (t+1))) (.inr (K,0,L)) (c L != 0) =
            .inl (n,Lseq M (t+1)) := by simp [answer, he]
        have hq := Dialogue.query hc (test := fun m => c m != 0) (h' ▸ ih (t+1))
        simpa [dbl, show c (Lseq M t) = 0 from he, Nat.add_right_comm] using hq
      · have h' : answer (C := Search) (.inl (n,Lseq M (t+1))) (.inr (K,0,L)) (c L != 0) =
            .inr (K,0,L) := by simp [answer, he]
        have hq := Dialogue.query hc (test := fun m => c m != 0) (h' ▸ bisect_dialogue c M K K 0 L)
        simpa [dbl, recoverAux, K, show c (Lseq M t) ≠ 0 from he, Nat.add_comm] using hq
  exact hd (K + 1) 0

end DLP.Algorithm
