import Step2.Tape
import Step2.Asymp

/-!
# Step 2: the controller (correctness, termination, expected cost)

Proved here for **every** epoch family, with no hypothesis about the epochs:
* `correct`: on every tape, any output is the complete prime factorization;
* `halts_every_tape`, `halts_ae`: every run halts on every tape;
* `cost_measurable_of_finiteRead`: the total cost is measurable when every epoch reads a
  bounded tape prefix;
* `controller_cost` (phase B2): fresh epochs on independent slices, persistent trial division
  and verified recursion turn an epoch split probability `p₀` and an epoch cost
  `exp((c + η) Λ)` into the expected total cost `exp((c + η) Λ(N))`.

The cost proof uses a Lyapunov (supermartingale) potential instead of a geometric tail:
`W(a, t) = Φ (2 log a − 1) + [a < A₀] D (a² + 1 − t)`, summed over pending nodes. One controller
step lowers the expected potential by at least the expected cost of the step. Step `k` reads
only `slice ω k`, which is independent of the state after `k` steps.
-/

namespace Step2.Main

open Step2 Filter Topology MeasureTheory ProbabilityTheory

/-! ## Correctness on every tape (proved, no hypotheses) -/

/-- Controller invariant: pending cofactors times outputs is `N`; outputs are prime. -/
def Inv (N : ℕ) (s : Ctrl) : Prop :=
  (s.work.map Node.a).prod * s.out.prod = N ∧ ∀ p ∈ s.out, p.Prime

theorem inv_splitHead {N a t u : ℕ} {rest : List Node} {out : List ℕ} (hu : u ∣ a)
    (h : Inv N ⟨⟨a, t⟩ :: rest, out⟩) :
    Inv N (Ctrl.splitHead ⟨⟨a, t⟩ :: rest, out⟩ rest u a) := by
  obtain ⟨hprod, hprime⟩ := h
  refine ⟨?_, hprime⟩
  simp only [Ctrl.splitHead, List.map_cons, List.prod_cons] at hprod ⊢
  rw [← hprod, ← mul_assoc u, Nat.mul_div_cancel' hu]

theorem perfectRoot_dvd {a r : ℕ} (h : perfectRoot a = some r) : r ∣ a := by
  classical
  unfold perfectRoot at h
  split_ifs at h with hex
  · cases h
    obtain ⟨-, e, he, hre⟩ := Nat.find_spec hex
    have hd : Nat.find hex ∣ Nat.find hex ^ e := dvd_pow_self _ (by omega)
    rwa [hre] at hd

theorem ctrlStep_inv (E : EpochFamily) (ω : Tape) (k N : ℕ) (hN : 0 < N) (s : Ctrl)
    (h : Inv N s) : Inv N (ctrlStep E ω k s).1 := by
  rcases s with ⟨work, out⟩
  cases work with
  | nil => simpa [ctrlStep] using h
  | cons nd rest =>
    rcases nd with ⟨a, t⟩
    have hprod := h.1
    have hprime := h.2
    simp only [List.map_cons, List.prod_cons] at hprod
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hprod
      omega
    simp only [ctrlStep]
    by_cases h1 : a ≤ 1
    · -- a = 1: drop it
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      have : a = 1 := by omega
      subst this
      exact ⟨by simpa using hprod, hprime⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : a.Prime
    · -- a prime: output it
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      refine ⟨?_, ?_⟩
      · simp only [List.prod_cons]
        rw [← hprod]; ring
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h2
        · exact hprime p hp
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
    split
    · next r hr => exact inv_splitHead (perfectRoot_dvd hr) h
    · by_cases h3 : 1 < t ∧ t < a ∧ t ∣ a
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]; exact inv_splitHead h3.2.2 h
      rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
      split
      · next u hu =>
        by_cases h4 : 1 < u ∧ u < a ∧ u ∣ a
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h4)]; exact inv_splitHead h4.2.2 h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]; exact ⟨by simpa using hprod, hprime⟩
      · exact ⟨by simpa using hprod, hprime⟩

theorem ctrlRun_inv (E : EpochFamily) (N : ℕ) (hN : 0 < N) (ω : Tape) (k : ℕ) :
    Inv N (ctrlRun E N ω k).1 := by
  induction k with
  | zero => exact ⟨by simp [ctrlRun], by simp [ctrlRun]⟩
  | succ k ih => exact ctrlStep_inv E ω k N hN _ ih

/-- **Correctness on every tape**, for every epoch family (no hypotheses). -/
theorem correct (E : EpochFamily) (N : ℕ) (hN : 2 ≤ N) (ω : Tape) (fs : List ℕ)
    (h : output E N ω = some fs) : IsFactorization N fs := by
  classical
  unfold output at h
  split_ifs at h with hh
  cases h
  obtain ⟨hprod, hprime⟩ := ctrlRun_inv E N (by omega) ω (Nat.find hh)
  have hw := Nat.find_spec hh
  rw [hw] at hprod
  exact ⟨by simpa using hprod, hprime⟩

/-! ## All-tape termination (proved, no hypotheses) -/

/-- Node invariant: cofactor and trial divisor at least 2, divisor at most the cofactor, and at
most the least prime factor of a composite cofactor. -/
def NodeOK (nd : Node) : Prop :=
  2 ≤ nd.a ∧ 2 ≤ nd.t ∧ nd.t ≤ nd.a ∧ (¬ nd.a.Prime → nd.t ≤ nd.a.minFac)

/-- Potential: `Σ (a² + 1 − t)` over pending nodes. -/
def pot (w : List Node) : ℕ := (w.map fun nd => nd.a * nd.a + 1 - nd.t).sum

theorem nodeOK_fresh {u : ℕ} (hu : 2 ≤ u) : NodeOK ⟨u, 2⟩ :=
  ⟨hu, le_rfl, hu, fun _ => (Nat.minFac_prime (show u ≠ 1 by omega)).two_le⟩

theorem split_ok {a t u : ℕ} (ht : t ≤ a) (h1 : 1 < u) (h2 : u < a) (h3 : u ∣ a) :
    NodeOK ⟨u, 2⟩ ∧ NodeOK ⟨a / u, 2⟩ ∧
      (u * u + 1 - 2) + ((a / u) * (a / u) + 1 - 2) < a * a + 1 - t := by
  obtain ⟨v, rfl⟩ := h3
  have hdiv : u * v / u = v := Nat.mul_div_cancel_left v (by omega)
  rw [hdiv]
  have hv : 2 ≤ v := by
    rcases Nat.lt_or_ge v 2 with hv | hv
    · interval_cases v <;> omega
    · exact hv
  refine ⟨nodeOK_fresh (by omega), nodeOK_fresh hv, ?_⟩
  have hU : 4 ≤ u * u := by nlinarith
  have hV : 4 ≤ v * v := by nlinarith
  have key : u * u + v * v + u * v + 1 ≤ (u * v) * (u * v) := by nlinarith
  generalize (u * v) * (u * v) = D at *
  generalize u * u = A at *
  generalize v * v = B at *
  generalize u * v = C at *
  omega

theorem perfectRoot_spec {a r : ℕ} (h : perfectRoot a = some r) : 1 < r ∧ r < a ∧ r ∣ a := by
  classical
  unfold perfectRoot at h
  split_ifs at h with hex
  cases h
  obtain ⟨hr, e, he, hre⟩ := Nat.find_spec hex
  refine ⟨by omega, ?_, ?_⟩
  · have hp : Nat.find hex ^ 1 < Nat.find hex ^ e := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [pow_one, hre] at hp
    exact hp
  · have hd : Nat.find hex ∣ Nat.find hex ^ e := dvd_pow_self _ (by omega)
    rwa [hre] at hd

theorem pot_cons (nd : Node) (w : List Node) : pot (nd :: w) = (nd.a * nd.a + 1 - nd.t) + pot w := by
  simp [pot]

theorem ctrlStep_pot (E : EpochFamily) (ω : Tape) (k : ℕ) (s : Ctrl)
    (hok : ∀ nd ∈ s.work, NodeOK nd) (hne : s.work ≠ []) :
    (∀ nd ∈ (ctrlStep E ω k s).1.work, NodeOK nd) ∧ pot (ctrlStep E ω k s).1.work < pot s.work := by
  rcases s with ⟨work, out⟩
  cases work with
  | nil => exact absurd rfl hne
  | cons nd rest =>
    rcases nd with ⟨a, t⟩
    have hnd : NodeOK ⟨a, t⟩ := hok _ (by simp)
    have hrest : ∀ x ∈ rest, NodeOK x := fun x hx => hok x (by simp [hx])
    obtain ⟨ha2, ht2, hta, hmin⟩ := hnd
    dsimp only at ha2 ht2 hta hmin
    have hpos : 0 < a * a + 1 - t := by
      have : t ≤ a * a := le_trans hta (Nat.le_mul_self a)
      omega
    -- the common shape of a verified split
    have splitCase : ∀ u, 1 < u → u < a → u ∣ a →
        (∀ x ∈ (Ctrl.splitHead ⟨⟨a, t⟩ :: rest, out⟩ rest u a).work, NodeOK x) ∧
        pot (Ctrl.splitHead ⟨⟨a, t⟩ :: rest, out⟩ rest u a).work < pot (⟨a, t⟩ :: rest) := by
      intro u h1 h2 h3
      obtain ⟨o1, o2, hlt⟩ := split_ok hta h1 h2 h3
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Ctrl.splitHead, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact o1
        · exact o2
        · exact hrest x hx
      · simp only [Ctrl.splitHead, pot_cons]
        omega
    have dropCase : (∀ x ∈ rest, NodeOK x) ∧ pot rest < pot (⟨a, t⟩ :: rest) := by
      refine ⟨hrest, ?_⟩
      rw [pot_cons]; dsimp only; omega
    simp only [ctrlStep]
    by_cases h1 : a ≤ 1
    · omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : a.Prime
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact dropCase
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
    split
    · next r hr =>
      obtain ⟨r1, r2, r3⟩ := perfectRoot_spec hr
      exact splitCase r r1 r2 r3
    · by_cases h3 : 1 < t ∧ t < a ∧ t ∣ a
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
        exact splitCase t h3.1 h3.2.1 h3.2.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
      -- the trial divisor advances: it stays at most the least prime factor
      have hmf : t ≤ a.minFac := hmin h2
      have hlt : t < a.minFac := by
        rcases Nat.lt_or_ge t a.minFac with h | h
        · exact h
        · exfalso
          have heq : t = a.minFac := le_antisymm hmf h
          apply h3
          refine ⟨by rw [heq]; exact (Nat.minFac_prime (by omega)).one_lt, ?_, by rw [heq]; exact Nat.minFac_dvd a⟩
          rw [heq]
          exact (Nat.not_prime_iff_minFac_lt ha2).mp h2
      have advance : (∀ x ∈ (⟨a, t + 1⟩ :: rest : List Node), NodeOK x) ∧
          pot (⟨a, t + 1⟩ :: rest) < pot (⟨a, t⟩ :: rest) := by
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · refine ⟨ha2, show 2 ≤ t + 1 by omega, show t + 1 ≤ a from ?_, fun _ => hlt⟩
            have := Nat.minFac_le (show 0 < a by omega)
            omega
          · exact hrest x hx
        · simp only [pot_cons]
          have : t + 1 ≤ a * a := by
            have := Nat.minFac_le (show 0 < a by omega)
            nlinarith
          omega
      split
      · next u hu =>
        by_cases h4 : 1 < u ∧ u < a ∧ u ∣ a
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h4)]
          exact splitCase u h4.1 h4.2.1 h4.2.2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
          exact advance
      · exact advance

/-- **All-tape termination**, for every epoch family (no hypotheses): the potential
`Σ (a² + 1 − t)` strictly decreases at every step while work remains. -/
theorem halts_every_tape (E : EpochFamily) (N : ℕ) (hN : 2 ≤ N) (ω : Tape) : Halts E N ω := by
  by_contra hne
  have hall : ∀ k, (ctrlRun E N ω k).1.work ≠ [] := fun k hk => hne ⟨k, hk⟩
  have hdec : ∀ k, (∀ nd ∈ (ctrlRun E N ω k).1.work, NodeOK nd) ∧
      pot (ctrlRun E N ω k).1.work + k ≤ pot [⟨N, 2⟩] := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, by simp [ctrlRun]⟩
      intro nd hnd
      simp only [ctrlRun, List.mem_cons, List.not_mem_nil, or_false] at hnd
      subst hnd
      exact nodeOK_fresh hN
    | succ k ih =>
      obtain ⟨hok, hle⟩ := ih
      obtain ⟨hok', hlt⟩ := ctrlStep_pot E ω k _ hok (hall k)
      exact ⟨hok', by simp only [ctrlRun]; omega⟩
  have := (hdec (pot [⟨N, 2⟩] + 1)).2
  omega

theorem halts_ae (E : EpochFamily) (N : ℕ) (hN : 2 ≤ N) :
    ∀ᵐ ω ∂coinMeasure, Halts E N ω :=
  Filter.Eventually.of_forall fun ω => halts_every_tape E N hN ω

/-! ## Reachable states and the cost as a supremum -/

theorem ctrlStep_nil (E : EpochFamily) (ω : Tape) (k : ℕ) (s : Ctrl) (h : s.work = []) :
    ctrlStep E ω k s = (s, []) := by
  rcases s with ⟨w, o⟩
  simp only at h
  subst h
  rfl

theorem ctrlRun_nodeOK (E : EpochFamily) (N : ℕ) (hN : 2 ≤ N) (ω : Tape) (k : ℕ) :
    ∀ nd ∈ (ctrlRun E N ω k).1.work, NodeOK nd := by
  induction k with
  | zero =>
    intro nd hnd
    simp only [ctrlRun, List.mem_cons, List.not_mem_nil, or_false] at hnd
    subst hnd
    exact nodeOK_fresh hN
  | succ k ih =>
    by_cases hne : (ctrlRun E N ω k).1.work = []
    · intro nd hnd
      simp only [ctrlRun, ctrlStep_nil E ω k _ hne] at hnd
      exact ih nd hnd
    · exact (ctrlStep_pot E ω k _ ih hne).1

theorem ctrlRun_le (E : EpochFamily) (N : ℕ) (hN : 2 ≤ N) (ω : Tape) (k : ℕ) :
    ∀ nd ∈ (ctrlRun E N ω k).1.work, nd.a ≤ N := by
  intro nd hnd
  obtain ⟨hprod, -⟩ := ctrlRun_inv E N (by omega) ω k
  have hd : nd.a ∣ N := by
    rw [← hprod]
    exact Dvd.dvd.mul_right (List.dvd_prod (List.mem_map_of_mem hnd)) _
  exact Nat.le_of_dvd (by omega) hd

theorem ctrlRun_stop (E : EpochFamily) (N : ℕ) (ω : Tape) (k : ℕ)
    (h : (ctrlRun E N ω k).1.work = []) : ∀ j, ctrlRun E N ω (k + j) = ctrlRun E N ω k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    show ctrlRun E N ω ((k + j) + 1) = _
    have h' : (ctrlRun E N ω (k + j)).1.work = [] := by rw [ih]; exact h
    simp only [ctrlRun, ctrlStep_nil E ω (k + j) _ h']
    rw [ih]
    simp [Bill.total]

theorem ctrlRun_cost_mono (E : EpochFamily) (N : ℕ) (ω : Tape) :
    Monotone fun k => (ctrlRun E N ω k).2 := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [ctrlRun]
  omega

theorem totalCost_eq_iSup (E : EpochFamily) (N : ℕ) (hN : 2 ≤ N) (ω : Tape) :
    ((totalCost E N ω : ℕ∞) : ENNReal) = ⨆ k, ((ctrlRun E N ω k).2 : ENNReal) := by
  classical
  have hh := halts_every_tape E N hN ω
  unfold totalCost
  rw [dif_pos hh]
  apply le_antisymm
  · exact le_iSup_of_le (Nat.find hh) (by simp)
  · apply iSup_le
    intro k
    rcases le_total k (Nat.find hh) with hk | hk
    · simpa using ctrlRun_cost_mono E N ω hk
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [ctrlRun_stop E N ω _ (Nat.find_spec hh) j]
      simp

/-! ## The state space and the step function -/

instance : Countable Node := by
  have : Function.Injective (fun nd : Node => (nd.a, nd.t)) := by
    rintro ⟨a, t⟩ ⟨a', t'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  exact this.countable

instance : Countable Ctrl := by
  have : Function.Injective (fun s : Ctrl => (s.work, s.out)) := by
    rintro ⟨w, o⟩ ⟨w', o'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  exact this.countable

instance : MeasurableSpace Ctrl := ⊤

instance : MeasurableSingletonClass Ctrl := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- A tape whose slice 0 is `τ`. -/
def embed (τ : Tape) : Tape := fun j => τ (Nat.unpair j).2

theorem slice_embed (τ : Tape) : slice (embed τ) 0 = τ := by
  funext i
  simp [slice, embed]

/-- One controller step as a function of the step's own sub-tape. -/
noncomputable def stepT (E : EpochFamily) (s : Ctrl) (τ : Tape) : Ctrl × Bill :=
  ctrlStep E (embed τ) 0 s

theorem ctrlStep_eq_stepT (E : EpochFamily) (ω : Tape) (k : ℕ) (s : Ctrl) :
    ctrlStep E ω k s = stepT E s (slice ω k) := by
  unfold stepT ctrlStep
  simp only [slice_embed]

theorem stepT_dependsOn (E : EpochFamily) (hread : ∀ a, (E a).FiniteRead) (s : Ctrl) :
    ∃ n, DependsOn (stepT E s) n := by
  rcases s with ⟨work, out⟩
  cases work with
  | nil => exact ⟨0, fun τ τ' _ => by simp [stepT, ctrlStep]⟩
  | cons nd rest =>
    rcases nd with ⟨a, t⟩
    obtain ⟨n, hn⟩ := hread a 0
    refine ⟨n, fun τ τ' h => ?_⟩
    have := hn τ τ' h
    simp only [stepT, ctrlStep, slice_embed, this]

/-- The full step on (state, cumulative cost). -/
noncomputable def Fstep (E : EpochFamily) (p : (Ctrl × ℕ) × Tape) : Ctrl × ℕ :=
  ((stepT E p.1.1 p.2).1, p.1.2 + (stepT E p.1.1 p.2).2.total)

theorem measurable_Fstep (E : EpochFamily) (hread : ∀ a, (E a).FiniteRead) :
    Measurable (Fstep E) :=
  measurable_from_prod_countable_right fun y => by
    obtain ⟨n, hn⟩ := stepT_dependsOn E hread y.1
    refine DependsOn.measurable (n := n) ?_
    intro τ τ' h
    simp only [Fstep, hn τ τ' h]

theorem ctrlRun_succ_eq (E : EpochFamily) (N : ℕ) (ω : Tape) (k : ℕ) :
    ctrlRun E N ω (k + 1) = Fstep E (ctrlRun E N ω k, slice ω k) := by
  simp only [ctrlRun, Fstep, ctrlStep_eq_stepT]

/-! ## The past of the controller and the independence of the next slice -/

set_option warn.classDefReducibility false in
/-- The σ-algebra of slices `0, …, k-1`. -/
def mPast (k : ℕ) : MeasurableSpace Tape :=
  ⨆ j ∈ Set.Iio k, MeasurableSpace.comap (fun ω : Tape => slice ω j) inferInstance

theorem mPast_le (k : ℕ) : mPast k ≤ (inferInstance : MeasurableSpace Tape) :=
  iSup₂_le fun j _ => (measurable_slice j).comap_le

theorem mPast_mono {k k' : ℕ} (h : k ≤ k') : mPast k ≤ mPast k' :=
  iSup₂_mono' fun j hj => ⟨j, lt_of_lt_of_le hj h, le_rfl⟩

theorem slice_le_mPast {j k : ℕ} (h : j < k) :
    MeasurableSpace.comap (fun ω : Tape => slice ω j) inferInstance ≤ mPast k :=
  le_iSup₂ (f := fun j (_ : j ∈ Set.Iio k) =>
    MeasurableSpace.comap (fun ω : Tape => slice ω j) inferInstance) j h

theorem measurable_Y (E : EpochFamily) (hread : ∀ a, (E a).FiniteRead) (N : ℕ) :
    ∀ k, Measurable[mPast k] (fun ω => ctrlRun E N ω k)
  | 0 => by
    simp only [ctrlRun]
    exact @measurable_const _ _ _ (mPast 0) _
  | k + 1 => by
    have h1 : Measurable[mPast (k + 1)] (fun ω => ctrlRun E N ω k) :=
      (measurable_Y E hread N k).mono (mPast_mono (Nat.le_succ k)) le_rfl
    have h2 : Measurable[mPast (k + 1)] (fun ω => slice ω k) :=
      (comap_measurable _).mono (slice_le_mPast (Nat.lt_succ_self k)) le_rfl
    have h3 := (measurable_Fstep E hread).comp (h1.prodMk h2)
    have : (fun ω => ctrlRun E N ω (k + 1)) =
        Fstep E ∘ (fun ω => (ctrlRun E N ω k, slice ω k)) :=
      funext fun ω => ctrlRun_succ_eq E N ω k
    rw [this]
    exact h3

theorem indep_past (k : ℕ) :
    Indep (mPast k) (MeasurableSpace.comap (fun ω : Tape => slice ω k) inferInstance)
      coinMeasure := by
  have h := (iIndepFun_iff_iIndep _ _ _).1 iIndepFun_slice
  have h2 := indep_iSup_of_disjoint (fun j => (measurable_slice j).comap_le) h
    (S := Set.Iio k) (T := {k}) (by simp)
  exact indep_of_indep_of_le_right h2 (le_iSup₂ (f := fun j (_ : j ∈ ({k} : Set ℕ)) =>
    MeasurableSpace.comap (fun ω : Tape => slice ω j) inferInstance) k rfl)

/-- The expectation of a function of the state after `k` steps and of slice `k` integrates
slice `k` out first (independence and `slice k ∼ coinMeasure`). -/
theorem lintegral_step (E : EpochFamily) (hread : ∀ a, (E a).FiniteRead) (N k : ℕ)
    (h : (Ctrl × ℕ) × Tape → ENNReal) (hh : Measurable h) :
    ∫⁻ ω, h (ctrlRun E N ω k, slice ω k) ∂coinMeasure =
      ∫⁻ ω, (∫⁻ τ, h (ctrlRun E N ω k, τ) ∂coinMeasure) ∂coinMeasure := by
  have hY : Measurable (fun ω => ctrlRun E N ω k) :=
    (measurable_Y E hread N k).mono (mPast_le k) le_rfl
  have hind : IndepFun (fun ω => ctrlRun E N ω k) (fun ω => slice ω k) coinMeasure :=
    (IndepFun_iff_Indep _ _ _).2
      (indep_of_indep_of_le_left (indep_past k) (measurable_Y E hread N k).comap_le)
  have hmap : coinMeasure.map (fun ω => (ctrlRun E N ω k, slice ω k)) =
      (coinMeasure.map fun ω => ctrlRun E N ω k).prod coinMeasure := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable
      (measurable_slice k).aemeasurable).1 hind, map_slice]
  rw [← lintegral_map hh (hY.prodMk (measurable_slice k)), hmap,
    lintegral_prod _ hh.aemeasurable, lintegral_map (measurable_of_countable _) hY]

/-- Measurability of the total cost when every epoch reads a bounded prefix (phase B1). -/
theorem cost_measurable_of_finiteRead (E : EpochFamily) (hread : ∀ a, (E a).FiniteRead)
    (N : ℕ) : Measurable fun ω => ((totalCost E N ω : ℕ∞) : ENNReal) := by
  classical
  have hY : ∀ k, Measurable (fun ω => ctrlRun E N ω k) := fun k =>
    (measurable_Y E hread N k).mono (mPast_le k) le_rfl
  -- the cost is the infimum over steps of "cost if halted at step k, else ⊤"
  have heq : (fun ω => ((totalCost E N ω : ℕ∞) : ENNReal)) = fun ω =>
      ⨅ k, (if (ctrlRun E N ω k).1.work = [] then ((ctrlRun E N ω k).2 : ENNReal) else ⊤) := by
    funext ω
    unfold totalCost
    by_cases hh : Halts E N ω
    · rw [dif_pos hh]
      apply le_antisymm
      · apply le_iInf
        intro k
        split_ifs with hk
        · have hle : Nat.find hh ≤ k := Nat.find_min' hh hk
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [ctrlRun_stop E N ω _ (Nat.find_spec hh) j]
          simp
        · exact le_top
      · exact iInf_le_of_le (Nat.find hh) (by rw [if_pos (Nat.find_spec hh)]; simp)
    · rw [dif_neg hh]
      symm
      rw [ENat.toENNReal_top, iInf_eq_top]
      intro k
      rw [if_neg fun hk => hh ⟨k, hk⟩]
  rw [heq]
  exact Measurable.iInf fun k => (measurable_of_countable
    (fun y : Ctrl × ℕ => if y.1.work = [] then (y.2 : ENNReal) else ⊤)).comp (hY k)

/-! ## The potential -/

/-- Real weight of a node: `Φ (2 log a − 1) + [a < A₀] D (a² + 1 − t)`. -/
noncomputable def wR (Φ : ℝ) (A0 D : ℕ) (nd : Node) : ℝ :=
  Φ * (2 * Real.log nd.a - 1) +
    (if nd.a < A0 then ((D * (nd.a * nd.a + 1 - nd.t) : ℕ) : ℝ) else 0)

/-- Guaranteed potential drop of a step at a node: `D` below `A₀`, `Φ₁` above. -/
noncomputable def gapR (Φ₁ : ℝ) (A0 D : ℕ) (a : ℕ) : ℝ := if a < A0 then (D : ℝ) else Φ₁

/-- The potential of a state: the sum of the node weights. -/
noncomputable def Vp (Φ : ℝ) (A0 D : ℕ) (s : Ctrl) : ENNReal :=
  (s.work.map fun nd => ENNReal.ofReal (wR Φ A0 D nd)).sum

theorem two_log_sub_one_nonneg {a : ℕ} (ha : 2 ≤ a) : 0 ≤ 2 * Real.log a - 1 := by
  have h2 : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) (by exact_mod_cast ha)
  have := Real.log_two_gt_d9
  linarith

theorem wR_nonneg {Φ : ℝ} (hΦ : 0 ≤ Φ) (A0 D : ℕ) {nd : Node} (ha : 2 ≤ nd.a) :
    0 ≤ wR Φ A0 D nd := by
  unfold wR
  have := two_log_sub_one_nonneg ha
  have : 0 ≤ (if nd.a < A0 then ((D * (nd.a * nd.a + 1 - nd.t) : ℕ) : ℝ) else 0) := by
    split_ifs <;> positivity
  positivity

theorem gapR_nonneg {Φ₁ : ℝ} (h : 0 ≤ Φ₁) (A0 D a : ℕ) : 0 ≤ gapR Φ₁ A0 D a := by
  unfold gapR; split_ifs <;> first | positivity | exact h

/-- A verified split lowers the weight by the gap. -/
theorem wR_split {Φ₁ : ℝ} (hΦ₁ : 0 ≤ Φ₁) {A0 D a t u : ℕ} (ht : t ≤ a) (h1 : 1 < u) (h2 : u < a)
    (h3 : u ∣ a) :
    wR (Φ₁ + 2 * D * A0 ^ 2) A0 D ⟨u, 2⟩ + wR (Φ₁ + 2 * D * A0 ^ 2) A0 D ⟨a / u, 2⟩ +
      gapR Φ₁ A0 D a ≤ wR (Φ₁ + 2 * D * A0 ^ 2) A0 D ⟨a, t⟩ := by
  obtain ⟨-, -, hlt⟩ := split_ok ht h1 h2 h3
  obtain ⟨v, rfl⟩ := h3
  have hdiv : u * v / u = v := Nat.mul_div_cancel_left v (by omega)
  rw [hdiv] at hlt ⊢
  have hv : 2 ≤ v := by
    rcases Nat.lt_or_ge v 2 with hv | hv
    · interval_cases v <;> omega
    · exact hv
  have hvlt : v < u * v := by nlinarith
  have hlog : Real.log ((u * v : ℕ) : ℝ) = Real.log u + Real.log v := by
    push_cast
    exact Real.log_mul (by positivity) (by positivity)
  set Φ := Φ₁ + 2 * D * A0 ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  unfold wR gapR
  simp only
  rw [hlog]
  -- the logarithmic part: L(u) + L(v) + 1 = L(uv)
  have hL : Φ * (2 * Real.log u - 1) + Φ * (2 * Real.log v - 1) + Φ =
      Φ * (2 * (Real.log u + Real.log v) - 1) := by ring
  have hlt' : ((u * u + 1 - 2 : ℕ) : ℝ) + ((v * v + 1 - 2 : ℕ) : ℝ) + 1 ≤
      ((u * v * (u * v) + 1 - t : ℕ) : ℝ) := by exact_mod_cast hlt
  have hD0 : (0 : ℝ) ≤ D := by positivity
  by_cases hA : u * v < A0
  · have hu : u < A0 := by omega
    have hv' : v < A0 := by omega
    simp only [if_pos hA, if_pos hu, if_pos hv']
    push_cast [Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left hlt' hD0
    rw [show u * u + 1 - 2 = u * u - 1 by omega, show v * v + 1 - 2 = v * v - 1 by omega] at this
    nlinarith
  · simp only [if_neg hA]
    have hbound : ∀ w : ℕ, (if w < A0 then ((D * (w * w + 1 - 2) : ℕ) : ℝ) else 0) ≤
        D * A0 ^ 2 := by
      intro w
      split_ifs with hw
      · have : w * w + 1 - 2 ≤ A0 ^ 2 := by
          have : w * w ≤ A0 * A0 := Nat.mul_le_mul hw.le hw.le
          rw [sq]; omega
        push_cast [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) hD0
      · positivity
    have := hbound u
    have := hbound v
    nlinarith

/-- An unsuccessful epoch below `A₀` advances the trial divisor and lowers the weight by `D`. -/
theorem wR_advance {Φ : ℝ} {A0 D a t : ℕ} (hA : a < A0) (ht : t < a) :
    wR Φ A0 D ⟨a, t + 1⟩ + D = wR Φ A0 D ⟨a, t⟩ := by
  unfold wR
  simp only [if_pos hA]
  have : a * a + 1 - t = (a * a + 1 - (t + 1)) + 1 := by
    have : t < a * a + 1 := by nlinarith
    omega
  rw [this]
  push_cast
  ring

/-- Above `A₀` the weight does not depend on the trial divisor. -/
theorem wR_advance_big {Φ : ℝ} {A0 D a t : ℕ} (hA : ¬ a < A0) :
    wR Φ A0 D ⟨a, t + 1⟩ = wR Φ A0 D ⟨a, t⟩ := by
  unfold wR; simp only [if_neg hA]

/-- A node pays at least its gap. -/
theorem gapR_le_wR {Φ₁ : ℝ} (hΦ₁ : 0 ≤ Φ₁) {A0 D a t : ℕ} (h16 : 16 ≤ A0) (ha : 2 ≤ a)
    (ht : t ≤ a) : gapR Φ₁ A0 D a ≤ wR (Φ₁ + 2 * D * A0 ^ 2) A0 D ⟨a, t⟩ := by
  unfold gapR wR
  simp only
  have hL := two_log_sub_one_nonneg ha
  have hΦ0 : 0 ≤ Φ₁ + 2 * D * A0 ^ 2 := by positivity
  split_ifs with hA
  · have h1 : 1 ≤ a * a + 1 - t := by
      have : t ≤ a * a := le_trans ht (Nat.le_mul_self a)
      omega
    have : (D : ℝ) ≤ ((D * (a * a + 1 - t) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right D h1
    nlinarith [mul_nonneg hΦ0 hL]
  · have h16' : (16 : ℝ) ≤ a := by exact_mod_cast (le_trans h16 (not_lt.mp hA))
    have : 1 ≤ 2 * Real.log a - 1 := by
      have := log_ge_one_of_ge_three (by linarith : (3 : ℝ) ≤ a)
      linarith
    have hD : (0 : ℝ) ≤ 2 * D * A0 ^ 2 := by positivity
    nlinarith

/-! ## The step at a node, case by case -/

section StepCases

variable (E : EpochFamily) (a t : ℕ) (rest : List Node) (out : List ℕ) (τ : Tape)

/-- The control bill of a step. -/
def cBill (a : ℕ) : Bill := [(.sub .control, controlCharge a)]

theorem stepT_prime (h1 : ¬ a ≤ 1) (h2 : a.Prime) :
    stepT E ⟨⟨a, t⟩ :: rest, out⟩ τ = (⟨rest, a :: out⟩, cBill a) := by
  simp [stepT, ctrlStep, h1, h2, cBill]

theorem stepT_root (h1 : ¬ a ≤ 1) (h2 : ¬ a.Prime) {r : ℕ} (hr : perfectRoot a = some r) :
    stepT E ⟨⟨a, t⟩ :: rest, out⟩ τ = (⟨⟨r, 2⟩ :: ⟨a / r, 2⟩ :: rest, out⟩, cBill a) := by
  simp [stepT, ctrlStep, h1, h2, hr, cBill, Ctrl.splitHead]

theorem stepT_trial (h1 : ¬ a ≤ 1) (h2 : ¬ a.Prime) (hr : perfectRoot a = none)
    (h3 : 1 < t ∧ t < a ∧ t ∣ a) :
    stepT E ⟨⟨a, t⟩ :: rest, out⟩ τ = (⟨⟨t, 2⟩ :: ⟨a / t, 2⟩ :: rest, out⟩, cBill a) := by
  simp [stepT, ctrlStep, h1, h2, hr, h3, cBill, Ctrl.splitHead]

/-- A verified proposal. -/
def Verified (a : ℕ) (x : Option ℕ) : Prop := ∃ u, x = some u ∧ 1 < u ∧ u < a ∧ u ∣ a

open Classical in
theorem stepT_epoch (h1 : ¬ a ≤ 1) (h2 : ¬ a.Prime) (hr : perfectRoot a = none)
    (h3 : ¬ (1 < t ∧ t < a ∧ t ∣ a)) :
    (stepT E ⟨⟨a, t⟩ :: rest, out⟩ τ).2.total = controlCharge a + (E a τ 0).bill.total ∧
    (stepT E ⟨⟨a, t⟩ :: rest, out⟩ τ).1.work =
      (if h : Verified a (E a τ 0).val then
        ⟨Classical.choose h, 2⟩ :: ⟨a / Classical.choose h, 2⟩ :: rest
      else ⟨a, t + 1⟩ :: rest) := by
  have hb : ∀ b : Bill, (cBill a ++ b).total = controlCharge a + b.total := by
    intro b; simp [cBill, Bill.total]
  simp only [stepT, ctrlStep, slice_embed, if_neg h1, if_neg h2, hr, if_neg h3]
  rcases hE : (E a τ 0).val with _ | u
  · have : ¬ Verified a (E a τ 0).val := by rintro ⟨u, hu, -⟩; rw [hE] at hu; cases hu
    rw [hE] at this
    simp only [dif_neg this]
    exact ⟨hb _, by first | trivial | rfl⟩
  · by_cases hv : 1 < u ∧ u < a ∧ u ∣ a
    · have hV : Verified a (some u) := ⟨u, rfl, hv⟩
      have hc : Classical.choose hV = u := by
        obtain ⟨h, -⟩ := Classical.choose_spec hV
        exact (Option.some.inj h).symm
      simp only [if_pos hv, dif_pos hV, hc]
      exact ⟨hb _, by first | trivial | rfl⟩
    · have : ¬ Verified a (some u) := by
        rintro ⟨u', hu', hv'⟩; cases hu'; exact hv hv'
      simp only [if_neg hv, dif_neg this]
      exact ⟨hb _, by first | trivial | rfl⟩

end StepCases

/-! ## The drift inequality -/

theorem Vp_cons (Φ : ℝ) (A0 D : ℕ) (nd : Node) (rest : List Node) (out : List ℕ) :
    Vp Φ A0 D ⟨nd :: rest, out⟩ = ENNReal.ofReal (wR Φ A0 D nd) + Vp Φ A0 D ⟨rest, out⟩ := by
  simp [Vp]

theorem Vp_work (Φ : ℝ) (A0 D : ℕ) (s : Ctrl) (out : List ℕ) :
    Vp Φ A0 D s = Vp Φ A0 D ⟨s.work, out⟩ := rfl

open Classical in
/-- One controller step lowers the expected potential by at least its expected cost. -/
theorem drift (E : EpochFamily) (hread : ∀ a, (E a).FiniteRead) {Φ₁ : ℝ} (hΦ₁ : 0 ≤ Φ₁)
    {A0 D N : ℕ} (h16 : 16 ≤ A0)
    (hsmall : ∀ a < A0, ∀ τ, controlCharge a + (E a τ 0).bill.total ≤ D)
    (hCbig : ∀ a, A0 ≤ a → a ≤ N → (controlCharge a : ℝ) ≤ Φ₁)
    (hbig : ∀ a, A0 ≤ a → a ≤ N → ¬ a.Prime → Odd a → perfectRoot a = none →
      (controlCharge a : ENNReal) + Prog.expect (E a) (fun o => (o.bill.total : ENNReal)) ≤
        ENNReal.ofReal Φ₁ * Prog.prob (E a) (Verified a))
    (s : Ctrl) (hok : ∀ nd ∈ s.work, NodeOK nd) (hle : ∀ nd ∈ s.work, nd.a ≤ N) :
    ∫⁻ τ, (((stepT E s τ).2.total : ENNReal) + Vp (Φ₁ + 2 * D * A0 ^ 2) A0 D (stepT E s τ).1)
        ∂coinMeasure ≤ Vp (Φ₁ + 2 * D * A0 ^ 2) A0 D s := by
  set Φ := Φ₁ + 2 * D * A0 ^ 2 with hΦdef
  have hΦ0 : 0 ≤ Φ := by positivity
  -- integrate a pointwise bound
  have hpt : ∀ f : Tape → ENNReal, (∀ τ, f τ ≤ Vp Φ A0 D s) →
      ∫⁻ τ, f τ ∂coinMeasure ≤ Vp Φ A0 D s := by
    intro f hf
    calc ∫⁻ τ, f τ ∂coinMeasure ≤ ∫⁻ _, Vp Φ A0 D s ∂coinMeasure := lintegral_mono hf
      _ = Vp Φ A0 D s := by simp
  rcases s with ⟨work, out⟩
  cases work with
  | nil => exact hpt _ fun τ => by simp [stepT, ctrlStep, Vp, Bill.total]
  | cons nd rest =>
    rcases nd with ⟨a, t⟩
    obtain ⟨ha2, ht2, hta, hmin⟩ := hok _ List.mem_cons_self
    dsimp only at ha2 ht2 hta hmin
    have haN : a ≤ N := hle _ List.mem_cons_self
    have h1 : ¬ a ≤ 1 := by omega
    set Vr := Vp Φ A0 D ⟨rest, out⟩
    rw [Vp_cons]
    have hgap0 := gapR_nonneg hΦ₁ A0 D a
    -- the control charge is at most the gap
    have hCgap : (controlCharge a : ENNReal) ≤ ENNReal.ofReal (gapR Φ₁ A0 D a) := by
      rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      unfold gapR
      split_ifs with hA
      · exact_mod_cast le_trans (Nat.le_add_right _ _) (hsmall a hA (fun _ => false))
      · exact hCbig a (not_lt.mp hA) haN
    have hgapW : ENNReal.ofReal (gapR Φ₁ A0 D a) ≤ ENNReal.ofReal (wR Φ A0 D ⟨a, t⟩) :=
      ENNReal.ofReal_le_ofReal (gapR_le_wR hΦ₁ h16 ha2 hta)
    -- a verified split, in `ENNReal`
    have hsplitE : ∀ u, 1 < u → u < a → u ∣ a →
        ENNReal.ofReal (wR Φ A0 D ⟨u, 2⟩) + ENNReal.ofReal (wR Φ A0 D ⟨a / u, 2⟩) +
          ENNReal.ofReal (gapR Φ₁ A0 D a) ≤ ENNReal.ofReal (wR Φ A0 D ⟨a, t⟩) := by
      intro u hu1 hu2 hu3
      have hv2 : 2 ≤ a / u := by
        obtain ⟨v, rfl⟩ := hu3
        rw [Nat.mul_div_cancel_left v (by omega)]
        rcases Nat.lt_or_ge v 2 with hv | hv
        · interval_cases v <;> omega
        · exact hv
      rw [← ENNReal.ofReal_add (wR_nonneg hΦ0 A0 D (show 2 ≤ u by omega))
          (wR_nonneg hΦ0 A0 D hv2),
        ← ENNReal.ofReal_add (add_nonneg (wR_nonneg hΦ0 A0 D (show 2 ≤ u by omega))
          (wR_nonneg hΦ0 A0 D hv2)) hgap0]
      exact ENNReal.ofReal_le_ofReal (wR_split hΦ₁ hta hu1 hu2 hu3)
    -- deterministic splits
    have hdet : ∀ u, 1 < u → u < a → u ∣ a →
        ((cBill a).total : ENNReal) + Vp Φ A0 D ⟨⟨u, 2⟩ :: ⟨a / u, 2⟩ :: rest, out⟩ ≤
          ENNReal.ofReal (wR Φ A0 D ⟨a, t⟩) + Vr := by
      intro u hu1 hu2 hu3
      rw [Vp_cons, Vp_cons]
      have hc : ((cBill a).total : ENNReal) = controlCharge a := by simp [cBill, Bill.total]
      rw [hc]
      calc (controlCharge a : ENNReal) + (ENNReal.ofReal (wR Φ A0 D ⟨u, 2⟩) +
            (ENNReal.ofReal (wR Φ A0 D ⟨a / u, 2⟩) + Vr))
          = (ENNReal.ofReal (wR Φ A0 D ⟨u, 2⟩) + ENNReal.ofReal (wR Φ A0 D ⟨a / u, 2⟩) +
              controlCharge a) + Vr := by ring
        _ ≤ (ENNReal.ofReal (wR Φ A0 D ⟨u, 2⟩) + ENNReal.ofReal (wR Φ A0 D ⟨a / u, 2⟩) +
              ENNReal.ofReal (gapR Φ₁ A0 D a)) + Vr := by gcongr
        _ ≤ ENNReal.ofReal (wR Φ A0 D ⟨a, t⟩) + Vr := by gcongr; exact hsplitE u hu1 hu2 hu3
    by_cases h2 : a.Prime
    · refine hpt _ fun τ => ?_
      rw [stepT_prime E a t rest out τ h1 h2]
      have hc : ((cBill a).total : ENNReal) = controlCharge a := by simp [cBill, Bill.total]
      rw [hc, Vp_cons]
      exact add_le_add (le_trans hCgap hgapW) le_rfl
    cases hr : perfectRoot a with
    | some r =>
      obtain ⟨r1, r2, r3⟩ := perfectRoot_spec hr
      refine hpt _ fun τ => ?_
      rw [stepT_root E a t rest out τ h1 h2 hr]
      exact hdet r r1 r2 r3
    | none =>
    by_cases h3 : 1 < t ∧ t < a ∧ t ∣ a
    · refine hpt _ fun τ => ?_
      rw [stepT_trial E a t rest out τ h1 h2 hr h3]
      exact hdet t h3.1 h3.2.1 h3.2.2
    -- an epoch runs: the trial divisor is below `a`, and `a` is odd
    have hmf : t ≤ a.minFac := hmin h2
    have hmlt : a.minFac < a := (Nat.not_prime_iff_minFac_lt ha2).mp h2
    have hta' : t < a := lt_of_le_of_lt hmf hmlt
    have hodd : Odd a := by
      rcases Nat.even_or_odd a with he | ho
      · exfalso
        have h2d : 2 ∣ a := even_iff_two_dvd.mp he
        have : a.minFac = 2 := (Nat.minFac_eq_two_iff a).mpr h2d
        exact h3 ⟨by omega, by omega, by rw [show t = 2 by omega]; exact h2d⟩
      · exact ho
    have hep := stepT_epoch E a t rest out
    have hnext : ∀ τ, Vp Φ A0 D (stepT E ⟨⟨a, t⟩ :: rest, out⟩ τ).1 =
        (if h : Verified a (E a τ 0).val then
          ENNReal.ofReal (wR Φ A0 D ⟨Classical.choose h, 2⟩) +
            ENNReal.ofReal (wR Φ A0 D ⟨a / Classical.choose h, 2⟩)
        else ENNReal.ofReal (wR Φ A0 D ⟨a, t + 1⟩)) + Vr := by
      intro τ
      rw [Vp_work Φ A0 D _ out, (hep τ h1 h2 hr h3).2]
      split_ifs <;> simp [Vp_cons, Vr, add_assoc]
    have hsplitV : ∀ τ (h : Verified a (E a τ 0).val),
        ENNReal.ofReal (wR Φ A0 D ⟨Classical.choose h, 2⟩) +
          ENNReal.ofReal (wR Φ A0 D ⟨a / Classical.choose h, 2⟩) +
            ENNReal.ofReal (gapR Φ₁ A0 D a) ≤ ENNReal.ofReal (wR Φ A0 D ⟨a, t⟩) := by
      intro τ h
      obtain ⟨-, hu1, hu2, hu3⟩ := Classical.choose_spec h
      exact hsplitE _ hu1 hu2 hu3
    by_cases hA : a < A0
    · -- small cofactor: a pointwise drop of `D`
      have hg : gapR Φ₁ A0 D a = D := by simp [gapR, hA]
      refine hpt _ fun τ => ?_
      rw [(hep τ h1 h2 hr h3).1, hnext τ]
      have hcb : ((controlCharge a + (E a τ 0).bill.total : ℕ) : ENNReal) ≤ D := by
        exact_mod_cast hsmall a hA τ
      have hadv : ENNReal.ofReal (wR Φ A0 D ⟨a, t + 1⟩) + D = ENNReal.ofReal (wR Φ A0 D ⟨a, t⟩) := by
        rw [← wR_advance hA hta', ENNReal.ofReal_add (by
          have := wR_nonneg hΦ0 A0 D (nd := ⟨a, t + 1⟩) ha2
          exact this) (by positivity), ENNReal.ofReal_natCast]
      split_ifs with hv
      · have := hsplitV τ hv
        rw [hg, ENNReal.ofReal_natCast] at this
        calc ((controlCharge a + (E a τ 0).bill.total : ℕ) : ENNReal) +
              (ENNReal.ofReal (wR Φ A0 D ⟨Classical.choose hv, 2⟩) +
                ENNReal.ofReal (wR Φ A0 D ⟨a / Classical.choose hv, 2⟩) + Vr)
            ≤ (D : ENNReal) + (ENNReal.ofReal (wR Φ A0 D ⟨Classical.choose hv, 2⟩) +
                ENNReal.ofReal (wR Φ A0 D ⟨a / Classical.choose hv, 2⟩) + Vr) := by gcongr
          _ = (ENNReal.ofReal (wR Φ A0 D ⟨Classical.choose hv, 2⟩) +
                ENNReal.ofReal (wR Φ A0 D ⟨a / Classical.choose hv, 2⟩) + D) + Vr := by ring
          _ ≤ ENNReal.ofReal (wR Φ A0 D ⟨a, t⟩) + Vr := by gcongr
      · calc ((controlCharge a + (E a τ 0).bill.total : ℕ) : ENNReal) +
              (ENNReal.ofReal (wR Φ A0 D ⟨a, t + 1⟩) + Vr)
            ≤ (D : ENNReal) + (ENNReal.ofReal (wR Φ A0 D ⟨a, t + 1⟩) + Vr) := by gcongr
          _ = (ENNReal.ofReal (wR Φ A0 D ⟨a, t + 1⟩) + D) + Vr := by ring
          _ = ENNReal.ofReal (wR Φ A0 D ⟨a, t⟩) + Vr := by rw [hadv]
    · -- large cofactor: the split probability pays the expected cost
      have hg : gapR Φ₁ A0 D a = Φ₁ := by simp [gapR, hA]
      have hAa : A0 ≤ a := not_lt.mp hA
      set S : Set Tape := {τ | Verified a (E a τ 0).val} with hSdef
      have hS : MeasurableSet S :=
        measurableSet_setOf.2 ((hread a).measurable 0 (fun o => Verified a o.val))
      obtain ⟨n, hn⟩ := stepT_dependsOn E hread ⟨⟨a, t⟩ :: rest, out⟩
      have hmeas : Measurable fun τ => ((stepT E ⟨⟨a, t⟩ :: rest, out⟩ τ).2.total : ENNReal) +
          Vp Φ A0 D (stepT E ⟨⟨a, t⟩ :: rest, out⟩ τ).1 :=
        (hn.comp fun r => ((r.2.total : ENNReal) + Vp Φ A0 D r.1)).measurable
      have hbill : Measurable fun τ => ((E a τ 0).bill.total : ENNReal) :=
        (hread a).measurable 0 (fun o => (o.bill.total : ENNReal))
      set K : ENNReal := (controlCharge a : ENNReal) + (ENNReal.ofReal (wR Φ A0 D ⟨a, t⟩) + Vr)
      have hptw : ∀ τ, (((stepT E ⟨⟨a, t⟩ :: rest, out⟩ τ).2.total : ENNReal) +
          Vp Φ A0 D (stepT E ⟨⟨a, t⟩ :: rest, out⟩ τ).1) +
            S.indicator (fun _ => ENNReal.ofReal Φ₁) τ ≤ ((E a τ 0).bill.total : ENNReal) + K := by
        intro τ
        rw [(hep τ h1 h2 hr h3).1, hnext τ]
        push_cast
        split_ifs with hv
        · rw [Set.indicator_of_mem (show τ ∈ S from hv)]
          have := hsplitV τ hv
          rw [hg] at this
          calc (controlCharge a : ENNReal) + ((E a τ 0).bill.total : ENNReal) +
                (ENNReal.ofReal (wR Φ A0 D ⟨Classical.choose hv, 2⟩) +
                  ENNReal.ofReal (wR Φ A0 D ⟨a / Classical.choose hv, 2⟩) + Vr) +
                ENNReal.ofReal Φ₁
              = ((E a τ 0).bill.total : ENNReal) + ((controlCharge a : ENNReal) +
                ((ENNReal.ofReal (wR Φ A0 D ⟨Classical.choose hv, 2⟩) +
                  ENNReal.ofReal (wR Φ A0 D ⟨a / Classical.choose hv, 2⟩) +
                  ENNReal.ofReal Φ₁) + Vr)) := by ring
            _ ≤ ((E a τ 0).bill.total : ENNReal) + K := by
              simp only [K]; gcongr
        · rw [Set.indicator_of_notMem (show τ ∉ S from hv), add_zero, wR_advance_big hA]
          simp only [K]
          apply le_of_eq; ring
      have hint := lintegral_mono (μ := coinMeasure) hptw
      rw [lintegral_add_right _ ((measurable_const).indicator hS), lintegral_indicator_const hS,
        lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at hint
      have hb := hbig a hAa haN h2 hodd hr
      unfold Prog.expect Prog.prob at hb
      have hfin : ENNReal.ofReal Φ₁ * coinMeasure S ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      refine ENNReal.le_of_add_le_add_right hfin ?_
      calc ∫⁻ τ, (((stepT E ⟨⟨a, t⟩ :: rest, out⟩ τ).2.total : ENNReal) +
            Vp Φ A0 D (stepT E ⟨⟨a, t⟩ :: rest, out⟩ τ).1) ∂coinMeasure +
            ENNReal.ofReal Φ₁ * coinMeasure S
          ≤ ∫⁻ τ, ((E a τ 0).bill.total : ENNReal) ∂coinMeasure + K := hint
        _ = ((controlCharge a : ENNReal) + ∫⁻ τ, ((E a τ 0).bill.total : ENNReal) ∂coinMeasure) +
              (ENNReal.ofReal (wR Φ A0 D ⟨a, t⟩) + Vr) := by simp only [K]; ring
        _ ≤ ENNReal.ofReal Φ₁ * coinMeasure S + (ENNReal.ofReal (wR Φ A0 D ⟨a, t⟩) + Vr) := by
              gcongr
        _ = ENNReal.ofReal (wR Φ A0 D ⟨a, t⟩) + Vr + ENNReal.ofReal Φ₁ * coinMeasure S := by ring

/-! ## Telescoping -/

theorem telescope (E : EpochFamily) (hread : ∀ a, (E a).FiniteRead) {Φ₁ : ℝ} (hΦ₁ : 0 ≤ Φ₁)
    {A0 D N : ℕ} (hN : 2 ≤ N) (h16 : 16 ≤ A0)
    (hsmall : ∀ a < A0, ∀ τ, controlCharge a + (E a τ 0).bill.total ≤ D)
    (hCbig : ∀ a, A0 ≤ a → a ≤ N → (controlCharge a : ℝ) ≤ Φ₁)
    (hbig : ∀ a, A0 ≤ a → a ≤ N → ¬ a.Prime → Odd a → perfectRoot a = none →
      (controlCharge a : ENNReal) + Prog.expect (E a) (fun o => (o.bill.total : ENNReal)) ≤
        ENNReal.ofReal Φ₁ * Prog.prob (E a) (Verified a)) :
    ∀ k, ∫⁻ ω, (((ctrlRun E N ω k).2 : ENNReal) +
        Vp (Φ₁ + 2 * D * A0 ^ 2) A0 D (ctrlRun E N ω k).1) ∂coinMeasure ≤
      Vp (Φ₁ + 2 * D * A0 ^ 2) A0 D ⟨[⟨N, 2⟩], []⟩
  | 0 => by simp [ctrlRun]
  | k + 1 => by
    set Φ := Φ₁ + 2 * D * A0 ^ 2 with hΦdef
    let g : Ctrl → Tape → ENNReal := fun s τ =>
      ((stepT E s τ).2.total : ENNReal) + Vp Φ A0 D (stepT E s τ).1
    let h : (Ctrl × ℕ) × Tape → ENNReal := fun p => (p.1.2 : ENNReal) + g p.1.1 p.2
    have hg : ∀ s, Measurable (g s) := by
      intro s
      obtain ⟨n, hn⟩ := stepT_dependsOn E hread s
      exact (hn.comp fun r => ((r.2.total : ENNReal) + Vp Φ A0 D r.1)).measurable
    have hh : Measurable h := measurable_from_prod_countable_right fun y =>
      by simp only [h]; exact (hg y.1).const_add _
    have hfun : (fun ω => (((ctrlRun E N ω (k + 1)).2 : ENNReal) +
        Vp Φ A0 D (ctrlRun E N ω (k + 1)).1)) = fun ω => h (ctrlRun E N ω k, slice ω k) := by
      funext ω
      rw [ctrlRun_succ_eq]
      simp only [Fstep, h, g]
      push_cast
      ring
    rw [hfun, lintegral_step E hread N k h hh]
    calc ∫⁻ ω, (∫⁻ τ, h (ctrlRun E N ω k, τ) ∂coinMeasure) ∂coinMeasure
        ≤ ∫⁻ ω, (((ctrlRun E N ω k).2 : ENNReal) + Vp Φ A0 D (ctrlRun E N ω k).1) ∂coinMeasure := by
          apply lintegral_mono
          intro ω
          simp only [h]
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
          gcongr
          exact drift E hread hΦ₁ h16 hsmall hCbig hbig _ (ctrlRun_nodeOK E N hN ω k)
            (ctrlRun_le E N hN ω k)
      _ ≤ Vp Φ A0 D ⟨[⟨N, 2⟩], []⟩ := telescope E hread hΦ₁ hN h16 hsmall hCbig hbig k

/-- The final real inequality: the potential of the root fits `exp((c + η) Λ)`. -/
theorem final_real {L e p C Dc : ℝ} (hL : 1 ≤ L) (he : 1 ≤ e) (hp : 0 < p) (hC0 : 0 ≤ C)
    (hC : C ≤ 2 ^ 12 * (L + 1) ^ 12) (hDc : 0 ≤ Dc) :
    ((C + e) / p + Dc) * (2 * L - 1) ≤ (2 ^ 13 / p + 2 / p + 2 * Dc) * (L + 1) ^ 13 * e := by
  have hA : C ≤ 2 ^ 12 * (L + 1) ^ 12 * e := le_trans hC (le_mul_of_one_le_right (by positivity) he)
  have hB : (C + e) / p ≤ (2 ^ 12 * (L + 1) ^ 12 * e + e) / p :=
    div_le_div_of_nonneg_right (by linarith) hp.le
  have hD : Dc ≤ Dc * e := le_mul_of_one_le_right hDc he
  have h1 : (C + e) / p + Dc ≤ e * (2 ^ 12 * (L + 1) ^ 12 / p + 1 / p + Dc) := by
    calc (C + e) / p + Dc ≤ (2 ^ 12 * (L + 1) ^ 12 * e + e) / p + Dc * e := add_le_add hB hD
      _ = e * (2 ^ 12 * (L + 1) ^ 12 / p + 1 / p + Dc) := by ring
  have h3 : 0 ≤ (C + e) / p + Dc := by positivity
  have hL13 : L + 1 ≤ (L + 1) ^ 13 := le_self_pow₀ (by linarith) (by norm_num)
  have hp' : 0 < 1 / p := by positivity
  calc ((C + e) / p + Dc) * (2 * L - 1) ≤ ((C + e) / p + Dc) * (2 * (L + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) h3
    _ ≤ e * (2 ^ 12 * (L + 1) ^ 12 / p + 1 / p + Dc) * (2 * (L + 1)) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
    _ = e * (2 ^ 13 / p * (L + 1) ^ 13 + 2 * (1 / p) * (L + 1) + 2 * Dc * (L + 1)) := by ring
    _ ≤ e * (2 ^ 13 / p * (L + 1) ^ 13 + 2 * (1 / p) * (L + 1) ^ 13 + 2 * Dc * (L + 1) ^ 13) := by
        gcongr
    _ = (2 ^ 13 / p + 2 / p + 2 * Dc) * (L + 1) ^ 13 * e := by ring

theorem controlCharge_mono {a N : ℕ} (h : a ≤ N) : controlCharge a ≤ controlCharge N := by
  unfold controlCharge
  apply Nat.pow_le_pow_left
  have : bitLen a ≤ bitLen N := by
    show Nat.log2 a + 1 ≤ Nat.log2 N + 1
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.add_le_add_right (Nat.log_mono_right h) 1
  omega

/-- **Generic capped-epoch theorem** (phase B2). Fresh epochs on independent slices,
persistent trial division and verified recursion turn the epoch milestones into the
expected-cost bound. It holds for every epoch family. The hypothesis `0 ≤ c` is needed: for
`c + η < 0` the right side tends to `0`, while every run pays at least one control charge. -/
theorem controller_cost (E : EpochFamily) (c : ℝ) (hc : 0 ≤ c)
    (hread : ∀ a, (E a).FiniteRead)
    (hsplit : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ᶠ a in atTop, 1 < a → ¬ a.Prime → Odd a → perfectRoot a = none →
      ENNReal.ofReal p₀ ≤ Prog.prob (E a) (fun o => ∃ u, o = some u ∧ 1 < u ∧ u < a ∧ u ∣ a))
    (hcost : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop,
      Prog.expect (E a) (fun o => (o.bill.total : ENNReal)) ≤ ENNReal.ofReal (Real.exp ((c + η) * Λ a))) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      expectedCost E N ≤ ENNReal.ofReal (Real.exp ((c + η) * Λ N)) := by
  intro η hη
  obtain ⟨p₀, hp₀, hsp⟩ := hsplit
  obtain ⟨A1, hA1⟩ := eventually_atTop.1 hsp
  obtain ⟨A2, hA2⟩ := eventually_atTop.1 (hcost (η / 2) (half_pos hη))
  set A0 := max (max A1 A2) 16 with hA0
  have h16 : 16 ≤ A0 := le_max_right _ _
  choose B hB using fun a => (hread a).bill_bounded 0
  set D := ∑ a ∈ Finset.range A0, (controlCharge a + B a) with hDdef
  have hsmall : ∀ a < A0, ∀ τ, controlCharge a + (E a τ 0).bill.total ≤ D := fun a ha τ =>
    le_trans (Nat.add_le_add_left (hB a τ) _)
      (Finset.single_le_sum (f := fun a => controlCharge a + B a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 ha))
  set p := min p₀ 1 with hpdef
  have hp : 0 < p := lt_min hp₀ one_pos
  have hp1 : p ≤ 1 := min_le_right _ _
  set Dc : ℝ := 2 * (D : ℝ) * (A0 : ℝ) ^ 2 with hDc
  set K : ℝ := 2 ^ 13 / p + 2 / p + 2 * Dc with hK
  filter_upwards [eventually_ge_atTop A0, poly_le_exp_Λ K 13 (half_pos hη)] with N hN hpoly
  have hN16 : 16 ≤ N := le_trans h16 hN
  have hΛN : 0 ≤ Λ N := Λ_nonneg (by omega)
  set e := Real.exp ((c + η / 2) * Λ N) with he
  have he1 : 1 ≤ e := Real.one_le_exp (mul_nonneg (by linarith) hΛN)
  set Φ₁ : ℝ := ((controlCharge N : ℝ) + e) / p with hΦ₁def
  have hΦ₁ : 0 ≤ Φ₁ := by positivity
  have hCbig : ∀ a, A0 ≤ a → a ≤ N → (controlCharge a : ℝ) ≤ Φ₁ := by
    intro a _ haN
    have h1 : (controlCharge a : ℝ) ≤ controlCharge N := by exact_mod_cast controlCharge_mono haN
    calc (controlCharge a : ℝ) ≤ controlCharge N + e := by linarith
      _ ≤ Φ₁ := le_div_self (by positivity) hp hp1
  have hbig : ∀ a, A0 ≤ a → a ≤ N → ¬ a.Prime → Odd a → perfectRoot a = none →
      (controlCharge a : ENNReal) + Prog.expect (E a) (fun o => (o.bill.total : ENNReal)) ≤
        ENNReal.ofReal Φ₁ * Prog.prob (E a) (Verified a) := by
    intro a haA haN h2 hodd hr
    have ha16 : 16 ≤ a := le_trans h16 haA
    have hspa : ENNReal.ofReal p₀ ≤ Prog.prob (E a) (Verified a) :=
      hA1 a (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) haA) (by omega) h2 hodd hr
    have hca := hA2 a (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) haA)
    have hexp : Real.exp ((c + η / 2) * Λ a) ≤ e :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Λ_mono (by omega) haN) (by linarith))
    have hC : (controlCharge a : ENNReal) ≤ ENNReal.ofReal (controlCharge N) := by
      rw [ENNReal.ofReal_natCast]; exact_mod_cast controlCharge_mono haN
    calc (controlCharge a : ENNReal) + Prog.expect (E a) (fun o => (o.bill.total : ENNReal))
        ≤ ENNReal.ofReal (controlCharge N) + ENNReal.ofReal e :=
          add_le_add hC (le_trans hca (ENNReal.ofReal_le_ofReal hexp))
      _ = ENNReal.ofReal (Φ₁ * p) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [hΦ₁def]; field_simp
      _ = ENNReal.ofReal Φ₁ * ENNReal.ofReal p := ENNReal.ofReal_mul hΦ₁
      _ ≤ ENNReal.ofReal Φ₁ * Prog.prob (E a) (Verified a) := by
          gcongr
          exact le_trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hspa
  have hN2 : 2 ≤ N := by omega
  have htel := telescope E hread hΦ₁ hN2 h16 hsmall hCbig hbig
  have hY : ∀ k, Measurable (fun ω => ctrlRun E N ω k) := fun k =>
    (measurable_Y E hread N k).mono (mPast_le k) le_rfl
  -- the expected cost is the limit of the costs after `k` steps
  have hexpc : expectedCost E N ≤ Vp (Φ₁ + 2 * D * A0 ^ 2) A0 D ⟨[⟨N, 2⟩], []⟩ := by
    unfold expectedCost
    rw [lintegral_congr fun ω => totalCost_eq_iSup E N hN2 ω]
    rw [lintegral_iSup (f := fun k ω => ((ctrlRun E N ω k).2 : ENNReal))
      (fun k => (measurable_of_countable (fun y : Ctrl × ℕ => (y.2 : ENNReal))).comp (hY k))
      (fun k k' hkk' ω => by simp only; exact_mod_cast ctrlRun_cost_mono E N ω hkk')]
    exact iSup_le fun k => le_trans (lintegral_mono fun ω => le_self_add) (htel k)
  refine le_trans hexpc ?_
  have hroot : Vp (Φ₁ + 2 * D * A0 ^ 2) A0 D ⟨[⟨N, 2⟩], []⟩ =
      ENNReal.ofReal ((Φ₁ + Dc) * (2 * Real.log N - 1)) := by
    simp only [Vp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, wR,
      if_neg (not_lt.mpr hN), hDc]
  rw [hroot]
  apply ENNReal.ofReal_le_ofReal
  have hL : 1 ≤ Real.log N := log_ge_one_of_ge_three (by exact_mod_cast (by omega : 3 ≤ N))
  have hCN : (controlCharge N : ℝ) ≤ 2 ^ 12 * (Real.log N + 1) ^ 12 := by
    have hb := bitLen_le_log (N := N) (by omega)
    unfold controlCharge
    push_cast
    calc ((bitLen N : ℝ) + 1) ^ 12 ≤ (2 * (Real.log N + 1)) ^ 12 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 12
      _ = 2 ^ 12 * (Real.log N + 1) ^ 12 := by ring
  have hfin := final_real hL he1 hp (by positivity) hCN (show 0 ≤ Dc by positivity)
  calc (Φ₁ + Dc) * (2 * Real.log N - 1) ≤ K * (Real.log N + 1) ^ 13 * e := hfin
    _ ≤ Real.exp (η / 2 * Λ N) * e := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = Real.exp ((c + η) * Λ N) := by rw [he, ← Real.exp_add]; ring_nf
