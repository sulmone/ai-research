import Step2.CostModel
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Step 2, phase B1: tape measure facts

* A function of a tape that depends only on the first `n` coordinates is measurable (into any
  measurable space). So every finite-read program is measurable at each cursor, and its bill
  is bounded at each cursor.
* `slice ω k` has law `coinMeasure`, and the slices are independent (`Nat.pair` is injective).
* `FiniteRead` is closed under `pure`, `bind`, `coin`, `bits`, `charge` and `repeatCap`.
-/

namespace Step2

open MeasureTheory ProbabilityTheory

/-- `f` depends only on the first `n` coordinates of the tape. -/
def DependsOn {β : Type*} (f : Tape → β) (n : ℕ) : Prop :=
  ∀ ω ω' : Tape, (∀ j < n, ω j = ω' j) → f ω = f ω'

/-- Extend a finite prefix by `false`. -/
def extendPrefix {n : ℕ} (x : Fin n → Bool) : Tape := fun j => if h : j < n then x ⟨j, h⟩ else false

/-- The first `n` coordinates. -/
def takePrefix (n : ℕ) (ω : Tape) : Fin n → Bool := fun j => ω j.val

theorem measurable_takePrefix (n : ℕ) : Measurable (takePrefix n) := by
  unfold takePrefix; fun_prop

theorem DependsOn.eq_extend {β : Type*} {f : Tape → β} {n : ℕ} (hf : DependsOn f n) (ω : Tape) :
    f ω = f (extendPrefix (takePrefix n ω)) :=
  hf _ _ fun j hj => by simp [extendPrefix, takePrefix, hj]

theorem DependsOn.measurable {β : Type*} [MeasurableSpace β] {f : Tape → β} {n : ℕ}
    (hf : DependsOn f n) : Measurable f := by
  have : f = (fun x => f (extendPrefix x)) ∘ takePrefix n := funext fun ω => hf.eq_extend ω
  rw [this]
  exact (measurable_of_countable _).comp (measurable_takePrefix n)

/-- A function depending on finitely many coordinates takes finitely many values. -/
theorem DependsOn.finite_range {β : Type*} {f : Tape → β} {n : ℕ} (hf : DependsOn f n) :
    (Set.range f).Finite := by
  have : Set.range f ⊆ Set.range (fun x : Fin n → Bool => f (extendPrefix x)) := by
    rintro _ ⟨ω, rfl⟩; exact ⟨takePrefix n ω, (hf.eq_extend ω).symm⟩
  exact (Set.finite_range _).subset this

theorem DependsOn.mono {β : Type*} {f : Tape → β} {n m : ℕ} (hf : DependsOn f n) (h : n ≤ m) :
    DependsOn f m := fun ω ω' hω => hf ω ω' fun j hj => hω j (by omega)

theorem DependsOn.comp {β γ : Type*} {f : Tape → β} {n : ℕ} (hf : DependsOn f n) (g : β → γ) :
    DependsOn (g ∘ f) n := fun ω ω' hω => by simp [hf ω ω' hω]

namespace Prog

theorem FiniteRead.dependsOn {α : Type} {p : Prog α} (hp : p.FiniteRead) (i : ℕ) :
    ∃ n, DependsOn (fun ω => p ω i) n := by
  obtain ⟨n, hn⟩ := hp i; exact ⟨n, hn⟩

/-- A finite-read program is measurable at each cursor (any target). -/
theorem FiniteRead.measurable {α β : Type} [MeasurableSpace β] {p : Prog α} (hp : p.FiniteRead)
    (i : ℕ) (f : Out α → β) : Measurable fun ω => f (p ω i) := by
  obtain ⟨n, hn⟩ := hp.dependsOn i
  exact (hn.comp f).measurable

/-- A finite-read program has a bounded bill at each cursor. -/
theorem FiniteRead.bill_bounded {α : Type} {p : Prog α} (hp : p.FiniteRead) (i : ℕ) :
    ∃ B : ℕ, ∀ ω, (p ω i).bill.total ≤ B := by
  obtain ⟨n, hn⟩ := hp.dependsOn i
  obtain ⟨B, hB⟩ := ((hn.comp fun o => o.bill.total).finite_range).bddAbove
  exact ⟨B, fun ω => hB ⟨ω, rfl⟩⟩

theorem finiteRead_pure {α : Type} (a : α) : (pure a : Prog α).FiniteRead :=
  fun _ => ⟨0, fun _ _ _ => rfl⟩

theorem finiteRead_bind {α β : Type} {p : Prog α} {f : α → Prog β} (hp : p.FiniteRead)
    (hf : ∀ a, (f a).FiniteRead) : (p >>= f).FiniteRead := by
  intro i
  obtain ⟨n₁, hn₁⟩ := hp i
  -- one read bound for every possible prefix of length `n₁`
  choose m hm using fun x : Fin n₁ → Bool =>
    hf (p (extendPrefix x) i).val (p (extendPrefix x) i).pos
  refine ⟨max n₁ (Finset.univ.sup m), fun ω ω' hω => ?_⟩
  have h1 : p ω i = p ω' i := hn₁ ω ω' fun j hj => hω j (lt_of_lt_of_le hj (le_max_left _ _))
  have hx : p ω i = p (extendPrefix (takePrefix n₁ ω)) i :=
    hn₁ _ _ fun j hj => by simp [extendPrefix, takePrefix, hj]
  have h2 : f (p ω i).val ω (p ω i).pos = f (p ω i).val ω' (p ω i).pos := by
    rw [hx]
    refine hm _ ω ω' fun j hj => hω j (lt_of_lt_of_le hj ?_)
    exact le_trans (Finset.le_sup (f := m) (Finset.mem_univ _)) (le_max_right _ _)
  change (⟨(f (p ω i).val ω (p ω i).pos).val, (f (p ω i).val ω (p ω i).pos).pos,
      (p ω i).bill ++ (f (p ω i).val ω (p ω i).pos).bill⟩ : Out β) =
    ⟨(f (p ω' i).val ω' (p ω' i).pos).val, (f (p ω' i).val ω' (p ω' i).pos).pos,
      (p ω' i).bill ++ (f (p ω' i).val ω' (p ω' i).pos).bill⟩
  rw [h2, h1]

theorem finiteRead_coin : coin.FiniteRead :=
  fun i => ⟨i + 1, fun ω ω' h => by simp [coin, h i (by omega)]⟩

theorem finiteRead_charge (t : ChargeTag) (c : ℕ) : (charge t c).FiniteRead :=
  fun _ => ⟨0, fun _ _ _ => rfl⟩

theorem finiteRead_bits : ∀ k, (bits k).FiniteRead
  | 0 => finiteRead_pure 0
  | k + 1 => finiteRead_bind finiteRead_coin fun _ =>
      finiteRead_bind (finiteRead_bits k) fun _ => finiteRead_pure _

theorem finiteRead_repeatCap {β : Type} {body : Prog (Option β)} (hb : body.FiniteRead) :
    ∀ k, (repeatCap k body).FiniteRead
  | 0 => finiteRead_pure _
  | k + 1 => finiteRead_bind hb fun o => by
      cases o with
      | none => exact finiteRead_repeatCap hb k
      | some b => exact finiteRead_pure _

theorem finiteRead_ite {α : Type} (c : Prop) [Decidable c] {p q : Prog α} (hp : p.FiniteRead)
    (hq : q.FiniteRead) : (if c then p else q).FiniteRead := by
  split_ifs <;> assumption

theorem finiteRead_andThen {α β : Type} {p : Prog (Res α)} {f : α → Prog (Res β)}
    (hp : p.FiniteRead) (hf : ∀ a, (f a).FiniteRead) : (Res.andThen p f).FiniteRead :=
  finiteRead_bind hp fun r => by
    cases r with
    | split u => exact finiteRead_pure _
    | fail => exact finiteRead_pure _
    | ok a => exact hf a

end Prog

/-! ## Slices: law and independence -/

theorem measurable_slice (k : ℕ) : Measurable fun ω : Tape => slice ω k := by
  unfold slice; fun_prop

theorem map_slice (k : ℕ) : coinMeasure.map (fun ω => slice ω k) = coinMeasure := by
  unfold coinMeasure slice
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => fairCoin)
    (f := Nat.pair k) (fun i j h => by simpa using congrArg Nat.unpair h)

theorem measurePreserving_slice (k : ℕ) :
    MeasurePreserving (fun ω => slice ω k) coinMeasure coinMeasure :=
  ⟨measurable_slice k, map_slice k⟩

theorem iIndepFun_slice : iIndepFun (fun k ω => slice ω k) coinMeasure := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k => measurable_slice k)]
  simp only [map_slice]
  have hinj : Function.Injective (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := by
    intro p q h
    have := congrArg Nat.unpair h
    simp only [Nat.unpair_pair] at this
    exact Prod.ext (congrArg Prod.fst this) (congrArg Prod.snd this)
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => fairCoin) hinj
  have h2 := Measure.infinitePi_map_curry (ι := ℕ) (κ := ℕ) (X := Bool) (fun _ _ => fairCoin)
  have hcomp : (fun ω : Tape => fun k => slice ω k) =
      (MeasurableEquiv.curry ℕ ℕ Bool) ∘ (fun ω : Tape => fun p : ℕ × ℕ => ω (Nat.pair p.1 p.2)) := by
    funext ω k i; rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  unfold coinMeasure
  rw [h1, h2]

end Step2
