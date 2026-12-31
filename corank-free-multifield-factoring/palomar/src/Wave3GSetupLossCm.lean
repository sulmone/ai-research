/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalIdealWinningFloorCm
public import CofinalPrivateOversampleAdmissionCm
public import CofinalMainPoolAdmissionCm
public import CofinalChronologicalCleanAdmissionCm
public import Wave3GConstantBatch
public import Wave3GPrivateTenMask
public import Wave3GPrivateTenCenteredVisit
public import KalaiCompositeRow
public import PhysicalRootedLaw
public import PrivateVirtualUniform
public import FairStoppedSuffix
public import Batteries.Tactic.OpenPrivate
import all KalaiCompositeRow
import all PhysicalRootedLaw
import all PrivateVirtualUniform
import all FairStoppedSuffix

@[expose] public section

noncomputable section
namespace Wave3GSetupLossCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8500000

open BitTape FairStoppedSuffix FairStoppedSuffix.Reader
open FairStoppedSuffix (Reader)
open PrivateVirtualUniform (prob prob_mono prob_prod prob_equiv prob_false prob_or indicator)
open CofinalIdealWinningFloorCm (Seeded Word readEvent read_mass)
open KalaiCompositeRow (Classes)
open CofinalMainPoolAdmissionCm (tapeOf)
open scoped Classical BigOperators

/-! ### Part 1: master chronological post-admission lemma -/

theorem conditional_stage_product {X A B : Type*} [Fintype X] [Nonempty X] {fuel : ℕ}
    (before : X → FairStoppedSuffix.Reader A)
    (step : X → A → FairStoppedSuffix.Reader B)
    (admitA : X → A → Prop)
    (badB : X → A → B → Prop)
    (admit stageFault : X × Word fuel → Prop)
    (price : ℝ) (hprice : 0 ≤ price)
    (beforeFits : ∀ y, (before y).depth ≤ fuel)
    (combinedFits : ∀ y,
      ((before y).bind fun a => (step y a).bind fun b => .done (admitA y a ∧ badB y a b)).depth ≤ fuel)
    (admitCover : ∀ z : X × Word fuel,
      readEvent (before z.1) (admitA z.1) (List.ofFn z.2) → admit z)
    (faultCover : ∀ z : X × Word fuel, admit z → stageFault z →
      readEvent
        ((before z.1).bind fun a => (step z.1 a).bind fun b => .done (admitA z.1 a ∧ badB z.1 a b))
        (fun p => p) (List.ofFn z.2))
    (paid : ∀ y a, admitA y a →
      (step y a).mean (fun b => indicator (badB y a b)) ≤ price) :
    prob (fun z => admit z ∧ stageFault z) ≤ price * prob admit := by
  let combined : X → Reader Prop :=
    fun y => (before y).bind fun a => (step y a).bind fun b => .done (admitA y a ∧ badB y a b)
  have h1 : prob (fun z => admit z ∧ stageFault z) ≤
      prob (fun z : X × Word fuel => readEvent (combined z.1) (fun p => p) (List.ofFn z.2)) :=
    prob_mono (p := fun z => admit z ∧ stageFault z)
      (q := fun z => readEvent (combined z.1) (fun p => p) (List.ofFn z.2))
      (fun z hz => faultCover z hz.1 hz.2)
  have h3 : prob (fun z : X × Word fuel => readEvent (combined z.1) (fun p => p) (List.ofFn z.2)) =
      (∑ y : X, prob (fun w : Word fuel => readEvent (combined y) (fun p => p) (List.ofFn w))) /
        (Fintype.card X : ℝ) :=
    prob_prod (fun (y : X) (w : Word fuel) => readEvent (combined y) (fun p => p) (List.ofFn w))
  have hfibre : ∀ y : X,
      prob (fun w : Word fuel => readEvent (combined y) (fun p => p) (List.ofFn w)) ≤
      price * prob (fun w : Word fuel => readEvent (before y) (admitA y) (List.ofFn w)) := by
    intro y
    rw [read_mass (combined y) (fun p => p) fuel (combinedFits y),
      read_mass (before y) (admitA y) fuel (beforeFits y)]
    exact CofinalIdealWinningFloorCm.conditional_stage (before y) (step y)
      (admitA y) (badB y) price (paid y)
  have hsum : (∑ y : X, prob (fun w : Word fuel => readEvent (combined y) (fun p => p) (List.ofFn w))) ≤
      price * (∑ y : X, prob (fun w : Word fuel => readEvent (before y) (admitA y) (List.ofFn w))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun y _ => hfibre y)
  have hdiv : (∑ y : X, prob (fun w : Word fuel => readEvent (combined y) (fun p => p) (List.ofFn w))) /
        (Fintype.card X : ℝ) ≤
      price * ((∑ y : X, prob (fun w : Word fuel => readEvent (before y) (admitA y) (List.ofFn w))) /
        (Fintype.card X : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
  have hadmit_eq : ((∑ y : X, prob (fun w : Word fuel => readEvent (before y) (admitA y) (List.ofFn w))) /
        (Fintype.card X : ℝ)) =
      prob (fun z : X × Word fuel => readEvent (before z.1) (admitA z.1) (List.ofFn z.2)) :=
    (prob_prod (fun (y : X) (w : Word fuel) => readEvent (before y) (admitA y) (List.ofFn w))).symm
  have hadmit_le : prob (fun z : X × Word fuel => readEvent (before z.1) (admitA z.1) (List.ofFn z.2)) ≤
      prob admit :=
    prob_mono (p := fun z => readEvent (before z.1) (admitA z.1) (List.ofFn z.2)) (q := admit) admitCover
  calc prob (fun z => admit z ∧ stageFault z)
      ≤ _ := h1
    _ = _ := h3
    _ ≤ _ := hdiv
    _ = price * prob (fun z : X × Word fuel => readEvent (before z.1) (admitA z.1) (List.ofFn z.2)) := by
          rw [hadmit_eq]
    _ ≤ price * prob admit := mul_le_mul_of_nonneg_left hadmit_le hprice

theorem conditional_stage_seeded {E A B : Type} [Fintype E] [Nonempty E] {n fuel : ℕ}
    (before : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (step : E × (Fin n → E) → A → FairStoppedSuffix.Reader B)
    (admitA : E × (Fin n → E) → A → Prop)
    (badB : E × (Fin n → E) → A → B → Prop)
    (admit stageFault : CofinalIdealWinningFloorCm.Seeded E n fuel → Prop)
    (price : ℝ) (hprice : 0 ≤ price)
    (beforeFits : ∀ y, (before y).depth ≤ fuel)
    (combinedFits : ∀ y,
      ((before y).bind fun a => (step y a).bind fun b => .done (admitA y a ∧ badB y a b)).depth ≤ fuel)
    (admitCover : ∀ x,
      CofinalIdealWinningFloorCm.readEvent (before (x.1, x.2.1)) (admitA (x.1, x.2.1)) (List.ofFn x.2.2) →
      admit x)
    (faultCover : ∀ x, admit x → stageFault x →
      CofinalIdealWinningFloorCm.readEvent
        ((before (x.1, x.2.1)).bind fun a => (step (x.1, x.2.1) a).bind fun b =>
          .done (admitA (x.1, x.2.1) a ∧ badB (x.1, x.2.1) a b))
        (fun p => p) (List.ofFn x.2.2))
    (paid : ∀ y a, admitA y a →
      (step y a).mean (fun b => PrivateVirtualUniform.indicator (badB y a b)) ≤ price) :
    PrivateVirtualUniform.prob (fun x => admit x ∧ stageFault x) ≤
      price * PrivateVirtualUniform.prob admit := by
  let e := (Equiv.prodAssoc E (Fin n → E) (Word fuel)).symm
  let admit' : (E × (Fin n → E)) × Word fuel → Prop := fun z => admit (e.symm z)
  let fault' : (E × (Fin n → E)) × Word fuel → Prop := fun z => stageFault (e.symm z)
  have h := conditional_stage_product before step admitA badB admit' fault' price hprice
    beforeFits combinedFits
    (fun z hz => admitCover (e.symm z) hz)
    (fun z ha hf => faultCover (e.symm z) ha hf)
    paid
  have eq1 : prob (fun x => admit x ∧ stageFault x) = prob (fun z => admit' z ∧ fault' z) :=
    prob_equiv e (fun z => admit' z ∧ fault' z)
  have eq2 : prob admit = prob admit' := prob_equiv e admit'
  rw [eq1, eq2]
  exact h

/-! ### Part 2: exact admission equivalence -/

private theorem read_total_and_take {A : Type*} (r : FairStoppedSuffix.Reader A)
    (bits : List Bool) (m : ℕ) (hd : r.depth ≤ m) (hlen : m ≤ bits.length) :
    ∃ a tail1 tail2, r.read (bits.take m) = some (a, tail1) ∧ r.read bits = some (a, tail2) := by
  induction r generalizing bits m with
  | done a => exact ⟨a, bits.take m, bits, rfl, rfl⟩
  | draw l r' ihl ihr =>
    have hd_eq : (Reader.draw l r').depth = max l.depth r'.depth + 1 := rfl
    rw [hd_eq] at hd
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases bits with
    | nil => simp at hlen
    | cons b rest =>
      have hlen' : m' ≤ rest.length := by simp at hlen; omega
      have hl : l.depth ≤ m' := by omega
      have hr : r'.depth ≤ m' := by omega
      cases b with
      | false =>
        obtain ⟨a, t1, t2, h1, h2⟩ := ihl rest m' hl hlen'
        exact ⟨a, t1, t2, by simpa [List.take_succ_cons, Reader.read] using h1,
          by simpa [Reader.read] using h2⟩
      | true =>
        obtain ⟨a, t1, t2, h1, h2⟩ := ihr rest m' hr hlen'
        exact ⟨a, t1, t2, by simpa [List.take_succ_cons, Reader.read] using h1,
          by simpa [Reader.read] using h2⟩

private theorem read_tail_length {A : Type*} (r : FairStoppedSuffix.Reader A)
    (bits tail : List Bool) (a : A) (h : r.read bits = some (a, tail)) :
    bits.length ≤ r.depth + tail.length := by
  induction r generalizing bits with
  | done a' =>
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [Reader.depth]
  | draw l r' ihl ihr =>
    have hd_eq : (Reader.draw l r').depth = max l.depth r'.depth + 1 := rfl
    cases bits with
    | nil => simp [Reader.read] at h
    | cons b rest =>
      cases b with
      | false =>
        have := ihl rest h
        rw [hd_eq, List.length_cons]
        omega
      | true =>
        have := ihr rest h
        rw [hd_eq, List.length_cons]
        omega

private theorem onWord_readEvent_iff {A B M : Type*} (R : Reader A) (F : Reader (Option B))
    (bits : List Bool) (before fresh : ℕ)
    (hbits : bits.length = before + fresh) (hR : R.depth ≤ before) (hF : F.depth ≤ fresh)
    (mask : List Bool → M) (maskOpt : Option B → M)
    (hMask : ∀ s opt t, F.read s = some (opt, t) → mask s = maskOpt opt)
    (P : M → Prop) :
    (∃ res tail, R.read bits = some (res, tail) ∧ P (mask (tail.take fresh))) ↔
    readEvent (R.bind fun res => F.bind fun opt => .done (res, opt))
      (fun pair => P (maskOpt pair.2)) bits := by
  obtain ⟨res, _, tail, _, hread⟩ := read_total_and_take R bits before hR (by omega)
  have htaillen : fresh ≤ tail.length := by
    have := read_tail_length R bits tail res hread
    omega
  obtain ⟨opt, tail1, tail2, htake, hreadF⟩ := read_total_and_take F tail fresh hF htaillen
  have hmask : mask (tail.take fresh) = maskOpt opt := hMask (tail.take fresh) opt tail1 htake
  have hcomb_eq : (R.bind fun res' => F.bind fun opt' => Reader.done (res', opt')).read bits =
      some ((res, opt), tail2) := by
    rw [Reader.execute_bind, hread]
    dsimp only [Option.bind]
    rw [Reader.execute_bind, hreadF]
    rfl
  constructor
  · rintro ⟨result, tail', hread', hhit⟩
    have hEq : (res, tail) = (result, tail') := Option.some.inj (hread.symm.trans hread')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rw [hmask] at hhit
    exact ⟨(res, opt), tail2, hcomb_eq, hhit⟩
  · rintro ⟨pair, tail2', hcomb, hhit⟩
    have hEq : ((res, opt), tail2) = (pair, tail2') := Option.some.inj (hcomb_eq.symm.trans hcomb)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    refine ⟨res, tail, hread, ?_⟩
    rw [hmask]
    exact hhit

theorem admitted_iff_readEvent {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (Bpriv ζ Bmain : ℚ) (n fields before fresh : ℕ)
    (exclusions : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask (u * v))
    (screenFits : ∀ t : Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ + 1) → KalaiCompositeRow.Classes u v,
      (CofinalChronologicalCleanAdmissionCm.screen_prefix rh grh t).depth ≤ before)
    (poolFits : (CofinalMainPoolAdmissionCm.field (u * v) n fields Bmain).depth ≤ fresh)
    (x : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
      (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) (before + fresh)) :
    CofinalPrivateOversampleAdmissionCm.admitted rh grh Bpriv ζ before fresh
        (CofinalMainPoolAdmissionCm.onWord (n := n) (fields := fields) Bmain exclusions) x ↔
      CofinalIdealWinningFloorCm.readEvent
        ((CofinalChronologicalCleanAdmissionCm.screen_prefix rh grh (Fin.cons x.1 x.2.1)).bind fun res =>
          (CofinalMainPoolAdmissionCm.field (u * v) n fields Bmain).bind fun opt =>
            .done (res, opt))
        (fun pair => CofinalPrivateOversampleAdmissionCm.hit Bpriv ζ
          (match pair.2 with
           | some sample => exclusions (tapeOf sample)
           | none => fun _ _ => False)
          (Fin.cons x.1 x.2.1))
        (List.ofFn x.2.2) := by
  have hMask : ∀ s opt t,
      (CofinalMainPoolAdmissionCm.field (u * v) n fields Bmain).read s = some (opt, t) →
      CofinalMainPoolAdmissionCm.onWord (n := n) (fields := fields) Bmain exclusions s =
        (match opt with | some sample => exclusions (tapeOf sample) | none => fun _ _ => False) := by
    intro s opt t hs
    unfold CofinalMainPoolAdmissionCm.onWord
    rw [hs]
    cases opt <;> rfl
  unfold CofinalPrivateOversampleAdmissionCm.admitted
  exact onWord_readEvent_iff
    (CofinalChronologicalCleanAdmissionCm.screen_prefix rh grh (Fin.cons x.1 x.2.1))
    (CofinalMainPoolAdmissionCm.field (u * v) n fields Bmain)
    (List.ofFn x.2.2) before fresh (List.length_ofFn)
    (screenFits (Fin.cons x.1 x.2.1)) poolFits
    (CofinalMainPoolAdmissionCm.onWord (n := n) (fields := fields) Bmain exclusions)
    (fun opt => match opt with | some sample => exclusions (tapeOf sample) | none => fun _ _ => False)
    hMask
    (fun m => CofinalPrivateOversampleAdmissionCm.hit Bpriv ζ m (Fin.cons x.1 x.2.1))

/-! ### Part 3: six-part setup union bound -/

private theorem setup_relative_aux {X : Type*} [Fintype X]
    (admit setupFault eMainPool eMainProbe eGroupedPool eGroupedProbe eWidePool eWideProbe : X → Prop)
    (hCover : ∀ x, admit x → setupFault x →
      eMainPool x ∨ eMainProbe x ∨ eGroupedPool x ∨ eGroupedProbe x ∨ eWidePool x ∨ eWideProbe x)
    (h1 : prob (fun x => admit x ∧ eMainPool x) ≤ (1 / 50 : ℝ) * prob admit)
    (h2 : prob (fun x => admit x ∧ eMainProbe x) ≤ (1 / 64 : ℝ) * prob admit)
    (h3 : prob (fun x => admit x ∧ eGroupedPool x) ≤ (1 / 100 : ℝ) * prob admit)
    (h4 : prob (fun x => admit x ∧ eGroupedProbe x) ≤ (1 / 64 : ℝ) * prob admit)
    (h5 : prob (fun x => admit x ∧ eWidePool x) ≤ (1 / 100 : ℝ) * prob admit)
    (h6 : prob (fun x => admit x ∧ eWideProbe x) ≤ (1 / 64 : ℝ) * prob admit) :
    prob (fun x => admit x ∧ setupFault x) ≤
      Wave3GConstantBatch.phasePrice .setup * prob admit := by
  have hnonneg : (0 : ℝ) ≤ prob admit := by
    have hfalse : prob (fun _ : X => False) = 0 := prob_false X
    have hmono := prob_mono (p := fun _ : X => False) (q := admit) (fun _ h => False.elim h)
    linarith only [hfalse, hmono]
  have hcover : prob (fun x => admit x ∧ setupFault x) ≤
      prob (fun x =>
        (admit x ∧ eMainPool x) ∨ (admit x ∧ eMainProbe x) ∨ (admit x ∧ eGroupedPool x) ∨
        (admit x ∧ eGroupedProbe x) ∨ (admit x ∧ eWidePool x) ∨ (admit x ∧ eWideProbe x)) :=
    prob_mono (p := fun x => admit x ∧ setupFault x)
      (q := fun x =>
        (admit x ∧ eMainPool x) ∨ (admit x ∧ eMainProbe x) ∨ (admit x ∧ eGroupedPool x) ∨
        (admit x ∧ eGroupedProbe x) ∨ (admit x ∧ eWidePool x) ∨ (admit x ∧ eWideProbe x))
      (fun x hx => by
        obtain ⟨ha, hf⟩ := hx
        rcases hCover x ha hf with h | h | h | h | h | h
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr (Or.inl ⟨ha, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨ha, h⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, h⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, h⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, h⟩)))))
  have u1 := prob_or (p := fun x => admit x ∧ eMainPool x)
    (q := fun x => (admit x ∧ eMainProbe x) ∨ (admit x ∧ eGroupedPool x) ∨
      (admit x ∧ eGroupedProbe x) ∨ (admit x ∧ eWidePool x) ∨ (admit x ∧ eWideProbe x))
  have u2 := prob_or (p := fun x => admit x ∧ eMainProbe x)
    (q := fun x => (admit x ∧ eGroupedPool x) ∨
      (admit x ∧ eGroupedProbe x) ∨ (admit x ∧ eWidePool x) ∨ (admit x ∧ eWideProbe x))
  have u3 := prob_or (p := fun x => admit x ∧ eGroupedPool x)
    (q := fun x => (admit x ∧ eGroupedProbe x) ∨ (admit x ∧ eWidePool x) ∨ (admit x ∧ eWideProbe x))
  have u4 := prob_or (p := fun x => admit x ∧ eGroupedProbe x)
    (q := fun x => (admit x ∧ eWidePool x) ∨ (admit x ∧ eWideProbe x))
  have u5 := prob_or (p := fun x => admit x ∧ eWidePool x)
    (q := fun x => admit x ∧ eWideProbe x)
  have hprice : Wave3GConstantBatch.phasePrice .setup = (1 / 10 : ℝ) := by
    norm_num [Wave3GConstantBatch.phasePrice]
  rw [hprice]
  have harith : (1 / 50 : ℝ) + 1 / 64 + 1 / 100 + 1 / 64 + 1 / 100 + 1 / 64 ≤ 1 / 10 := by
    norm_num
  have hbound : ((1 / 50 : ℝ) + 1 / 64 + 1 / 100 + 1 / 64 + 1 / 100 + 1 / 64) * prob admit ≤
      (1 / 10 : ℝ) * prob admit :=
    mul_le_mul_of_nonneg_right harith hnonneg
  have hlin : (1 / 50 : ℝ) * prob admit + (1 / 64 : ℝ) * prob admit + (1 / 100 : ℝ) * prob admit +
      (1 / 64 : ℝ) * prob admit + (1 / 100 : ℝ) * prob admit + (1 / 64 : ℝ) * prob admit =
      ((1 / 50 : ℝ) + 1 / 64 + 1 / 100 + 1 / 64 + 1 / 100 + 1 / 64) * prob admit := by
    ring
  linarith only [hcover, u1, u2, u3, u4, u5, h1, h2, h3, h4, h5, h6, hlin, hbound]

theorem setup_relative {E : Type} [Fintype E] [Nonempty E] {n fuel : ℕ}
    (admit setupFault eMainPool eMainProbe eGroupedPool eGroupedProbe eWidePool eWideProbe :
      CofinalIdealWinningFloorCm.Seeded E n fuel → Prop)
    (hCover : ∀ x, admit x → setupFault x →
      eMainPool x ∨ eMainProbe x ∨ eGroupedPool x ∨ eGroupedProbe x ∨ eWidePool x ∨ eWideProbe x)
    (h1 : PrivateVirtualUniform.prob (fun x => admit x ∧ eMainPool x) ≤ (1 / 50 : ℝ) * PrivateVirtualUniform.prob admit)
    (h2 : PrivateVirtualUniform.prob (fun x => admit x ∧ eMainProbe x) ≤ (1 / 64 : ℝ) * PrivateVirtualUniform.prob admit)
    (h3 : PrivateVirtualUniform.prob (fun x => admit x ∧ eGroupedPool x) ≤ (1 / 100 : ℝ) * PrivateVirtualUniform.prob admit)
    (h4 : PrivateVirtualUniform.prob (fun x => admit x ∧ eGroupedProbe x) ≤ (1 / 64 : ℝ) * PrivateVirtualUniform.prob admit)
    (h5 : PrivateVirtualUniform.prob (fun x => admit x ∧ eWidePool x) ≤ (1 / 100 : ℝ) * PrivateVirtualUniform.prob admit)
    (h6 : PrivateVirtualUniform.prob (fun x => admit x ∧ eWideProbe x) ≤ (1 / 64 : ℝ) * PrivateVirtualUniform.prob admit) :
    PrivateVirtualUniform.prob (fun x => admit x ∧ setupFault x) ≤
      Wave3GConstantBatch.phasePrice .setup * PrivateVirtualUniform.prob admit :=
  setup_relative_aux admit setupFault eMainPool eMainProbe eGroupedPool eGroupedProbe eWidePool eWideProbe
    hCover h1 h2 h3 h4 h5 h6

end Wave3GSetupLossCm

#print axioms Wave3GSetupLossCm.conditional_stage_seeded
#print axioms Wave3GSetupLossCm.admitted_iff_readEvent
#print axioms Wave3GSetupLossCm.setup_relative
