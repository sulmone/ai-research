/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalIdealWinningFloorCm
public import Wave3GConcretePhaseChronologyCm
public import PrivateVirtualUniform
public import CofinalRelativeLossCm
public import IntegerInputScales
import all PrivateVirtualUniform
import all IntegerInputScales

@[expose] public section

noncomputable section
namespace Wave3GConcreteReaderFubiniCm

set_option autoImplicit false
set_option maxHeartbeats 4000000

open FairStoppedSuffix FairStoppedSuffix.Reader
open PrivateVirtualUniform (indicator prob prob_mono prob_prod prob_equiv)
open CofinalIdealWinningFloorCm (readEvent read_mass Seeded)

/-! ### 1. Completeness of a stopped reader -/

theorem reader_read_complete {α : Type*} (r : FairStoppedSuffix.Reader α)
    (bits : List Bool) (h : r.depth ≤ bits.length) :
    ∃ a used rem, bits = used ++ rem ∧ used.length ≤ r.depth ∧
      r.read bits = some (a, rem) := by
  induction r generalizing bits with
  | done a =>
    exact ⟨a, [], bits, rfl, Nat.zero_le _, rfl⟩
  | draw l r' ihl ihr =>
    cases bits with
    | nil =>
      simp [FairStoppedSuffix.Reader.depth] at h
    | cons b bs =>
      cases b with
      | false =>
        have hd : l.depth ≤ bs.length := by
          simp [FairStoppedSuffix.Reader.depth] at h
          omega
        obtain ⟨a, used, rem, hsplit, hused, hread⟩ := ihl bs hd
        refine ⟨a, false :: used, rem, ?_, ?_, ?_⟩
        · simp [hsplit]
        · simp [FairStoppedSuffix.Reader.depth]
          omega
        · simp [FairStoppedSuffix.Reader.read, hread]
      | true =>
        have hd : r'.depth ≤ bs.length := by
          simp [FairStoppedSuffix.Reader.depth] at h
          omega
        obtain ⟨a, used, rem, hsplit, hused, hread⟩ := ihr bs hd
        refine ⟨a, true :: used, rem, ?_, ?_, ?_⟩
        · simp [hsplit]
        · simp [FairStoppedSuffix.Reader.depth]
          omega
        · simp [FairStoppedSuffix.Reader.read, hread]

/-! ### 2. Truncation of a read -/

theorem read_take_of_depth_le {α : Type*} (r : FairStoppedSuffix.Reader α)
    (k : ℕ) (bits : List Bool) (hd : r.depth ≤ k) (hk : k ≤ bits.length) :
    ∃ a rem, r.read (bits.take k) = some (a, rem) ∧
      r.read bits = some (a, rem ++ bits.drop k) := by
  induction r generalizing k bits with
  | done a =>
    refine ⟨a, bits.take k, rfl, ?_⟩
    simp [FairStoppedSuffix.Reader.read, List.take_append_drop]
  | draw l r' ihl ihr =>
    cases k with
    | zero =>
      simp [FairStoppedSuffix.Reader.depth] at hd
    | succ k' =>
      cases bits with
      | nil =>
        simp at hk
      | cons b bs =>
        cases b with
        | false =>
          have hd' : l.depth ≤ k' := by
            simp [FairStoppedSuffix.Reader.depth] at hd
            omega
          have hk' : k' ≤ bs.length := by
            simp at hk
            omega
          obtain ⟨a, rem, htake, hfull⟩ := ihl k' bs hd' hk'
          refine ⟨a, rem, ?_, ?_⟩
          · simp [FairStoppedSuffix.Reader.read, List.take_succ_cons, htake]
          · simp [FairStoppedSuffix.Reader.read, List.drop_succ_cons, hfull]
        | true =>
          have hd' : r'.depth ≤ k' := by
            simp [FairStoppedSuffix.Reader.depth] at hd
            omega
          have hk' : k' ≤ bs.length := by
            simp at hk
            omega
          obtain ⟨a, rem, htake, hfull⟩ := ihr k' bs hd' hk'
          refine ⟨a, rem, ?_, ?_⟩
          · simp [FairStoppedSuffix.Reader.read, List.take_succ_cons, htake]
          · simp [FairStoppedSuffix.Reader.read, List.drop_succ_cons, hfull]

/-! ### 3. Read events are invariant under truncation -/

theorem readEvent_take_iff {α : Type*} (r : FairStoppedSuffix.Reader α)
    (P : α → Prop) (k : ℕ) (bits : List Bool) (hd : r.depth ≤ k)
    (hk : k ≤ bits.length) :
    CofinalIdealWinningFloorCm.readEvent r P (bits.take k) ↔
      CofinalIdealWinningFloorCm.readEvent r P bits := by
  obtain ⟨a, rem, htake, hfull⟩ := read_take_of_depth_le r k bits hd hk
  unfold CofinalIdealWinningFloorCm.readEvent
  constructor
  · rintro ⟨a', tail, hread, hP⟩
    rw [htake] at hread
    simp only [Option.some.injEq, Prod.mk.injEq] at hread
    obtain ⟨rfl, rfl⟩ := hread
    exact ⟨a, rem ++ bits.drop k, hfull, hP⟩
  · rintro ⟨a', tail, hread, hP⟩
    rw [hfull] at hread
    simp only [Option.some.injEq, Prod.mk.injEq] at hread
    obtain ⟨rfl, rfl⟩ := hread
    exact ⟨a, rem, htake, hP⟩

/-! ### 4. Suffix length after a prefix read -/

theorem suffix_len_of_prefix_read {α : Type*} (pfx : FairStoppedSuffix.Reader α)
    {bits rest : List Bool} {a : α} {before fresh : ℕ}
    (hread : pfx.read bits = some (a, rest)) (hd : pfx.depth ≤ before)
    (hlen : bits.length = before + fresh) : fresh ≤ rest.length := by
  have hd' : pfx.depth ≤ bits.length := by omega
  obtain ⟨a', used, rem, hsplit, hused, hread'⟩ := reader_read_complete pfx bits hd'
  have hsame : (a', rem) = (a, rest) := by
    rw [hread'] at hread
    exact Option.some.inj hread
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsame
  have hlen' : bits.length = used.length + rem.length := by
    rw [hsplit, List.length_append]
  omega

/-! ### 5. Fubini for reader means -/

theorem mean_avg {β : Type*} (s : FairStoppedSuffix.Reader β) (g1 g2 : β → ℝ) :
    (s.mean g1 + s.mean g2) / 2 = s.mean (fun b => (g1 b + g2 b) / 2) := by
  induction s with
  | done a => rfl
  | draw l r ihl ihr =>
    simp only [FairStoppedSuffix.Reader.mean]
    rw [← ihl, ← ihr]
    ring

theorem reader_mean_comm {α β : Type*} (r1 : FairStoppedSuffix.Reader α)
    (r2 : FairStoppedSuffix.Reader β) (f : α → β → ℝ) :
    r1.mean (fun a => r2.mean (fun b => f a b)) =
      r2.mean (fun b => r1.mean (fun a => f a b)) := by
  induction r1 with
  | done a => rfl
  | draw l r ihl ihr =>
    simp only [FairStoppedSuffix.Reader.mean]
    rw [ihl, ihr]
    rw [mean_avg r2 (fun b => l.mean (fun a => f a b))
      (fun b => r.mean (fun a => f a b))]

/-! ### 6. Monotonicity and constancy of reader means -/

theorem mean_mono {α : Type*} (s : FairStoppedSuffix.Reader α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : s.mean f ≤ s.mean g := by
  induction s with
  | done a => exact h a
  | draw l r ihl ihr =>
    simp only [FairStoppedSuffix.Reader.mean]
    linarith [ihl, ihr]

theorem mean_const {α : Type*} (s : FairStoppedSuffix.Reader α) (c : ℝ) :
    s.mean (fun _ => c) = c := by
  induction s with
  | done a => rfl
  | draw l r ihl ihr =>
    simp only [FairStoppedSuffix.Reader.mean, ihl, ihr]
    ring

/-! ### 7. Unconditional stage bound for seeded experiments -/

theorem unconditional_stage_seeded {E A B : Type} [Fintype E] [Nonempty E]
    {n fuel : ℕ} (pfx : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (step : E × (Fin n → E) → A → FairStoppedSuffix.Reader B)
    (badB : E × (Fin n → E) → A → B → Prop)
    (admit fault : CofinalIdealWinningFloorCm.Seeded E n fuel → Prop) (L : ℝ)
    (fits : ∀ y, ((pfx y).bind fun a => (step y a).bind fun b => .done (badB y a b)).depth ≤ fuel)
    (cover : ∀ x, admit x → fault x →
      CofinalIdealWinningFloorCm.readEvent
        ((pfx (x.1, x.2.1)).bind fun a =>
          (step (x.1, x.2.1) a).bind fun b => .done (badB (x.1, x.2.1) a b))
        (fun p => p) (List.ofFn x.2.2))
    (paid : ∀ y a, (step y a).mean (fun b => PrivateVirtualUniform.indicator (badB y a b)) ≤ L) :
    PrivateVirtualUniform.prob (fun x => admit x ∧ fault x) ≤ L := by
  have hmono : PrivateVirtualUniform.prob (fun x => admit x ∧ fault x) ≤
      PrivateVirtualUniform.prob (fun x : CofinalIdealWinningFloorCm.Seeded E n fuel =>
        CofinalIdealWinningFloorCm.readEvent
          ((pfx (x.1, x.2.1)).bind fun a =>
            (step (x.1, x.2.1) a).bind fun b => .done (badB (x.1, x.2.1) a b))
          (fun p => p) (List.ofFn x.2.2)) :=
    prob_mono (fun x hx => cover x hx.1 hx.2)
  refine hmono.trans ?_
  let e : CofinalIdealWinningFloorCm.Seeded E n fuel ≃
      (E × (Fin n → E)) × CofinalIdealWinningFloorCm.Word fuel :=
    (Equiv.prodAssoc E (Fin n → E) (CofinalIdealWinningFloorCm.Word fuel)).symm
  have heq : PrivateVirtualUniform.prob (fun x : CofinalIdealWinningFloorCm.Seeded E n fuel =>
        CofinalIdealWinningFloorCm.readEvent
          ((pfx (x.1, x.2.1)).bind fun a =>
            (step (x.1, x.2.1) a).bind fun b => .done (badB (x.1, x.2.1) a b))
          (fun p => p) (List.ofFn x.2.2)) =
      PrivateVirtualUniform.prob (fun z : (E × (Fin n → E)) × CofinalIdealWinningFloorCm.Word fuel =>
        CofinalIdealWinningFloorCm.readEvent
          ((pfx z.1).bind fun a =>
            (step z.1 a).bind fun b => .done (badB z.1 a b))
          (fun p => p) (List.ofFn z.2)) :=
    prob_equiv e (fun z => CofinalIdealWinningFloorCm.readEvent
      ((pfx z.1).bind fun a => (step z.1 a).bind fun b => .done (badB z.1 a b))
      (fun p => p) (List.ofFn z.2))
  rw [heq]
  rw [prob_prod (fun (y : E × (Fin n → E)) (w : CofinalIdealWinningFloorCm.Word fuel) =>
    CofinalIdealWinningFloorCm.readEvent
      ((pfx y).bind fun a => (step y a).bind fun b => .done (badB y a b))
      (fun p => p) (List.ofFn w))]
  have hfibre : ∀ y : E × (Fin n → E),
      PrivateVirtualUniform.prob (fun w : CofinalIdealWinningFloorCm.Word fuel =>
        CofinalIdealWinningFloorCm.readEvent
          ((pfx y).bind fun a => (step y a).bind fun b => .done (badB y a b))
          (fun p => p) (List.ofFn w)) ≤ L := by
    intro y
    rw [CofinalIdealWinningFloorCm.read_mass _ (fun p => p) fuel (fits y)]
    have hbind : ((pfx y).bind fun a => (step y a).bind fun b => .done (badB y a b)).mean
        (fun p => PrivateVirtualUniform.indicator p) =
        (pfx y).mean (fun a => (step y a).mean
          (fun b => PrivateVirtualUniform.indicator (badB y a b))) := by
      rw [Reader.mean_bind]
      congr 1
      funext a
      rw [Reader.mean_bind]
      rfl
    rw [hbind]
    have hle : (pfx y).mean (fun a => (step y a).mean
          (fun b => PrivateVirtualUniform.indicator (badB y a b))) ≤
        (pfx y).mean (fun _ => L) :=
      mean_mono (pfx y) (fun a => paid y a)
    rw [mean_const] at hle
    exact hle
  have hsum : (∑ y : E × (Fin n → E),
      PrivateVirtualUniform.prob (fun w : CofinalIdealWinningFloorCm.Word fuel =>
        CofinalIdealWinningFloorCm.readEvent
          ((pfx y).bind fun a => (step y a).bind fun b => .done (badB y a b))
          (fun p => p) (List.ofFn w))) ≤
      ∑ _y : E × (Fin n → E), L :=
    Finset.sum_le_sum (fun y _ => hfibre y)
  have hcard : (Fintype.card (E × (Fin n → E)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hdiv : (∑ y : E × (Fin n → E),
      PrivateVirtualUniform.prob (fun w : CofinalIdealWinningFloorCm.Word fuel =>
        CofinalIdealWinningFloorCm.readEvent
          ((pfx y).bind fun a => (step y a).bind fun b => .done (badB y a b))
          (fun p => p) (List.ofFn w))) / (Fintype.card (E × (Fin n → E)) : ℝ) ≤
      (∑ _y : E × (Fin n → E), L) / (Fintype.card (E × (Fin n → E)) : ℝ) :=
    div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
  refine hdiv.trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]
  exact le_rfl

end Wave3GConcreteReaderFubiniCm

#print axioms Wave3GConcreteReaderFubiniCm.reader_read_complete
#print axioms Wave3GConcreteReaderFubiniCm.read_take_of_depth_le
#print axioms Wave3GConcreteReaderFubiniCm.readEvent_take_iff
#print axioms Wave3GConcreteReaderFubiniCm.suffix_len_of_prefix_read
#print axioms Wave3GConcreteReaderFubiniCm.mean_avg
#print axioms Wave3GConcreteReaderFubiniCm.reader_mean_comm
#print axioms Wave3GConcreteReaderFubiniCm.mean_mono
#print axioms Wave3GConcreteReaderFubiniCm.mean_const
#print axioms Wave3GConcreteReaderFubiniCm.unconditional_stage_seeded
