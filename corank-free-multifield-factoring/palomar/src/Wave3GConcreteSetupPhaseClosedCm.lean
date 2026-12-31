/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteMainOneSlotLossCm
public import Wave3GConcreteSetupProbeAndSlotCm
public import Wave3GConcreteSetupReadersCm
public import Wave3GConcretePhaseChronologyCm
public import CofinalPrivateOversampleAdmissionCm
public import CofinalIdealPrivatePrefixCm
public import Wave3GOversampleCleanAdmissionCm

@[expose] public section

noncomputable section
namespace Wave3GConcreteSetupPhaseClosedCm

open Filter
open FairStoppedSuffix FairStoppedSuffix.Reader
open CofinalIdealWinningFloorCm (Seeded Word readEvent)
open KalaiCompositeRow (Classes classEquiv)
open Wave3GPrivateTenCenteredVisit (raw)
open PrivateVirtualUniform (prob)

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

/-! ### 1. The six-part setup fault predicate -/

def setupFaultOf {E : Type} {n fuel : ℕ}
    (e1 e2 e3 e4 e5 e6 : Seeded E n fuel → Prop)
    (x : Seeded E n fuel) : Prop :=
  e1 x ∨ e2 x ∨ e3 x ∨ e4 x ∨ e5 x ∨ e6 x

theorem not_setupFaultOf {E : Type} {n fuel : ℕ}
    (e1 e2 e3 e4 e5 e6 : Seeded E n fuel → Prop) (x : Seeded E n fuel) :
    ¬ setupFaultOf e1 e2 e3 e4 e5 e6 x ↔
      ¬ e1 x ∧ ¬ e2 x ∧ ¬ e3 x ∧ ¬ e4 x ∧ ¬ e5 x ∧ ¬ e6 x := by
  unfold setupFaultOf
  constructor
  · intro h
    refine ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)),
      fun h3 => h (Or.inr (Or.inr (Or.inl h3))),
      fun h4 => h (Or.inr (Or.inr (Or.inr (Or.inl h4)))),
      fun h5 => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))),
      fun h6 => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ h
    rcases h with h | h | h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h

/-! ### 2. Generic prefix-mounted sub-stage event -/

def subStageBad {E A B : Type} {n fuel : ℕ}
    (pfx : E × (Fin n → E) → Reader A)
    (step : E × (Fin n → E) → A → Reader B)
    (admitA : E × (Fin n → E) → A → Prop)
    (badB : E × (Fin n → E) → A → B → Prop)
    (x : Seeded E n fuel) : Prop :=
  readEvent
    ((pfx (x.1, x.2.1)).bind fun a =>
      (step (x.1, x.2.1) a).bind fun b => .done (admitA (x.1, x.2.1) a ∧ badB (x.1, x.2.1) a b))
    (fun p => p) (List.ofFn x.2.2)

theorem not_subStageBad_good {E A B : Type} {n fuel : ℕ}
    (pfx : E × (Fin n → E) → Reader A)
    (step : E × (Fin n → E) → A → Reader B)
    (admitA : E × (Fin n → E) → A → Prop)
    (badB : E × (Fin n → E) → A → B → Prop)
    (x : Seeded E n fuel) (a : A) (mid : List Bool) (b : B) (rem : List Bool)
    (hpfx : (pfx (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid))
    (hadmit : admitA (x.1, x.2.1) a)
    (hstep : (step (x.1, x.2.1) a).read mid = some (b, rem))
    (hnot : ¬ subStageBad pfx step admitA badB x) :
    ¬ badB (x.1, x.2.1) a b := by
  intro hbad
  apply hnot
  unfold subStageBad
  rw [Wave3GConcretePhaseChronologyCm.readEvent_bind_done]
  exact ⟨a, mid, b, rem, hpfx, hstep, hadmit, hbad⟩

/-! ### 3. Reader completeness from depth -/

theorem reader_read_some_of_depth_le {A : Type} (r : Reader A) (bits : List Bool)
    (h : r.depth ≤ bits.length) :
    ∃ b rem, r.read bits = some (b, rem) := by
  induction r generalizing bits with
  | done a => exact ⟨a, bits, rfl⟩
  | draw l r ihl ihr =>
    cases bits with
    | nil =>
      simp only [Reader.depth, List.length_nil] at h
      omega
    | cons bit rest =>
      cases bit with
      | false =>
        simp only [Reader.read]
        exact ihl rest (by simp only [Reader.depth, List.length_cons] at h; omega)
      | true =>
        simp only [Reader.read]
        exact ihr rest (by simp only [Reader.depth, List.length_cons] at h; omega)

/-! ### 4. The Main pool event -/

def eMainPool (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (Bpriv ζ Bcol : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh)) : Prop :=
  ∃ res tail,
    (CofinalIdealPrivatePrefixCm.screens rh cg (classEquiv.symm x.1)
      (fun i => classEquiv.symm (x.2.1 i))
      CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (res, tail) ∧
    readEvent
      (Wave3GConcreteMainOneSlotLossCm.mainOneSlotFailed (u * v)
        (Wave3GPrivateTenMainInputs.degree (u * v) - 2) Bcol)
      (fun b => b = true) (tail.take fresh)

theorem eMainPool_bound (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {Bcol Bpriv ζ : ℚ}
    (hBcolPos : (0 : ℝ) < Bcol) (hzSmall : (ζ : ℝ) ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, ∀ (odd : Odd N) (rough : MainPrivateGenusLimit.Rough N)
      (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)],
      u * v = N → ∀ (before fresh : ℕ),
      (Wave3GPrivateTenMainInputs.degree (u * v) - 2) + 2 ≤ (u * v).size →
      ∀ (admit : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) → Prop),
      let cg := Link1AcceptedClosure.production_character_grh grh
      (∀ (seed : KalaiClassLaw.Reduced (u * v))
        (draws : Fin (raw (u * v) Bpriv ζ) → KalaiClassLaw.Reduced (u * v)),
        (CofinalIdealPrivatePrefixCm.screens rh cg seed draws
          CofinalPrivateHistoryPlanCm.empty).depth ≤ before) →
      (CofinalMainPoolAdmissionCm.field (u * v)
        (Wave3GPrivateTenMainInputs.degree (u * v) - 2) 1 Bcol).depth ≤ fresh →
      (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * IntegerInputScales.H (u * v)) ≤ prob admit →
      prob (fun x => admit x ∧ eMainPool rh cg Bpriv ζ Bcol before fresh x) ≤
        (1 / 50 : ℝ) * prob admit := by
  filter_upwards [Wave3GConcreteMainOneSlotLossCm.main_one_slot_failed_relative rh grh
    hBcolPos hzSmall] with N hN
  intro odd rough u v _ _ _ hNuv before fresh dim admit _cg prefixFits fieldFits floor
  subst hNuv
  exact hN odd rough u v rfl (Wave3GPrivateTenMainInputs.degree (u * v) - 2) before fresh
    dim admit prefixFits fieldFits floor

/-! ### 5. Deterministic extraction from `¬ eMainPool` -/

theorem not_eMainPool_reader_false (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (Bpriv ζ Bcol : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh))
    (hnot : ¬ eMainPool rh cg Bpriv ζ Bcol before fresh x)
    (hA : CofinalPrivateHistoryPlanCm.History)
    (afterA : List Bool)
    (hscreens : (CofinalIdealPrivatePrefixCm.screens rh cg (classEquiv.symm x.1)
      (fun i => classEquiv.symm (x.2.1 i))
      CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) =
        some (.complete hA, afterA))
    (hfield : (CofinalMainPoolAdmissionCm.field (u * v)
      (Wave3GPrivateTenMainInputs.degree (u * v) - 2) 1 Bcol).depth ≤ fresh)
    (hlen : fresh ≤ afterA.length) :
    ∃ rest,
      (Wave3GConcreteMainOneSlotLossCm.mainOneSlotFailed (u * v)
        (Wave3GPrivateTenMainInputs.degree (u * v) - 2) Bcol).read
          (afterA.take fresh) = some (false, rest) := by
  have hdepth : (Wave3GConcreteMainOneSlotLossCm.mainOneSlotFailed (u * v)
      (Wave3GPrivateTenMainInputs.degree (u * v) - 2) Bcol).depth ≤ fresh :=
    (Wave3GConcreteMainOneSlotLossCm.depth_le_field (u * v)
      (Wave3GPrivateTenMainInputs.degree (u * v) - 2) Bcol).trans hfield
  have hlen' : fresh ≤ (afterA.take fresh).length := by
    rw [List.length_take]
    omega
  obtain ⟨b, rest, hread⟩ :=
    reader_read_some_of_depth_le _ (afterA.take fresh) (hdepth.trans hlen')
  refine ⟨rest, ?_⟩
  cases b with
  | false => exact hread
  | true =>
    exfalso
    apply hnot
    refine ⟨.complete hA, afterA, hscreens, ?_⟩
    unfold readEvent
    exact ⟨true, rest, hread, rfl⟩

theorem not_eMainPool_dichotomy (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (Bpriv ζ Bcol : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh))
    (hnot : ¬ eMainPool rh cg Bpriv ζ Bcol before fresh x)
    (hA : CofinalPrivateHistoryPlanCm.History)
    (afterA : List Bool)
    (hscreens : (CofinalIdealPrivatePrefixCm.screens rh cg (classEquiv.symm x.1)
      (fun i => classEquiv.symm (x.2.1 i))
      CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) =
        some (.complete hA, afterA))
    (hfield : (CofinalMainPoolAdmissionCm.field (u * v)
      (Wave3GPrivateTenMainInputs.degree (u * v) - 2) 1 Bcol).depth ≤ fresh)
    (hlen : fresh ≤ afterA.length) :
    (∃ Q r mid leaf rest,
      (FreshAddressTapeCm.reader (u * v) (Wave3GPrivateTenMainInputs.fieldHeight (u * v))).read
        (afterA.take fresh) = some (.row (Q, r), mid) ∧
      (RetimedMainNoiseSlotCm.reader
        (RetimedMainExactSetupCm.sigma (u * v) Bcol) (u * v)
        (Wave3GPrivateTenMainInputs.degree (u * v) - 2) Q r).read mid =
          some (.row leaf, rest) ∧
      (CofinalMainPoolAdmissionCm.field (u * v)
        (Wave3GPrivateTenMainInputs.degree (u * v) - 2) 1 Bcol).read
          (afterA.take fresh) =
        some (some (CofinalMainPoolLawCm.raw leaf), rest)) ∨
    (∃ Q r mid d safe rest,
      (FreshAddressTapeCm.reader (u * v) (Wave3GPrivateTenMainInputs.fieldHeight (u * v))).read
        (afterA.take fresh) = some (.row (Q, r), mid) ∧
      (RetimedMainNoiseSlotCm.reader
        (RetimedMainExactSetupCm.sigma (u * v) Bcol) (u * v)
        (Wave3GPrivateTenMainInputs.degree (u * v) - 2) Q r).read mid =
          some (.factor d safe, rest)) := by
  obtain ⟨rest, hfalse⟩ :=
    not_eMainPool_reader_false rh cg Bpriv ζ Bcol before fresh x hnot hA afterA
      hscreens hfield hlen
  have hdich := Wave3GConcreteMainOneSlotLossCm.not_mainOneSlotFailed_dichotomy
    (N := u * v) (n := Wave3GPrivateTenMainInputs.degree (u * v) - 2) Bcol hfalse
  rcases hdich with ⟨Q, r, mid, leaf, h1, h2, h3⟩ | ⟨Q, r, mid, d, safe, h1, h2⟩
  · exact Or.inl ⟨Q, r, mid, leaf, rest, h1, h2, h3⟩
  · exact Or.inr ⟨Q, r, mid, d, safe, rest, h1, h2⟩

/-! ### 6. Combined eventual six-stage bound -/

theorem setup_combined_eventual (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {Bcol Bpriv ζ : ℚ}
    (hBcolPos : (0 : ℝ) < Bcol) (hzSmall : (ζ : ℝ) ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, ∀ (odd : Odd N) (rough : MainPrivateGenusLimit.Rough N)
      (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)],
      u * v = N → ∀ (before fresh : ℕ),
      (Wave3GPrivateTenMainInputs.degree (u * v) - 2) + 2 ≤ (u * v).size →
      ∀ (admit : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) → Prop)
        (e2 e3 e4 e5 e6 : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) → Prop),
      let cg := Link1AcceptedClosure.production_character_grh grh
      (∀ (seed : KalaiClassLaw.Reduced (u * v))
        (draws : Fin (raw (u * v) Bpriv ζ) → KalaiClassLaw.Reduced (u * v)),
        (CofinalIdealPrivatePrefixCm.screens rh cg seed draws
          CofinalPrivateHistoryPlanCm.empty).depth ≤ before) →
      (CofinalMainPoolAdmissionCm.field (u * v)
        (Wave3GPrivateTenMainInputs.degree (u * v) - 2) 1 Bcol).depth ≤ fresh →
      (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * IntegerInputScales.H (u * v)) ≤ prob admit →
      (∀ x, admit x →
        setupFaultOf (eMainPool rh cg Bpriv ζ Bcol before fresh) e2 e3 e4 e5 e6 x →
        eMainPool rh cg Bpriv ζ Bcol before fresh x ∨ e2 x ∨ e3 x ∨ e4 x ∨ e5 x ∨ e6 x) →
      prob (fun x => admit x ∧ e2 x) ≤ (1 / 64 : ℝ) * prob admit →
      prob (fun x => admit x ∧ e3 x) ≤ (1 / 100 : ℝ) * prob admit →
      prob (fun x => admit x ∧ e4 x) ≤ (1 / 64 : ℝ) * prob admit →
      prob (fun x => admit x ∧ e5 x) ≤ (1 / 100 : ℝ) * prob admit →
      prob (fun x => admit x ∧ e6 x) ≤ (1 / 64 : ℝ) * prob admit →
      prob (fun x => admit x ∧
        setupFaultOf (eMainPool rh cg Bpriv ζ Bcol before fresh) e2 e3 e4 e5 e6 x) ≤
        Wave3GConstantBatch.phasePrice .setup * prob admit := by
  filter_upwards [eMainPool_bound rh grh hBcolPos hzSmall] with N hN
  intro odd rough u v _ _ _ hNuv before fresh dim admit e2 e3 e4 e5 e6
    _cg prefixFits fieldFits floor hCover h2 h3 h4 h5 h6
  subst hNuv
  have h1 := hN odd rough u v rfl before fresh dim admit prefixFits fieldFits floor
  exact Wave3GConcreteSetupReadersCm.setup_six_part_bound_assembled
    admit (setupFaultOf (eMainPool rh (Link1AcceptedClosure.production_character_grh grh)
      Bpriv ζ Bcol before fresh) e2 e3 e4 e5 e6)
    (eMainPool rh (Link1AcceptedClosure.production_character_grh grh)
      Bpriv ζ Bcol before fresh) e2 e3 e4 e5 e6
    hCover h1 h2 h3 h4 h5 h6

/-! ### 7. Deterministic unpacking of `¬ setupBad` -/

theorem not_setupBad_unpack (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (Bpriv ζ Bcol : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh))
    (admit : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) → Prop)
    (e2 e3 e4 e5 e6 : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) → Prop)
    (_hadmit : admit x)
    (hA : CofinalPrivateHistoryPlanCm.History)
    (afterA : List Bool)
    (hscreens : (CofinalIdealPrivatePrefixCm.screens rh cg (classEquiv.symm x.1)
      (fun i => classEquiv.symm (x.2.1 i))
      CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) =
        some (.complete hA, afterA))
    (hnot : ¬ setupFaultOf (eMainPool rh cg Bpriv ζ Bcol before fresh) e2 e3 e4 e5 e6 x)
    (hfield : (CofinalMainPoolAdmissionCm.field (u * v)
      (Wave3GPrivateTenMainInputs.degree (u * v) - 2) 1 Bcol).depth ≤ fresh)
    (hlen : fresh ≤ afterA.length) :
    ¬ eMainPool rh cg Bpriv ζ Bcol before fresh x ∧
      ∃ rest,
        (Wave3GConcreteMainOneSlotLossCm.mainOneSlotFailed (u * v)
          (Wave3GPrivateTenMainInputs.degree (u * v) - 2) Bcol).read
            (afterA.take fresh) = some (false, rest) := by
  have hsplit := (not_setupFaultOf _ e2 e3 e4 e5 e6 x).mp hnot
  have hnotMain : ¬ eMainPool rh cg Bpriv ζ Bcol before fresh x := hsplit.1
  exact ⟨hnotMain,
    not_eMainPool_reader_false rh cg Bpriv ζ Bcol before fresh x hnotMain hA afterA
      hscreens hfield hlen⟩

end Wave3GConcreteSetupPhaseClosedCm

#print axioms Wave3GConcreteSetupPhaseClosedCm.setupFaultOf
#print axioms Wave3GConcreteSetupPhaseClosedCm.not_setupFaultOf
#print axioms Wave3GConcreteSetupPhaseClosedCm.subStageBad
#print axioms Wave3GConcreteSetupPhaseClosedCm.not_subStageBad_good
#print axioms Wave3GConcreteSetupPhaseClosedCm.reader_read_some_of_depth_le
#print axioms Wave3GConcreteSetupPhaseClosedCm.eMainPool
#print axioms Wave3GConcreteSetupPhaseClosedCm.eMainPool_bound
#print axioms Wave3GConcreteSetupPhaseClosedCm.not_eMainPool_reader_false
#print axioms Wave3GConcreteSetupPhaseClosedCm.not_eMainPool_dichotomy
#print axioms Wave3GConcreteSetupPhaseClosedCm.setup_combined_eventual
#print axioms Wave3GConcreteSetupPhaseClosedCm.not_setupBad_unpack
