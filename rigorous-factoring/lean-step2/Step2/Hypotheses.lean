import Step2.Program

/-!
# Step 2, phase A: the frozen hypothesis interface

One structure per row of HYPOTHESES.md. Line numbers refer to the frozen supplement
`supplement-c2.15463.tex`; `[K, p. N]` to the pinned KeyBreak primary.

Rules enforced by the interface (checked by `grep`; see PHASE-B.md):
* no hypothesis mentions `fastEpoch`, `factorR09`, `ctrlRun`, `totalCost`, `expectedCost`,
  `cR09` or `Ledger.budget`;
* stage hypotheses speak about **one call** of one stage (`Stages` field) or about one stage
  law, never about a whole epoch;
* H01 and H02 are closed number-theoretic statements with no program symbols.

Asymptotic form: `∀ η > 0, ∀ᶠ a in atTop, …` with `a` the cofactor handed to an epoch; every
moving index (band, cell, field, prime, request) sits *inside* the eventual quantifier.
-/

namespace Step2.Hyp

open Step2 Step2.Program Filter Topology MeasureTheory

open Classical

/-! ## Shared notation -/

/-- `t_X = √(log X · log log X)` (line 1635). -/
noncomputable def tX (X : ℕ) : ℝ := Real.sqrt (Real.log X * Real.log (Real.log X))

/-- `h` is `y`-smooth. -/
def IsSmooth (y : ℝ) (h : ℕ) : Prop := ∀ q ∈ h.primeFactors, (q : ℝ) ≤ y

/-- A coordinate has at least `k_h` distinct prime factors in band `h` lying in `G`, for every
band (the private shape lower count). -/
def ShapeIn (a : ℕ) (G : Set ℕ) (c : ℕ) : Prop :=
  ∀ h : Fin Ledger.m, slots a h ≤ (c.primeFactors.filter fun p => InBand a h p ∧ p ∈ G).card

/-- The coordinate has the required `k_l` band primes in every band `l` before stage `h`
(what a passed stage certifies, lines 1840–1844). -/
def DivisibleThrough (a : ℕ) (h : Fin Ledger.m) (c : ℕ) : Prop :=
  ∀ l : Fin Ledger.m, l < h → slots a l ≤ (c.primeFactors.filter fun p => InBand a l p).card

open Classical in
/-- Fraction of a cell that is not good. -/
noncomputable def badFrac (good : ℕ → Prop) (cell : Finset ℕ) : ENNReal :=
  ((cell.filter fun p => ¬ good p).card : ENNReal) / (cell.card : ENNReal)

/-- Indicator vector of a list of row indices. -/
def indicator (h : ℕ) (dep : List ℕ) : Fin h → ZMod 2 := fun i => if i.val ∈ dep then 1 else 0

/-- A nonempty left dependence of the retained rows (what the kernel step verifies). -/
def IsDependence (M : SparseF2) (dep : List ℕ) : Prop :=
  dep ≠ [] ∧ M.mat.mulVec (indicator M.h dep) = 0

/-- `F` is a possible original field draw at input `a` (stage hypotheses quantify only over
these, so that behaviour on inputs the program never produces cannot falsify them). -/
def IsDraw (S : Stages) (a : ℕ) (F : FieldData) : Prop := ∃ ω i, (S.rawField a ω i).val = F

/-- Per-tag bill bound for one stage call: tag `t` with coefficient `some c` may charge at most
`exp((c + η) Λ(a))`; a tag with `none` must charge nothing. -/
def BillBound (coef : ChargeTag → Option ℝ) (η : ℝ) (a : ℕ) (b : Bill) : Prop :=
  ∀ t : ChargeTag, ((b.part (· = t) : ℕ) : ℝ) ≤
    match coef t with
    | some c => Real.exp ((c + η) * Λ a)
    | none => 0

/-- Sub-leading tags are allowed everywhere at coefficient 0. -/
def subOnly (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row _ => none

/-- Ledger coefficient of an "other" row as a real number (step 1 `Ledger.realCharge`). -/
noncomputable def rowCoef (r : Ledger.OtherRow) : ℝ := Ledger.realCharge (.other r)

/-- Admission coefficient `b + ξ` (step 1 `Ledger.admissions`). -/
noncomputable def admissionCoef : ℝ := (Ledger.admissions : ℝ)

/-- Allowed tags of one top request: the six public search prices and trial division/setup,
each per request, i.e. the ledger row minus the admission count `b + ξ`. -/
noncomputable def requestCoef (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row (.other .rawNear) => some (rowCoef .rawNear - admissionCoef)
  | .row (.other .rawFar) => some (rowCoef .rawFar - admissionCoef)
  | .row (.other .rawTop) => some (rowCoef .rawTop - admissionCoef)
  | .row (.other .recognitionNear) => some (rowCoef .recognitionNear - admissionCoef)
  | .row (.other .recognitionFar) => some (rowCoef .recognitionFar - admissionCoef)
  | .row (.other .recognitionTop) => some (rowCoef .recognitionTop - admissionCoef)
  | .row (.other .trialDivisionSetup) => some (rowCoef .trialDivisionSetup - admissionCoef)
  | .row _ => none

/-- Allowed tags of matrix assembly (H.21/E.27, H.27 signs, sorting). -/
noncomputable def assembleCoef (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row (.other .assembly) => some (rowCoef .assembly)
  | .row (.other .retainedSigns) => some (rowCoef .retainedSigns)
  | .row (.other .sorting) => some (rowCoef .sorting)
  | .row (.other .expandedSigns) => some (rowCoef .expandedSigns)
  | .row _ => none

/-- Allowed tags of the integral lift ([R] §9 with the 18/17 multiplier). -/
noncomputable def liftCoef (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row (.other .products) => some (rowCoef .products)
  | .row (.other .rootVerification) => some (rowCoef .rootVerification)
  | .row _ => none

/-- Allowed tags of one probe proposal (short probes: coefficient 0, lines 1063–1066). -/
noncomputable def probeCoef (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row (.other .shortProbes) => some (rowCoef .shortProbes)
  | .row _ => none

/-! ## A. Closed number-theoretic hypotheses (no program symbols) -/

/-- **H01 SmoothOrders** (§12, eq. (6) and its scalar-exponent form; lines 1633–1721,
1809–1821; Younis Thm 1.3 and §7.1 under RH). For scalar exponent `l`, a fixed exceptional
prime set `S` with `O(X^{5/6})` members in each dyadic cell; every other prime `p ∈ (X, 2X]`
has at least `√p · exp(-(1/(2l)+η) t_X)` integers `h ∈ (p+2, p+√p/2)`, `h ≡ 2 (mod 4)`,
that are `exp(l t_X)`-smooth. -/
structure SmoothOrders (l : ℝ) : Prop where
  holds : ∃ S : Set ℕ,
    (∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      (((Finset.Ioc X (2 * X)).filter fun p => p ∈ S).card : ℝ) ≤ C * (X : ℝ) ^ (5 / 6 : ℝ)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, ∀ p ∈ Finset.Ioc X (2 * X), p.Prime → p ∉ S →
      Real.sqrt p * Real.exp (-(1 / (2 * l) + η) * tX X) ≤
        (((Finset.Ioo (p + 2) (p + p)).filter fun (h : ℕ) =>
            ((h : ℝ) < p + Real.sqrt p / 2) ∧ h % 4 = 2 ∧
              IsSmooth (Real.exp (l * tX X)) h).card : ℝ)

/-- Number of points (with infinity) of `Y² = X³ + AX + B` over `𝔽_p`, residues as naturals. -/
def curvePoints (p A B : ℕ) : ℕ :=
  1 + ((Finset.range p ×ˢ Finset.range p).filter fun xy =>
    (xy.2 ^ 2) % p = (xy.1 ^ 3 + A * xy.1 + B) % p).card

/-- **H02 CurveMass** (§12, lines 1722–1753; Deuring, the class-number formula and
`L(1, χ_{D₀}) ≫ 1/log log p` under Dirichlet GRH). For every prime `p > 3` and every trace
`0 < |t| < √p/2`, at least `c p^{3/2} / (log p)²` nonsingular short models over `𝔽_p` have
exactly `p + 1 − t` points. -/
structure CurveMass : Prop where
  holds : ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → 3 < p → ∀ t : ℤ, 0 < |t| →
    (|t| : ℝ) < Real.sqrt p / 2 →
      c * (p : ℝ) ^ (3 / 2 : ℝ) / Real.log p ^ 2 ≤
        (((Finset.range p ×ˢ Finset.range p).filter fun AB =>
            (4 * AB.1 ^ 3 + 27 * AB.2 ^ 2) % p ≠ 0 ∧
              (curvePoints p AB.1 AB.2 : ℤ) = p + 1 - t).card : ℝ)

/-! ## B. Stage-law hypotheses (one stage, one call or one law) -/

/-- **H03 FieldLaw** (H.1 transfer and G.20; lines 165–200, 1933–1950; [K, pp. 104–110]).
(i) The original draw passes acceptance (or exits with a factor) with probability bounded
below. (ii) Given the rational environment `(Q, r₀)`, one raw divisibility `q ∣ F(x, y)` at a
point with `y` and `G(x, y)` units mod `q`, for a prime `U < q ≤ Y_max`, `q ∤ a`, has
probability at most `C/q`, up to the finite-law transfer error `C Y³ e^{-n^{10}}`. Both refer
to the **original** draw before acceptance. -/
structure FieldLaw (S : Stages) : Prop where
  accept : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ᶠ a in atTop,
    ENNReal.ofReal p₀ ≤ Prog.prob (S.rawField a >>= S.acceptField a) (fun r => ¬ r = .fail)
  divisibility : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in atTop, ∀ (e : ℤ × ℤ) (x y : ℤ) (q : ℕ),
    q.Prime → cutU a < q → q ≤ yMax a → ¬ q ∣ a → ¬ (q : ℤ) ∣ y → ¬ (q : ℤ) ∣ (e.1 * x - e.2 * y) →
      Prog.prob (S.rawField a) (fun F => F.env = e ∧ (q : ℤ) ∣ F.evalF x y) ≤
        ENNReal.ofReal (C / q) * Prog.prob (S.rawField a) (fun F => F.env = e) +
          ENNReal.ofReal (C * (yMax a : ℝ) ^ 3 * Real.exp (-((bitLen a : ℝ) ^ 10)))

/-- **H04 GoodSupply** (G.40–G.55 as used in lines 352–378 and 971–1003, with the local
inputs G.6–G.38 of lines 201–351 and 1177–1254). For the existential good-prime predicate
`good F p` of [K], the expected bad fraction of every complete private cell under the
original field law is at most `ε(a)`, and `#cells · ε → 0` (paper: `D^{-Ω(A)} + e^{-Ω(Λ_d)}`
against `D^{O(1)}` cells). Markov at 1/4 and the union over cells are proved, not assumed. -/
structure GoodSupply (S : Stages) (good : FieldData → ℕ → Prop) : Prop where
  bad : ∃ ε : ℕ → ℝ, Tendsto (fun a => ((cells a).length : ℝ) * ε a) atTop (𝓝 0) ∧
    ∀ᶠ a in atTop, ∀ cell ∈ cells a,
      Prog.expect (S.rawField a) (fun o => badFrac (good o.val) cell) ≤ ENNReal.ofReal (ε a)

/-- **H05 GoodRequest** (H.2–H.4, H.15–H.17 with the §13 top test and 16-fold caps;
lines 404–416, 1995–2022; [K, pp. 128–134]). One top request at a good prime of its band
fails (no tree, no factor) with probability at most `1/(4 K_t)`, uniformly in the field,
band, prime and public history (a request reads only fresh bits). -/
structure GoodRequest (S : Stages) (good : FieldData → ℕ → Prop) : Prop where
  success : ∀ᶠ a in atTop, ∀ (F : FieldData) (h : Fin Ledger.m) (p : ℕ), IsDraw S a F →
    InBand a h p → good F p →
    Prog.prob (S.topRequest a F h p) (fun r => r = .fail) ≤ ENNReal.ofReal (1 / (4 * Kt a))

/-- **H06 PrivateShapes** (H.20 central tuples on both coordinates, constant 1024; lines
386–394, 1822–1839; [K, pp. 134–136], [R] §2). For every prime set `G` holding at least half
of every complete cell, one shape draw has both coordinates with the required band primes
from `G` with probability at least `1/P'`. -/
structure PrivateShapes (S : Stages) : Prop where
  lower : ∀ᶠ a in atTop, ∀ (F : FieldData) (G : Set ℕ), IsDraw S a F →
    (∀ cell ∈ cells a, (cell.card : ℝ) ≤ 2 * ((cell.filter fun p => p ∈ G).card : ℝ)) →
      (invShapeProb a : ENNReal)⁻¹ ≤
        Prog.prob (S.drawShape a F) (fun r =>
          ∃ sh : Shape, r = .ok sh ∧ ShapeIn a G sh.pub.coords.1 ∧ ShapeIn a G sh.pub.coords.2)

/-- **H07 StoppedArrivals** ([R] §§4–6 full-band reciprocal divisor cover, factorial rebates,
first-band square-class estimate under GRH; lines 394–400, 1840–1847). `R_s` times the
probability that a shape draw is divisible through stage `h` is at most
`exp((b + ξ + Σ_{l ≥ h} A_l / 3 + η) Λ)`, the step-1 arrival coefficient. -/
structure StoppedArrivals (S : Stages) : Prop where
  arrivals : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ (F : FieldData) (h : Fin Ledger.m), IsDraw S a F →
    (shapeCap S a : ENNReal) *
        Prog.prob (S.drawShape a F) (fun r => ∃ sh : Shape, r = .ok sh ∧
          DivisibleThrough a h sh.pub.coords.1 ∧ DivisibleThrough a h sh.pub.coords.2) ≤
      ENNReal.ofReal (Real.exp
        (((Ledger.b + Ledger.ξ + Ledger.tailMass (bandIdx h) / 3 : ℚ) + η) * Λ a))

/-- **H08 ProbeSupply** (Cureton–Thorner Thm 1.1 strip `β ≤ 31/32`, Lagarias–Odlyzko, KeyBreak
E.2, H.22–H.26; lines 1028–1066). For the existential class set `classes a F` (nontrivial
classes of `H_{D_f}`, at most `2^{h*}` with `h*` polynomial) and detection relation, one
proposal is accepted with probability `≥ 1/poly(n)`, and an accepted proposal detects any
fixed class with conditional probability `≥ 1/(20 d)`. The H.22/H.24 caps make `t*` samples
enough for the union over classes. -/
structure ProbeSupply (S : Stages) (classes : ℕ → FieldData → Finset ℕ)
    (detects : ℕ → FieldData → ℕ → Probe → Prop) : Prop where
  /-- `|classes| ≤ 2^{h*}` with `h* ≤ (n+1)^{k₁}`, and H.22's `t*` pays the union over classes. -/
  classes_poly : ∃ k₁ : ℕ, ∀ᶠ a in atTop, ∀ F : FieldData, IsDraw S a F →
    ((classes a F).card : ℝ) ≤ 2 ^ (((bitLen a : ℝ) + 1) ^ k₁) ∧
    40 * ((schedule a).d : ℝ) * ((bitLen a : ℝ) + 1) ^ (k₁ + 1) ≤ S.probeCount a
  /-- Acceptance `≫ 1/(d S*) ≥ 1/(n+1)^{k₂}`, and H.24's proposal cap pays for `t*` acceptances. -/
  accept_poly : ∃ k₂ : ℕ, ∀ᶠ a in atTop, ∀ F : FieldData, IsDraw S a F →
    ENNReal.ofReal (1 / ((bitLen a : ℝ) + 1) ^ k₂) ≤
      Prog.prob (S.probeSample a F) (fun r => ∃ p, r = .ok (some p)) ∧
    8 * ((bitLen a : ℝ) + 1) ^ k₂ * S.probeCount a ≤ S.probeCap a
  /-- An accepted proposal detects a fixed class with conditional probability `≥ 1/(20d)`. -/
  detect : ∀ᶠ a in atTop, ∀ (F : FieldData), IsDraw S a F → ∀ γ ∈ classes a F,
    Prog.prob (S.probeSample a F) (fun r => ∃ p, r = .ok (some p)) / (20 * (schedule a).d) ≤
      Prog.prob (S.probeSample a F) (fun r => ∃ p, r = .ok (some p) ∧ detects a F γ p)

/-- The probe table detects every class. -/
def Separates (classes : ℕ → FieldData → Finset ℕ) (detects : ℕ → FieldData → ℕ → Probe → Prop)
    (a : ℕ) (F : FieldData) (probes : List Probe) : Prop :=
  ∀ γ ∈ classes a F, ∃ p ∈ probes, detects a F γ p

/-- **H09 Backend** (H.21, E.17, E.27, H.28–H.30 and [R] §9; lines 2024–2041, 2088–2107;
[K, pp. 90–96, 135–142]). For valid rows, a probe table that separates the classes, and a
verified dependence of the assembled matrix, the integral lift returns a public `X` with
`X² ≡ ∏ sq_i (mod a)` (or a proper-factor exit), on every tape. -/
structure Backend (S : Stages) (classes : ℕ → FieldData → Finset ℕ)
    (detects : ℕ → FieldData → ℕ → Probe → Prop)
    (valid : ℕ → FieldData → PublicRow → Prop) : Prop where
  square : ∀ᶠ a in atTop, ∀ (F : FieldData) (probes : List Probe) (pubs : List PublicRow)
    (dep : List ℕ) (ω : Tape) (i : ℕ) (ω' : Tape) (j : ℕ), IsDraw S a F →
    (∀ r ∈ pubs, valid a F r) → Separates classes detects a F probes →
    IsDependence (S.assemble a F probes pubs ω i).val dep →
      match (S.liftRoot a F pubs dep ω' j).val with
      | .ok X => X ^ 2 % a = (dep.map fun k => (pubs.getD k ⟨[], 1⟩).sq).prod % a
      | .split _ => True
      | .fail => False

/-- **H10 RootFibre** (E.5; lines 417–421, 485–489, 1856–1859, 2147–2152; [K, pp. 90–93]).
Given the public part of a shape, its private root is uniform on the fibre of square roots:
the shape law is invariant under multiplying the root by any square root of unity mod `a`. -/
structure RootFibre (S : Stages) : Prop where
  symm : ∀ᶠ a in atTop, ∀ (F : FieldData) (ζ : ℕ), IsDraw S a F → Nat.Coprime ζ a →
    ζ ^ 2 % a = 1 % a →
    ∀ (pub : ShapePublic) (r : ℕ), r < a →
      Prog.prob (S.drawShape a F) (fun x => x = .ok ⟨pub, r⟩) =
        Prog.prob (S.drawShape a F) (fun x => x = .ok ⟨pub, (ζ * r) % a⟩)

/-! ## C. Stage contracts (deterministic, discharged by transcription in phase B) -/

/-- **H11 StageContracts**: per-tape soundness and cost caps of the cited stages. These are
facts about the transcription, not analytic estimates; each field cites its source. -/
structure StageContracts (S : Stages) (valid : ℕ → FieldData → PublicRow → Prop) : Prop where
  /-- H.1: acceptance keeps the original field (lines 168–170). -/
  acceptSame : ∀ a F ω i F', (S.acceptField a F ω i).val = .ok F' → F' = F
  /-- E.5 records: a reduced unit root of the public square (lines 421, 1856–1859). -/
  shapeRoot : ∀ a F ω i (sh : Shape), 2 ≤ a → (S.drawShape a F ω i).val = .ok sh →
    sh.root < a ∧ Nat.Coprime sh.root a ∧ sh.root ^ 2 % a = sh.pub.sq % a
  /-- H.5/H.21: rows are verified and carry the shape's public square (lines 1976–1979). -/
  rowSound : ∀ a F pub ts r, S.assembleRow a F pub ts = some r → valid a F r ∧ r.sq = pub.sq
  /-- [R] §§3–6: a passed stage certifies `k_h` distinct band primes in each harvest. -/
  passSound : ∀ a h pub (r : Harvest × Harvest), S.harvestPass a h pub r = true →
    slots a h ≤ (r.1.primes.filter fun p => decide (InBand a h p)).dedup.length ∧
    slots a h ≤ (r.2.primes.filter fun p => decide (InBand a h p)).dedup.length
  /-- [R] §§3–6: harvests with `k_h` distinct band primes on both coordinates pass. -/
  passComplete : ∀ a h pub (r : Harvest × Harvest),
    slots a h ≤ (r.1.primes.filter fun p => decide (InBand a h p)).dedup.length →
    slots a h ≤ (r.2.primes.filter fun p => decide (InBand a h p)).dedup.length →
    S.harvestPass a h pub r = true
  /-- H.21: the padded matrix is `(C+1) × (C+1)`, at most `C` columns, one row per input row. -/
  assembleShape : ∀ a F probes pubs ω i, pubs.length = S.columnBound a + 1 →
    (S.assemble a F probes pubs ω i).val.h = S.columnBound a + 1 ∧
    ∀ e ∈ (S.assemble a F probes pubs ω i).val.entries, e.1 < pubs.length ∧ e.2 < S.columnBound a
  /-- H.21: `C` has coefficient `b` (lines 474–475). -/
  columnCoef : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop,
    ((S.columnBound a : ℝ) + 1) ≤ Real.exp (((Ledger.b : ℝ) + η) * Λ a)
  /-- H.30–H.32: `L_c` is polynomial and pays the screen misses `2n e^{-64 L_c}` (lines 1852–1853). -/
  confidence : (∃ k : ℕ, ∀ᶠ a in atTop, (S.confidence a : ℝ) ≤ ((bitLen a : ℝ) + 1) ^ k) ∧
    Tendsto (fun a => (bitLen a : ℝ) * Real.exp (-64 * (S.confidence a : ℝ))) atTop (𝓝 0)
  /-- Per-call cost caps on every tape, by ledger tag. -/
  costField : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F ω i, IsDraw S a F →
    BillBound subOnly η a (S.rawField a ω i).bill ∧ BillBound subOnly η a (S.acceptField a F ω i).bill
  costProbe : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F ω i, IsDraw S a F →
    BillBound probeCoef η a (S.probeSample a F ω i).bill
  costShape : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F ω i, IsDraw S a F →
    BillBound subOnly η a (S.drawShape a F ω i).bill
  costRequest : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F h p ω i, IsDraw S a F →
    BillBound requestCoef η a (S.topRequest a F h p ω i).bill
  costAssemble : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F probes pubs ω i, IsDraw S a F →
    probes.length ≤ S.probeCount a → pubs.length ≤ S.columnBound a + 1 → BillBound assembleCoef η a (S.assemble a F probes pubs ω i).bill
  costLift : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F pubs dep ω i, IsDraw S a F →
    pubs.length ≤ S.columnBound a + 1 → dep.length ≤ S.columnBound a + 1 → BillBound liftCoef η a (S.liftRoot a F pubs dep ω i).bill
  /-- **Size contract, part 1** (new H11 field, added 2026-11-29 with Diana's approval).
  Shape coordinates have polynomial bit length ("all numerical values have polynomial bit
  length", lines 2026–2029). The private screen charges `z (bit c + 1)^8` per trial and runs
  `4 bit c + 4` tree nodes per coordinate `c` (lines 1754–1808, 1971–1976); the ledger's screen
  row `τ w_h` (lines 394–400) assumes `bit c = poly(n)`. -/
  shapeSize : ∃ k : ℕ, ∀ᶠ a in atTop, ∀ F ω i (sh : Shape), IsDraw S a F →
    (S.drawShape a F ω i).val = .ok sh →
    bitLen sh.pub.coords.1 ≤ (bitLen a + 1) ^ k ∧ bitLen sh.pub.coords.2 ≤ (bitLen a + 1) ^ k
  /-- **Size contract, part 2** (new H11 field, added 2026-11-29 with Diana's approval).
  The assembled matrix has `s_A ≤ h exp(o(Λ))` entries, `h = C + 1` (lines 2031–2035). The
  Wiedemann charge `k h (s_A + h) poly(n)` and the `dependence` row `2b` assume it
  (lines 2036, 2081–2084). -/
  entryCount : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F probes pubs ω i, IsDraw S a F →
    probes.length ≤ S.probeCount a → pubs.length ≤ S.columnBound a + 1 →
    ((S.assemble a F probes pubs ω i).val.entries.length : ℝ) ≤
      ((S.columnBound a : ℝ) + 1) * Real.exp (η * Λ a)
  /-- Every stage call reads a bounded tape prefix (gives measurability of the cost). -/
  finiteRead : ∀ a F h p probes pubs dep,
    (S.rawField a).FiniteRead ∧ (S.acceptField a F).FiniteRead ∧ (S.probeSample a F).FiniteRead ∧
    (S.drawShape a F).FiniteRead ∧ (S.topRequest a F h p).FiniteRead ∧
    (S.assemble a F probes pubs).FiniteRead ∧ (S.liftRoot a F pubs dep).FiniteRead
  /-- Finite exceptional inputs: every stage call is bounded on every tape for each fixed `a`. -/
  finite : ∀ a, ∃ B : ℕ, ∀ F h p (probes : List Probe) (pubs : List PublicRow) (dep : List ℕ) ω i,
    probes.length ≤ S.probeCount a → pubs.length ≤ S.columnBound a + 1 →
    dep.length ≤ S.columnBound a + 1 →
    (S.rawField a ω i).bill.total ≤ B ∧ (S.acceptField a F ω i).bill.total ≤ B ∧
    (S.probeSample a F ω i).bill.total ≤ B ∧ (S.drawShape a F ω i).bill.total ≤ B ∧
    (S.topRequest a F h p ω i).bill.total ≤ B ∧ (S.assemble a F probes pubs ω i).bill.total ≤ B ∧
    (S.liftRoot a F pubs dep ω i).bill.total ≤ B

/-! ## The bundle -/

/-- All hypotheses of the conditional theorem, with the existential paper objects of [K]:
good top primes (G.40–G.55), probe classes and detection (E.2, H.23), valid rows (H.5). -/
structure Bundle (S : Stages) where
  good : FieldData → ℕ → Prop
  classes : ℕ → FieldData → Finset ℕ
  detects : ℕ → FieldData → ℕ → Probe → Prop
  valid : ℕ → FieldData → PublicRow → Prop
  h01 : SmoothOrders (Ledger.scalar : ℝ)
  h02 : CurveMass
  h03 : FieldLaw S
  h04 : GoodSupply S good
  h05 : GoodRequest S good
  h06 : PrivateShapes S
  h07 : StoppedArrivals S
  h08 : ProbeSupply S classes detects
  h09 : Backend S classes detects valid
  h10 : RootFibre S
  h11 : StageContracts S valid

/-! ## D. Multitape cost transfer (leaderboard model) -/

/-- A probabilistic multitape Turing machine over the alphabet `Fin 4`
(0 blank, 1 and 2 binary digits, 3 separator) reading one fresh coin per step.
Tape 0 holds the input, tape 1 the output. -/
structure MultiTM where
  K : ℕ
  two_le : 2 ≤ K
  Q : Type
  fintypeQ : Fintype Q
  start : Q
  halt : Q → Bool
  δ : Q → (Fin K → Fin 4) → Bool → Q × (Fin K → Fin 4 × Fin 3)

/-- A configuration: state, tape contents and head positions. -/
structure MultiTM.Cfg (M : MultiTM) where
  q : M.Q
  tapes : Fin M.K → ℤ → Fin 4
  heads : Fin M.K → ℤ

/-- Head move: 0 left, 1 stay, 2 right. -/
def moveOf : Fin 3 → ℤ := fun d => (d.val : ℤ) - 1

/-- One transition, reading coin `b`; halting configurations are fixed. -/
def MultiTM.step (M : MultiTM) (b : Bool) (c : M.Cfg) : M.Cfg :=
  if M.halt c.q then c
  else
    let r := M.δ c.q (fun k => c.tapes k (c.heads k)) b
    { q := r.1
      tapes := fun k => Function.update (c.tapes k) (c.heads k) (r.2 k).1
      heads := fun k => c.heads k + moveOf (r.2 k).2 }

/-- Binary digits of `n`, most significant first, as symbols 1 (zero) and 2 (one). -/
def binDigits (n : ℕ) : List (Fin 4) :=
  (Nat.digits 2 n).reverse.map fun d => if d = 0 then 1 else 2

/-- A list of numbers, each in binary followed by the separator. -/
def encodeList (fs : List ℕ) : List (Fin 4) := fs.flatMap fun n => binDigits n ++ [3]

/-- Tape holding a word at cells `0, …, |w|-1` followed by a blank. -/
def TapeHolds (tp : ℤ → Fin 4) (w : List (Fin 4)) : Prop :=
  (∀ i : Fin w.length, tp i = w.get i) ∧ tp w.length = 0

/-- Initial configuration on input `N`. -/
def MultiTM.init (M : MultiTM) (N : ℕ) : M.Cfg :=
  { q := M.start
    tapes := fun k i =>
      if k.val = 0 ∧ 0 ≤ i ∧ i < (binDigits N).length then (binDigits N).getD i.toNat 0 else 0
    heads := fun _ => 0 }

/-- Configuration after `T` steps with coins `ω 0, ω 1, …`. -/
def MultiTM.runFor (M : MultiTM) (N : ℕ) (ω : Tape) : ℕ → M.Cfg
  | 0 => M.init N
  | T + 1 => M.step (ω T) (M.runFor N ω T)

/-- Output tape index. -/
def MultiTM.outTape (M : MultiTM) : Fin M.K := ⟨1, M.two_le⟩

open Classical in
/-- Halting time (`⊤` if it never halts). -/
noncomputable def MultiTM.time (M : MultiTM) (N : ℕ) (ω : Tape) : ℕ∞ :=
  if h : ∃ T, M.halt (M.runFor N ω T).q then (Nat.find h : ℕ∞) else ⊤

/-- **MultitapeRefinement** (leaderboard cost model; §5 lines 516–628 and the "by scans"
claims of §§4, 5, 13: lines 449–455, 2031–2036, 2066–2084). One fixed multitape machine `M`, a fair-coin coupling `φ`, and a fixed
polynomial `c (n+1)^k` such that on every tape where the program halts with output `fs`,
`M` on coins `φ ω` halts within `c (n+1)^k (1 + cost)` steps with `fs` on its output tape.
It covers sampling, tape movement, sorting, output and every charge written in the program. -/
structure MultitapeRefinement (E : EpochFamily) where
  M : MultiTM
  φ : Tape → Tape
  coupling : MeasurePreserving φ coinMeasure coinMeasure
  c : ℕ
  k : ℕ
  simulate : ∀ N : ℕ, 2 ≤ N → ∀ ω : Tape, ∀ fs : List ℕ, output E N ω = some fs →
    ∃ T : ℕ, M.halt (M.runFor N (φ ω) T).q ∧
      ((T : ℕ∞) ≤ (c * (bitLen N + 1) ^ k : ℕ) * (1 + totalCost E N ω)) ∧
      TapeHolds ((M.runFor N (φ ω) T).tapes M.outTape) (encodeList fs)

end Step2.Hyp
