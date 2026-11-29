import Step3.Program

/-!
# Step 3 (r44), phase A: the frozen hypothesis interface

One structure per row of HYPOTHESES.md. Line numbers refer to `frozen/supplement-r44.tex`;
`[K, p. N]` to the pinned KeyBreak primary; `r09:` to the r09 rows of `lean-step2`.

Rules (as in lean-step2; checked by `grep`, see PHASE-A.md):
* no hypothesis mentions `fastEpoch`, `factorR44`, `collectRows`, `screenSide`, `ctrlRun`,
  `totalCost`, `expectedCost`, `c44`, `Round44.cap` or `rowVal`;
* stage hypotheses speak about **one call** of one stage, or about one stage law;
* H01 and H02 are closed number-theoretic statements with no program symbols.

Rows kept verbatim from r09 (four): H01, H02, H04, H08 (H04 and H05 over the r44 cells and
bands). Changed (five): H03 → H03′ (guard (29)), H05 (one bank), H09 (proper divisor required
on split), H06 → H06′ (rectangle, square
classes), H07 → H07′ (prefix arrivals of (116)). Removed: r09 H10 (the r44 private draw is
concrete, so the root fibre is a proof obligation, `Main.rootFibre_draw`). New: H12 (H.3
batch), H13 (timed r42 slice), H14 (bank cover).
-/

namespace Step3.Hyp

open Step3 Step3.Program Filter Topology MeasureTheory

open Classical

/-! ## Shared notation -/

/-- `t_X = √(log X · log log X)`. -/
noncomputable def tX (X : ℕ) : ℝ := Real.sqrt (Real.log X * Real.log (Real.log X))

def IsSmooth (y : ℝ) (h : ℕ) : Prop := ∀ q ∈ h.primeFactors, (q : ℝ) ≤ y

noncomputable def badFrac (good : ℕ → Prop) (cell : Finset ℕ) : ENNReal :=
  ((cell.filter fun p => ¬ good p).card : ENNReal) / (cell.card : ENNReal)

def indicator (h : ℕ) (dep : List ℕ) : Fin h → ZMod 2 := fun i => if i.val ∈ dep then 1 else 0

def IsDependence (M : SparseF2) (dep : List ℕ) : Prop :=
  dep ≠ [] ∧ M.mat.mulVec (indicator M.h dep) = 0

/-- `F` is a possible original field draw at input `a`. -/
def IsDraw (S : Stages) (a : ℕ) (F : FieldData) : Prop := ∃ ω i, (S.rawField a ω i).val = F

/-- **The counted pattern of one coordinate** (§§47–48): squarefree, every prime factor in an
occupied band of side `j` and in `G`, exactly `k_{ji}` primes in band `i`, and terminal
product at most `2^{L_{jm}}` (so the size gate passes on a correct harvest). -/
def Pattern (a : ℕ) (j : Side) (G : Set ℕ) (c : ℕ) : Prop :=
  0 < c ∧ Squarefree c ∧
    (∀ p ∈ c.primeFactors, p ∈ G ∧ ∃ i ∈ occupied j, InBand a i p) ∧
    (∀ i ∈ occupied j, (c.primeFactors.filter fun p => InBand a i p).card = groupSlots a j i) ∧
    ((c.primeFactors.filter fun p => InBand a mIdx p).prod id) ≤ 2 ^ gateExp a j

/-- The coordinate has the `k_{jl}` band primes of every lower group `l < i` of side `j`. -/
def LowerThrough (a : ℕ) (j : Side) (i : ℕ) (c : ℕ) : Prop :=
  ∀ l ∈ lowerIdx j, l < i → groupSlots a j l ≤ (c.primeFactors.filter fun p => InBand a l p).card

/-- What a draw has certified when it reaches test `t` (the prefix of (116)): earlier lower
groups of the current side, and the whole first coordinate once side 2 has started. -/
def Reach (a : ℕ) : TestId → ℕ × ℕ → Prop
  | .harvest .one i, uv => LowerThrough a .one i uv.1
  | .timer .one, uv => LowerThrough a .one (mIdx) uv.1
  | .harvest .two i, uv => Pattern a .one Set.univ uv.1 ∧ LowerThrough a .two i uv.2
  | .timer .two, uv => Pattern a .one Set.univ uv.1 ∧ LowerThrough a .two (mIdx) uv.2
  | .admission, uv => Pattern a .one Set.univ uv.1 ∧ Pattern a .two Set.univ uv.2

/-- Valid tests: harvests only at lower indices of their side. -/
def ValidTest : TestId → Prop
  | .harvest j i => i ∈ lowerIdx j
  | _ => True

/-- Per-tag bill bound for one stage call. -/
def BillBound (coef : ChargeTag → Option ℝ) (η : ℝ) (a : ℕ) (b : Bill) : Prop :=
  ∀ t : ChargeTag, ((b.part (· = t) : ℕ) : ℝ) ≤
    match coef t with
    | some c => Real.exp ((c + η) * Λ a)
    | none => 0

def subOnly (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row _ => none

/-- Ledger value of a row index, as a stage coefficient (the imported r44 list). -/
noncomputable def coefOf (i : Fin Round44.charges.length) : ℝ := ((Round44.charges.get i : ℚ) : ℝ)

/-- Admission count coefficient `b + ξ` (`Round44.offset`). -/
noncomputable def admissionCoef : ℝ := ((Round44.offset : ℚ) : ℝ)

/-- Field setup and trial division to `B` (row 4, `b`). -/
noncomputable def fieldCoef (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row i => if i.val = 4 then some (coefOf i) else none

/-- The H.3 batch (row 12, `2.01 T`). -/
noncomputable def batchCoef (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row i => if i.val = 12 then some (coefOf i) else none

/-- The bank (row 4 and the auxiliary rows 20–97: 39 boxes (38 ideal + entry), one raw and one
recognition row each, each at most its full row value). -/
noncomputable def bankCoef (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row i => if i.val = 4 ∨ 20 ≤ i.val then some (coefOf i) else none

/-- One top request: old near/far/top raw and test rows (0–3, 13, 14) and the 39 auxiliary
raw and recognition rows (20–97), each per request (row − admission count, r09 trap T14). -/
noncomputable def requestCoef (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row i => if i.val ≤ 3 ∨ i.val = 13 ∨ i.val = 14 ∨ 20 ≤ i.val then
      some (coefOf i - admissionCoef) else none

/-- Assembly: rows 5 (assembly), 9 (directory, retained signs), 10 (expanded signs). -/
noncomputable def assembleCoef (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row i => if i.val = 5 ∨ i.val = 9 ∨ i.val = 10 then some (coefOf i) else none

/-- The integral lift: row 7 (`35b/17`). -/
noncomputable def liftCoef (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row i => if i.val = 7 then some (coefOf i) else none

/-- One probe proposal: row 8 (short probes, `0`). -/
noncomputable def probeCoef (t : ChargeTag) : Option ℝ :=
  match t with
  | .sub _ => some 0
  | .row i => if i.val = 8 then some (coefOf i) else none

/-! ## A. Closed number theory (verbatim from r09) -/

/-- **H01 SmoothOrders** (estimate (6); r09 verbatim). Used at `l = Round44.scalar = .707107`. -/
structure SmoothOrders (l : ℝ) : Prop where
  holds : ∃ S : Set ℕ,
    (∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      (((Finset.Ioc X (2 * X)).filter fun p => p ∈ S).card : ℝ) ≤ C * (X : ℝ) ^ (5 / 6 : ℝ)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, ∀ p ∈ Finset.Ioc X (2 * X), p.Prime → p ∉ S →
      Real.sqrt p * Real.exp (-(1 / (2 * l) + η) * tX X) ≤
        (((Finset.Ioo (p + 2) (p + p)).filter fun (h : ℕ) =>
            ((h : ℝ) < p + Real.sqrt p / 2) ∧ h % 4 = 2 ∧
              IsSmooth (Real.exp (l * tX X)) h).card : ℝ)

def curvePoints (p A B : ℕ) : ℕ :=
  1 + ((Finset.range p ×ˢ Finset.range p).filter fun xy =>
    (xy.2 ^ 2) % p = (xy.1 ^ 3 + A * xy.1 + B) % p).card

/-- **H02 CurveMass** (Deuring + class number + `L(1,χ) ≫ 1/log log p` under GRH; r09 verbatim). -/
structure CurveMass : Prop where
  holds : ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → 3 < p → ∀ t : ℤ, 0 < |t| →
    (|t| : ℝ) < Real.sqrt p / 2 →
      c * (p : ℝ) ^ (3 / 2 : ℝ) / Real.log p ^ 2 ≤
        (((Finset.range p ×ˢ Finset.range p).filter fun AB =>
            (4 * AB.1 ^ 3 + 27 * AB.2 ^ 2) % p ≠ 0 ∧
              (curvePoints p AB.1 AB.2 : ℤ) = p + 1 - t).card : ℝ)

/-! ## B. Stage laws -/

/-- Outcome of acceptance followed by guard (29): a split exit, or an accepted field that
passes (29). -/
def AcceptedWith29 (S : Stages) (a : ℕ) : Res FieldData → Prop
  | .ok F => guard29 S a F
  | .split u => 1 < u ∧ u < a ∧ u ∣ a
  | .fail => False

/-- **H03′ FieldLaw29** (H.1 with guard (29) in place of KeyBreak's `Y₁³`; lines 4991–5045;
[K, pp. 104–110, 123, 126–127]; audits rb-guard29, rb-guard29-recheck).
(i) The original draw passes acceptance and (29), or exits with a factor, with probability
`≥ p₀`. (ii) One **single query** of the old field: at most three distinct primes
`B < q ≤ Y₁` with product `≤ Y₁² Y₂`, each at its own unit point. Given the rational
environment and guard (29), all divisibilities hold with probability at most `C^k/∏q` times
the environment's mass, up to the conditional TV cost `C Y₁² Y₂ e^{−n^{10}}`. -/
structure FieldLaw29 (S : Stages) : Prop where
  accept : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ᶠ a in atTop,
    ENNReal.ofReal p₀ ≤ Prog.prob (S.rawField a >>= S.acceptField a) (AcceptedWith29 S a)
  query : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in atTop, ∀ (e : ℤ × ℤ) (pts : List (ℕ × ℤ × ℤ)),
    pts.length ≤ 3 → (pts.map Prod.fst).Nodup →
    (∀ x ∈ pts, x.1.Prime ∧ 2 ^ (schedule a).eB < x.1 ∧ x.1 ≤ S.rootY1 a ∧ ¬ x.1 ∣ a ∧
      ¬ (x.1 : ℤ) ∣ x.2.2 ∧ ¬ (x.1 : ℤ) ∣ (e.1 * x.2.1 - e.2 * x.2.2)) →
    (pts.map Prod.fst).prod ≤ S.rootY1 a ^ 2 * S.rootY2 a →
      Prog.prob (S.rawField a) (fun F => F.env = e ∧ guard29 S a F ∧
          ∀ x ∈ pts, (x.1 : ℤ) ∣ F.evalF x.2.1 x.2.2) ≤
        ENNReal.ofReal (C ^ pts.length / (pts.map Prod.fst).prod) *
            Prog.prob (S.rawField a) (fun F => F.env = e) +
          ENNReal.ofReal (C * ((S.rootY1 a : ℝ) ^ 2 * S.rootY2 a) *
            Real.exp (-((bitLen a : ℝ) ^ 10)))

/-- **H04 GoodSupply** (r09 verbatim, over the r44 cells; G.40–G.55, [K, pp. 105–125];
"at least three quarters of the unit primes are good old parents", lines 11694–11697). -/
structure GoodSupply (S : Stages) (good : FieldData → ℕ → Prop) : Prop where
  bad : ∃ ε : ℕ → ℝ, Tendsto (fun a => ((cells a).length : ℝ) * ε a) atTop (𝓝 0) ∧
    ∀ᶠ a in atTop, ∀ cell ∈ cells a,
      Prog.expect (S.rawField a) (fun o => badFrac (good o.val) cell) ≤ ENNReal.ofReal (ε a)

/-- **H05 GoodRequest** (r09 form, with the bank: H.2–H.4, H.15–H.17, auxiliary boxes;
lines 11853–11860, 12215–12218; [K, pp. 128–136, 140–144]). Given a covering bank, one top
request at a good prime of its band fails with probability at most `1/(4K)`. A split exit with a
divisor that is not proper counts as a failure (release 2.1.0). -/
structure GoodRequest (S : Stages) (good : FieldData → ℕ → Prop)
    (covers : ℕ → FieldData → Bank → Prop) : Prop where
  success : ∀ᶠ a in atTop, ∀ (F : FieldData) (bk : Bank) (i p : ℕ), IsDraw S a F →
    covers a F bk → (i ∈ occupied .one ∨ i ∈ occupied .two) → InBand a i p → good F p →
    Prog.prob (S.topRequest a F bk i p)
        (fun r => r = .fail ∨ ∃ u, r = .split u ∧ ¬ (1 < u ∧ u < a ∧ u ∣ a)) ≤
      ENNReal.ofReal (1 / (4 * Kreq a))

/-- **H06′ RectShapes** (fresh-block probability `≥ 1/P′`; §47 lines 11694–11742, §48 lines
11964–11988; [K, H.18–H.20, pp. 134–136]; [R] Sect. 5 prime-sum estimate under Dirichlet
GRH; the unique rectangle recovery (117)). On a hard odd composite non-prime-power, for every
prime set `G` holding at least `43/64 < 11/16` of every complete cell, one private draw
recovers a pair whose two coordinates have the counted patterns from `G`, with probability at
least `1/P′`. (The draw is concrete; this is a law of that stage.) -/
structure RectShapes : Prop where
  lower : ∀ᶠ a in atTop, Hard a → ¬ a.Prime → Odd a → perfectRoot a = none →
    ∀ G : Set ℕ, (∀ cell ∈ cells a, 43 * (cell.card : ℝ) ≤ 64 * ((cell.filter fun p => p ∈ G).card : ℝ)) →
      (invShapeProb a : ENNReal)⁻¹ ≤
        Prog.prob (drawShape a) (fun r => ∃ sh : Shape, r = .ok sh ∧
          Pattern a .one G sh.pub.coords.1 ∧ Pattern a .two G sh.pub.coords.2)

/-- Arrival-count coefficient of a test, `b + pending_t` without `ξ` ((116): "the prefix bound
times `R_s` gives the claimed mean count without `ξ`", line 11789). -/
noncomputable def arrivalCoef (t : TestId) : ℝ := ((Round44.b + pendingCoef t : ℚ) : ℝ)

/-- **H07′ PrefixArrivals** (the prefix bound of §47 lines 11768–11782 and §48 lines
12008–12016: rectangle count `⌊X₁/D₁⌋⌊X₂/D₂⌋`, full-band reciprocal sums `(Σ1/p)^k/k!`,
[R] Sects. 4–6). On hard inputs, `R_s` times the probability that one draw has certified the
prefix of test `t` is at most `exp((b + pending_t + η) Λ)`. With the cap
`2^{⌈(b+ξ+pending)…⌉}` this gives overflow probability `o(1)` (Markov; proved, phase B). -/
structure PrefixArrivals (S : Stages) : Prop where
  arrivals : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, Hard a → ∀ t : TestId, ValidTest t →
    (shapeCap S a : ENNReal) *
        Prog.prob (drawShape a) (fun r => ∃ sh : Shape, r = .ok sh ∧ Reach a t sh.pub.coords) ≤
      ENNReal.ofReal (Real.exp ((arrivalCoef t + η) * Λ a))

/-- **H08 ProbeSupply** (r09 verbatim; Cureton–Thorner, Lagarias–Odlyzko, H.22–H.26). -/
structure ProbeSupply (S : Stages) (classes : ℕ → FieldData → Finset ℕ)
    (detects : ℕ → FieldData → ℕ → Probe → Prop) : Prop where
  classes_poly : ∃ k₁ : ℕ, ∀ᶠ a in atTop, ∀ F : FieldData, IsDraw S a F →
    ((classes a F).card : ℝ) ≤ 2 ^ (((bitLen a : ℝ) + 1) ^ k₁) ∧
    40 * ((schedule a).d : ℝ) * ((bitLen a : ℝ) + 1) ^ (k₁ + 1) ≤ S.probeCount a
  accept_poly : ∃ k₂ : ℕ, ∀ᶠ a in atTop, ∀ F : FieldData, IsDraw S a F →
    ENNReal.ofReal (1 / ((bitLen a : ℝ) + 1) ^ k₂) ≤
      Prog.prob (S.probeSample a F) (fun r => ∃ p, r = .ok (some p)) ∧
    8 * ((bitLen a : ℝ) + 1) ^ k₂ * S.probeCount a ≤ S.probeCap a
  detect : ∀ᶠ a in atTop, ∀ (F : FieldData), IsDraw S a F → ∀ γ ∈ classes a F,
    Prog.prob (S.probeSample a F) (fun r => ∃ p, r = .ok (some p)) / (20 * (schedule a).d) ≤
      Prog.prob (S.probeSample a F) (fun r => ∃ p, r = .ok (some p) ∧ detects a F γ p)

def Separates (classes : ℕ → FieldData → Finset ℕ) (detects : ℕ → FieldData → ℕ → Probe → Prop)
    (a : ℕ) (F : FieldData) (probes : List Probe) : Prop :=
  ∀ γ ∈ classes a F, ∃ p ∈ probes, detects a F γ p

/-- **H09 Backend** (r09, changed: proper divisor required on split; H.21, E.17, E.27, H.28–H.30,
[R] §9). -/
structure Backend (S : Stages) (classes : ℕ → FieldData → Finset ℕ)
    (detects : ℕ → FieldData → ℕ → Probe → Prop)
    (valid : ℕ → FieldData → PublicRow → Prop) : Prop where
  square : ∀ᶠ a in atTop, ∀ (F : FieldData) (probes : List Probe) (pubs : List PublicRow)
    (dep : List ℕ) (ω : Tape) (i : ℕ) (ω' : Tape) (j : ℕ), IsDraw S a F →
    (∀ r ∈ pubs, valid a F r) → Separates classes detects a F probes →
    IsDependence (S.assemble a F probes pubs ω i).val dep →
      match (S.liftRoot a F pubs dep ω' j).val with
      | .ok X => X ^ 2 % a = (dep.map fun k => (pubs.getD k ⟨[], 1⟩).sq).prod % a
      | .split u => 1 < u ∧ u < a ∧ u ∣ a
      | .fail => False

/-- **H12 SmallBatch** (H.3 individual-prime batch; (115) lines 11665–11676, §32;
[K, H.3, pp. 129–132]). On a composite non-prime-power with a prime divisor at most the
cutoff, one batch returns a proper divisor with probability `≥ p₀`. -/
structure SmallBatch (S : Stages) : Prop where
  split : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ᶠ a in atTop, ¬ a.Prime → perfectRoot a = none →
    (∃ p, p.Prime ∧ p ∣ a ∧ p ≤ batchCut a) →
      ENNReal.ofReal p₀ ≤ Prog.prob (S.smallBatch a) (fun o => ∃ u, o = some u ∧ 1 < u ∧ u < a ∧ u ∣ a)

/-- **H13 TimedCall** (two residual timers; (119) lines 12018–12034, (36) lines 5598–5614;
the r42 theorem §47 at `7773/4000 < 1.94326` and Markov). Eventually, for each side and every
admitted residual `2 ≤ x ≤ 2^{L_{jm}}`, one slice of `sliceLen a j` steps of the frozen r42
program returns the complete factorization of `x` with probability at least `1/2`. -/
structure TimedCall (S : Stages) : Prop where
  half : ∀ᶠ a in atTop, ∀ (j : Side) (x : ℕ), 2 ≤ x → x ≤ 2 ^ gateExp a j →
    (1 / 2 : ENNReal) ≤ Prog.prob (S.slice42 x (sliceLen a j))
      (fun o => ∃ fs, o = some fs ∧ fs.prod = x ∧ ∀ p ∈ fs, p.Prime)

/-- **H14 BankCover** (shared base, one-bank geometry (28): "the independent proposals in the
auxiliary bank cover the fixed numerical demands before any old draws, with failure at most
`B(v) 2^{−n} = o(1)`", lines 11848–11851, 12213). -/
structure BankCover (S : Stages) (covers : ℕ → FieldData → Bank → Prop) : Prop where
  cover : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ a in atTop, ∀ F : FieldData, IsDraw S a F →
    ENNReal.ofReal (1 - ε a) ≤
      Prog.prob (S.bankSetup a F)
        (fun r => (∃ bk, r = .ok bk ∧ covers a F bk) ∨ ∃ u, r = .split u ∧ 1 < u ∧ u < a ∧ u ∣ a)

/-! ## C. Stage contracts (deterministic; discharged by transcription in phase B) -/

/-- **H11 StageContracts** (r09 H11 adapted to the r44 stages). -/
structure StageContracts (S : Stages) (valid : ℕ → FieldData → PublicRow → Prop) : Prop where
  acceptSame : ∀ a F ω i F', (S.acceptField a F ω i).val = .ok F' → F' = F
  rowSound : ∀ a F pub ts r, S.assembleRow a F pub ts = some r → valid a F r ∧ r.sq = pub.sq
  assembleShape : ∀ a F probes pubs ω i, pubs.length = S.columnBound a + 1 →
    (S.assemble a F probes pubs ω i).val.h = S.columnBound a + 1 ∧
    ∀ e ∈ (S.assemble a F probes pubs ω i).val.entries, e.1 < pubs.length ∧ e.2 < S.columnBound a
  /-- H.21: `C_col` has coefficient `b`. -/
  columnCoef : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop,
    ((S.columnBound a : ℝ) + 1) ≤ Real.exp ((((Round44.b : ℚ) : ℝ) + η) * Λ a)
  /-- H.30–H.32 confidence, enlarged by `K R_s` (line 11843): polynomial, pays the misses. -/
  confidence : (∃ k : ℕ, ∀ᶠ a in atTop, (S.confidence a : ℝ) ≤ ((bitLen a : ℝ) + 1) ^ k) ∧
    Tendsto (fun a => (bitLen a : ℝ) * Real.exp (-64 * (S.confidence a : ℝ))) atTop (𝓝 0)
  /-- H.22/H.24: the proposal cap `Q_pr` is polynomial in `n` (the probe loop's length). -/
  probePoly : ∃ k : ℕ, ∀ᶠ a in atTop, (S.probeCap a : ℝ) ≤ ((bitLen a : ℝ) + 1) ^ k
  /-- H.21: the retained matrix is sparse, with polynomially many entries per row (this bounds
  the Wiedemann charge `k h (s_A + h)(n+1)^4`, lines 2081–2084 of the r09 supplement). -/
  assembleSparse : ∃ k : ℕ, ∀ᶠ a in atTop, ∀ F probes pubs ω i, pubs.length ≤ S.columnBound a + 1 →
    ((S.assemble a F probes pubs ω i).val.entries.length : ℝ) ≤
      ((S.columnBound a : ℝ) + 1) * ((bitLen a : ℝ) + 1) ^ k
  /-- (29): the ceilings satisfy `Y₂ ≤ Y₁ ≤ a`, and `log(Y₁²Y₂) ≤ ((2+r)x + η) log M` with
  `x = q₀H`, `r = .32` (line 5049; ledger `fieldGuards`: `2H − (2+r)x > 13/100`). -/
  rootModuli : (∀ a, S.rootY2 a ≤ S.rootY1 a ∧ S.rootY1 a ≤ a) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop,
      Real.log ((S.rootY1 a : ℝ) ^ 2 * S.rootY2 a) ≤
        ((((2 + Round44.shrink) * Round44.x : ℚ) : ℝ) + η) * Real.log (schedule a).M
  costBatch : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ ω i, BillBound batchCoef η a (S.smallBatch a ω i).bill
  costField : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F ω i, IsDraw S a F →
    BillBound fieldCoef η a (S.rawField a ω i).bill ∧ BillBound fieldCoef η a (S.acceptField a F ω i).bill
  costBank : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F ω i, IsDraw S a F →
    BillBound bankCoef η a (S.bankSetup a F ω i).bill
  costProbe : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F ω i, IsDraw S a F →
    BillBound probeCoef η a (S.probeSample a F ω i).bill
  costRequest : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F bk i p ω k, IsDraw S a F →
    BillBound requestCoef η a (S.topRequest a F bk i p ω k).bill
  costAssemble : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F probes pubs ω i, IsDraw S a F →
    probes.length ≤ S.probeCount a → pubs.length ≤ S.columnBound a + 1 →
    BillBound assembleCoef η a (S.assemble a F probes pubs ω i).bill
  costLift : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ F pubs dep ω i, IsDraw S a F →
    pubs.length ≤ S.columnBound a + 1 → dep.length ≤ S.columnBound a + 1 →
    BillBound liftCoef η a (S.liftRoot a F pubs dep ω i).bill
  /-- A slice of `T` steps charges at most `T` (it is a timer). -/
  costSlice : ∀ x T ω i, (S.slice42 x T ω i).bill.total ≤ T
  finiteRead : ∀ a F bk i p probes pubs dep x T,
    (S.smallBatch a).FiniteRead ∧ (S.rawField a).FiniteRead ∧ (S.acceptField a F).FiniteRead ∧
    (S.bankSetup a F).FiniteRead ∧ (S.probeSample a F).FiniteRead ∧
    (S.topRequest a F bk i p).FiniteRead ∧ (S.assemble a F probes pubs).FiniteRead ∧
    (S.liftRoot a F pubs dep).FiniteRead ∧ (S.slice42 x T).FiniteRead
  finite : ∀ a, ∃ B : ℕ, ∀ F bk i p (probes : List Probe) (pubs : List PublicRow) (dep : List ℕ) ω k,
    probes.length ≤ S.probeCount a → pubs.length ≤ S.columnBound a + 1 →
    dep.length ≤ S.columnBound a + 1 →
    (S.smallBatch a ω k).bill.total ≤ B ∧ (S.rawField a ω k).bill.total ≤ B ∧
    (S.acceptField a F ω k).bill.total ≤ B ∧ (S.bankSetup a F ω k).bill.total ≤ B ∧
    (S.probeSample a F ω k).bill.total ≤ B ∧ (S.topRequest a F bk i p ω k).bill.total ≤ B ∧
    (S.assemble a F probes pubs ω k).bill.total ≤ B ∧ (S.liftRoot a F pubs dep ω k).bill.total ≤ B

/-! ## The bundle -/

structure Bundle (S : Stages) where
  good : FieldData → ℕ → Prop
  classes : ℕ → FieldData → Finset ℕ
  detects : ℕ → FieldData → ℕ → Probe → Prop
  valid : ℕ → FieldData → PublicRow → Prop
  covers : ℕ → FieldData → Bank → Prop
  h01 : SmoothOrders ((Round44.scalar : ℚ) : ℝ)
  h02 : CurveMass
  h03 : FieldLaw29 S
  h04 : GoodSupply S good
  h05 : GoodRequest S good covers
  h06 : RectShapes
  h07 : PrefixArrivals S
  h08 : ProbeSupply S classes detects
  h09 : Backend S classes detects valid
  h11 : StageContracts S valid
  h12 : SmallBatch S
  h13 : TimedCall S
  h14 : BankCover S covers

/-! ## D. Multitape cost transfer (r09 verbatim) -/

structure MultiTM where
  K : ℕ
  two_le : 2 ≤ K
  Q : Type
  fintypeQ : Fintype Q
  start : Q
  halt : Q → Bool
  δ : Q → (Fin K → Fin 4) → Bool → Q × (Fin K → Fin 4 × Fin 3)

structure MultiTM.Cfg (M : MultiTM) where
  q : M.Q
  tapes : Fin M.K → ℤ → Fin 4
  heads : Fin M.K → ℤ

def moveOf : Fin 3 → ℤ := fun d => (d.val : ℤ) - 1

def MultiTM.step (M : MultiTM) (b : Bool) (c : M.Cfg) : M.Cfg :=
  if M.halt c.q then c
  else
    let r := M.δ c.q (fun k => c.tapes k (c.heads k)) b
    { q := r.1
      tapes := fun k => Function.update (c.tapes k) (c.heads k) (r.2 k).1
      heads := fun k => c.heads k + moveOf (r.2 k).2 }

def binDigits (n : ℕ) : List (Fin 4) :=
  (Nat.digits 2 n).reverse.map fun d => if d = 0 then 1 else 2

def encodeList (fs : List ℕ) : List (Fin 4) := fs.flatMap fun n => binDigits n ++ [3]

def TapeHolds (tp : ℤ → Fin 4) (w : List (Fin 4)) : Prop :=
  (∀ i : Fin w.length, tp i = w.get i) ∧ tp w.length = 0

def MultiTM.init (M : MultiTM) (N : ℕ) : M.Cfg :=
  { q := M.start
    tapes := fun k i =>
      if k.val = 0 ∧ 0 ≤ i ∧ i < (binDigits N).length then (binDigits N).getD i.toNat 0 else 0
    heads := fun _ => 0 }

def MultiTM.runFor (M : MultiTM) (N : ℕ) (ω : Tape) : ℕ → M.Cfg
  | 0 => M.init N
  | T + 1 => M.step (ω T) (M.runFor N ω T)

def MultiTM.outTape (M : MultiTM) : Fin M.K := ⟨1, M.two_le⟩

noncomputable def MultiTM.time (M : MultiTM) (N : ℕ) (ω : Tape) : ℕ∞ :=
  if h : ∃ T, M.halt (M.runFor N ω T).q then (Nat.find h : ℕ∞) else ⊤

/-- **MultitapeRefinement** (r09 verbatim; paper §2 "Machine", risk 2). -/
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

end Step3.Hyp
