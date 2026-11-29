import Step3.CostModel
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Step 3 (r44), phase A: the fixed r44 program

Sources: the frozen cumulative supplement `frozen/supplement-r44.tex` (SHA-256 in
`frozen/SHA256SUMS`), §46 (lines 11450–11621), §47 (11623–11877), §48 (11879–12078),
§49 (12080–12253), with the one-bank geometry (28), guard (29) (lines 4982–5060) and the size
gate (35)–(36) (lines 5527–5650). Equation numbers are the supplement's.

The r44 program (§49, "A finite upper witness") is the r43 program (§48) with a new auxiliary
budget: the rectangle (117), the allocations (118), the gates, the old field and two timed
calls of the frozen r42 program (119). Its epoch, in order:

1. the H.3 individual-prime small-divisor batch at `y = min(N−1, 2^{E_m})` (cited stage);
2. the old field draw (H.1) with the local root-modulus guard (29) (cited sampler, concrete
   guard test) and one auxiliary bank (one-bank geometry (28), cited stage);
3. short probes (as r09);
4. up to `R_s` private draws: a uniform unit root, its public square `R`, the rectangle
   recovery (117) by planar Gauss reduction (concrete); side 1 lower stages on `S₁ = [1, A]`
   in increasing order, exact division, size gate, timed r42 call, complete verification;
   then side 2 on `S₂ = (B₀, D₀]` with its own gate, timer and verification; admission and
   `K` top requests; every test is counted against its integer invocation cap (116);
5. assembly, Wiedemann, lift and the E.5 gcd (as r09).

Concrete here: schedules, grid, groups (118), invocation caps (116), slice lengths (119),
P′, `R_s`, the private draw and rectangle recovery, the elliptic split tree (r09 verbatim),
the stage order, gates and verifications, Wiedemann (r09 verbatim), the epoch glue, guard (29)
as a test. Stage signatures (`Stages`): the H.3 batch, the H.1 sampler and acceptance,
the auxiliary bank, probe proposals, top requests (old descent and the 38+1 auxiliary
boxes), row formation, assembly, the integral lift, and **one timed slice of the frozen r42
program**. DESIGN.md §3 gives each source.
-/

namespace Step3.Program

open Step3 Prog

/-! ## Fixed integers of the r44 schedule, tied to the imported ledger -/

/-- `m = 2^18` grid indices. -/
def mIdx : ℕ := 262144
/-- `A = 198236`: side 1 lower support `S₁ = [1, A]`. -/
def sA : ℕ := 198236
/-- `B₀ = 205102`. -/
def sB0 : ℕ := 205102
/-- `D₀ = 259158`: side 2 lower support `S₂ = (B₀, D₀]`. -/
def sD0 : ℕ := 259158

theorem grid_matches_ledger :
    (mIdx : ℚ) = Round44.m ∧ (sA : ℚ) = Round44.s ∧ (sB0 : ℚ) = Round44.skipTo ∧
      (sD0 : ℚ) = Round44.last := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [mIdx, sA, sB0, sD0, Round44.m, Round44.s,
    Round44.skipTo, Round44.last]

/-! ## Schedule (degree, base, Λ-unit in bits) -/

/-- Least odd `d ≥ 3` with `κ³ n ≤ d³ bit(n)` (`d ∼ κ D^{1/3}`, §2 notation). -/
def degreeOK (n d : ℕ) : Prop := 3 ≤ d ∧ Odd d ∧ Round44.k ^ 3 * n ≤ (d : ℚ) ^ 3 * bitLen n

open Classical in
noncomputable def degree (n : ℕ) : ℕ := if h : ∃ d, degreeOK n d then Nat.find h else 3

/-- `⌊a^{1/d}⌋`. -/
def rootFloor (a d : ℕ) : ℕ := Nat.findGreatest (fun M => M ^ d ≤ a) a

structure Schedule where
  n : ℕ
  d : ℕ
  /-- `e_B = ⌈b d bit(n) / κ⌉`, `B = 2^{e_B}` -/
  eB : ℕ
  M : ℕ

noncomputable def schedule (a : ℕ) : Schedule :=
  let n := bitLen a
  let d := degree n
  { n := n, d := d, eB := ⌈Round44.b * (d * bitLen n : ℕ) / Round44.k⌉₊, M := rootFloor a d }

/-- One `Λ`-unit in bits: `d bit(n) / κ` (so `log B ∼ b Λ` means `e_B ∼ b · lamBits`). -/
noncomputable def lamBits (a : ℕ) : ℚ := ((schedule a).d * bitLen (schedule a).n : ℕ) / Round44.k

/-- Integer exponent of a price `L[c]`: `⌈c d bit(n)/κ⌉` (the rule of (36), (116), (119)). -/
noncomputable def expBits (c : ℚ) (a : ℕ) : ℕ := ⌈c * lamBits a⌉₊

/-! ## Grid, bands and groups ((113), (117), (118); lines 11924–11962) -/

/-- `z_i = 3κ w_i²/2` with `w_i = iΔ`, `Δ = T/m`; `Round44.z = z_m`. -/
noncomputable def zIdx (i : ℕ) : ℚ := Round44.z * ((i : ℚ) / Round44.m) ^ 2

/-- H.18 band endpoint `E_i = ⌊z_i n / d⌋` (line 11990). -/
noncomputable def bandUpper (a i : ℕ) : ℕ := ⌊zIdx i * (schedule a).n / (schedule a).d⌋₊
/-- Lower endpoint: the band has the rounded width `⌊E_i/(2m)⌋` (lines 11996–11998). -/
noncomputable def bandLower (a i : ℕ) : ℕ := bandUpper a i - bandUpper a i / (2 * mIdx)

/-- A prime of band `i`. -/
def InBand (a i p : ℕ) : Prop := p.Prime ∧ 2 ^ bandLower a i < p ∧ p ≤ 2 ^ bandUpper a i

/-- The two private coordinates: side one (numerator `u`) and side two (denominator `v`). -/
inductive Side
  | one
  | two
  deriving DecidableEq, Repr

/-- Lower supports `S₁ = [1, A]`, `S₂ = (B₀, D₀]`. -/
def lowerIdx : Side → List ℕ
  | .one => List.range' 1 sA
  | .two => List.range' (sB0 + 1) (sD0 - sB0)

/-- Occupied indices of a side: its lower support and the terminal index `m`. -/
def occupied (j : Side) : List ℕ := lowerIdx j ++ [mIdx]

/-- Bit shares `s₁ = .435337`, `s₂ = 1 − s₁` (§48). -/
def share : Side → ℚ
  | .one => Round44.shareOne
  | .two => Round44.shareTwo

/-- Terminal rebate `r_j = 2μ_j/(9T²)` ((118)). -/
def tail : Side → ℚ
  | .one => Round44.tailOne
  | .two => Round44.tailTwo

/-- Strict dyadic cube-root ceilings `u_j` of (119). -/
def hiRoot : Side → ℚ
  | .one => Round44.hiOne
  | .two => Round44.hiTwo

/-- Rebate `p_{ji}`: `e = (l+t')Δ` on the lower support, `r_j` at `m` ((118)). -/
noncomputable def groupRebate (j : Side) (i : ℕ) : ℚ := if i = mIdx then tail j else Round44.unit

/-- Share of the input logarithm `a_{ji} = (9/2) p_{ji} w_i²` ((118)). -/
noncomputable def groupShare (j : Side) (i : ℕ) : ℚ :=
  9 / 2 * groupRebate j i * ((i : ℚ) * Round44.delta) ^ 2

/-- `L_j = ⌊s_j (n − 1)⌋ − 2` ((117)). -/
noncomputable def sideBits (a : ℕ) (j : Side) : ℕ := ⌊share j * ((schedule a).n - 1 : ℕ)⌋₊ - 2

/-- `L_{ji} = ⌊(a_{ji}/s_j) L_j⌋` ((118)). -/
noncomputable def groupBits (a : ℕ) (j : Side) (i : ℕ) : ℕ :=
  ⌊groupShare j i / share j * sideBits a j⌋₊

/-- `t_{ji} = ⌈L_{ji}/E_i⌉` (line 11961). -/
noncomputable def groupT (a : ℕ) (j : Side) (i : ℕ) : ℕ :=
  ⌈(groupBits a j i : ℚ) / bandUpper a i⌉₊

/-- `k_{ji} = t + ⌈t/bit(t)⌉`, the number of positions of the group (line 11962). -/
noncomputable def groupSlots (a : ℕ) (j : Side) (i : ℕ) : ℕ :=
  groupT a j i + (groupT a j i + bitLen (groupT a j i) - 1) / bitLen (groupT a j i)

/-- `ℓ_{ji} = bit(t_{ji})`. -/
noncomputable def groupSlotBits (a : ℕ) (j : Side) (i : ℕ) : ℕ := bitLen (groupT a j i)

/-- Size gate exponent: the residual must lie in `[1, 2^{L_{jm}}]` (line 12022). -/
noncomputable def gateExp (a : ℕ) (j : Side) : ℕ := groupBits a j mIdx

/-- `K = Σ k_{ji}`: top requests per admitted shape. -/
noncomputable def Kreq (a : ℕ) : ℕ :=
  ((occupied .one).map (groupSlots a .one)).sum + ((occupied .two).map (groupSlots a .two)).sum

/-- Dyadic prime cells `(2^j, 2^{j+1}]`. -/
def dyadicPrimes (j : ℕ) : Finset ℕ := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime

/-- The complete private cells of every occupied band of either side. -/
noncomputable def cells (a : ℕ) : List (Finset ℕ) :=
  (occupied .one ++ occupied .two).flatMap fun i =>
    (List.range' (bandLower a i) (bandUpper a i - bandLower a i)).map dyadicPrimes

/-- Inverse fresh-block budget `P′` (display after (115), "evaluated with the new counts"). -/
noncomputable def invShapeProb (a : ℕ) : ℕ :=
  2 ^ (20 * (2 * mIdx + 1)) * ((schedule a).n + 2) ^ (4 * mIdx + 4) *
    ((occupied .one).map fun i =>
        (1024 * groupSlots a .one i * groupSlotBits a .one i) ^ groupSlots a .one i).prod *
    ((occupied .two).map fun i =>
        (1024 * groupSlots a .two i * groupSlotBits a .two i) ^ groupSlots a .two i).prod

/-- H.3 batch cutoff `y = min(N − 1, 2^{E_m})` ((115); "for large `N` the maximum equals
`2^{E_m}`", line 11669). -/
noncomputable def batchCut (a : ℕ) : ℕ := min (a - 1) (2 ^ bandUpper a mIdx)

/-- A hard input: every prime divisor exceeds the batch cutoff (line 11676). -/
def Hard (a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ a → batchCut a < p

/-! ## Invocation caps (116) and slice lengths (119) -/

/-- Tests with an integer invocation cap. -/
inductive TestId
  | harvest (j : Side) (i : ℕ)
  | timer (j : Side)
  | admission
  deriving DecidableEq

/-- Pending factorial coefficient at a test, including the current group ((116) with the
§48 values `P`, `e`, `r₁`, `r₂`): the displayed entry minus the test's own price. -/
noncomputable def pendingCoef : TestId → ℚ
  | .harvest .one i => Round44.total - ((i : ℚ) - 1) * Round44.unit
  | .harvest .two i => (Round44.last - i + 1) * Round44.unit + Round44.tailTwo
  | .timer .one => (Round44.last - Round44.skipTo) * Round44.unit + Round44.tailOne + Round44.tailTwo
  | .timer .two => Round44.tailTwo
  | .admission => 0

/-- Integer invocation cap `2^{⌈(b + ξ + pending) d bit(n)/κ⌉}` (line 11787). -/
noncomputable def invCap (a : ℕ) (t : TestId) : ℕ := 2 ^ expBits (Round44.offset + pendingCoef t) a

/-- Invocation counters (every test counts failed and passed invocations). -/
abbrev Ctr := TestId → ℕ

/-- Count one invocation; `none` is an overflow ("abort before work on an overflow"). -/
noncomputable def tick (a : ℕ) (t : TestId) (c : Ctr) : Option Ctr :=
  if c t < invCap a t then some (Function.update c t (c t + 1)) else none

/-- Timer slice `2^{⌈a u_j d bit(n)/κ⌉}` bit steps with `a = 1.94326` ((119), (36)). -/
noncomputable def sliceLen (a : ℕ) (j : Side) : ℕ := 2 ^ expBits (Round44.timer * hiRoot j) a

/-! ## Ledger rows used as charge tags (indices into `Round44.charges`) -/

def rowAt (i : ℕ) (h : i < Round44.charges.length := by decide +kernel) : ChargeTag :=
  .row ⟨i, h⟩

def tagDependence : ChargeTag := rowAt 6
def tagAdmissions : ChargeTag := rowAt 11
def tagDraws : ChargeTag := rowAt 15

/-- Harvest rows `harvestOne` (16) and `harvestTwo` (18): one price for every index of the
support (`Round44.allFirstBands`, `Round44.allSecondBands`). -/
def tagHarvest : Side → ChargeTag
  | .one => rowAt 16
  | .two => rowAt 18

/-- Timer rows `timerOne` (17) and `timerTwo` (19). -/
def tagTimer : Side → ChargeTag
  | .one => rowAt 17
  | .two => rowAt 19

/-! ## Data passed between stages -/

/-- One H.1 old-field draw, with the root modulus `σ` that guard (29) tests. -/
structure FieldData where
  d : ℕ
  Q : ℤ
  r0 : ℤ
  coeffs : List ℤ
  sigma : ℕ

def FieldData.evalF (F : FieldData) (x y : ℤ) : ℤ :=
  ((List.range (F.d + 1)).map fun i => F.coeffs.getD i 0 * x ^ i * y ^ (F.d - i)).sum

/-- The rational environment fixed before the field's algebraic side (G.20 conditioning). -/
def FieldData.env (F : FieldData) : ℤ × ℤ := (F.Q, F.r0)

/-- The auxiliary bank of the one-bank geometry (28): its fields and proposals. -/
structure Bank where
  fields : List FieldData
  proposals : List (ℤ × ℤ)

/-- Public part of a private draw: the rectangle pair `(u, v)` and the public square `R`. -/
structure ShapePublic where
  coords : ℕ × ℕ
  sq : ℕ

/-- A private draw: public part and the private root. -/
structure Shape where
  pub : ShapePublic
  root : ℕ

abbrev Probe := ℕ × ℕ
abbrev Tree := List (ℤ × ℤ)

structure PublicRow where
  atoms : List (ℤ × ℤ)
  sq : ℕ

structure Harvest where
  primes : List ℕ := []
  exhausted : List ℕ := []

structure SparseF2 where
  h : ℕ
  entries : List (ℕ × ℕ)

/-! ## Stage signatures (cited subroutines) -/

/-- The cited subroutines of the r44 program, with frozen types (DESIGN.md §3). -/
structure Stages where
  /-- H.3 individual-prime batch at `y` with its initial trial divisions ((115); §32
  "Successive bridges and the small-divisor search"; [K, pp. 129–132]). -/
  smallBatch : (a : ℕ) → Prog (Option ℕ)
  /-- H.1 old-field draw, the **original** draw before acceptance. -/
  rawField : (a : ℕ) → Prog FieldData
  /-- H.1/H.2 setup guards other than (29), failure atom, proper-gcd exits. -/
  acceptField : (a : ℕ) → FieldData → Prog (Res FieldData)
  /-- One auxiliary bank of the one-bank geometry (28) with its independent proposals. -/
  bankSetup : (a : ℕ) → FieldData → Prog (Res Bank)
  /-- One H.24 short-probe proposal. -/
  probeSample : (a : ℕ) → FieldData → Prog (Res (Option Probe))
  /-- One top request at private prime `p` of grid index `i`: the old descent (H.2–H.4,
  H.15–H.17, shrink .32, slope .51) and the auxiliary ideal boxes and rational entry. -/
  topRequest : (a : ℕ) → FieldData → Bank → ℕ → ℕ → Prog (Res Tree)
  /-- H.5/H.21 row formation from the trees of one admitted shape. -/
  assembleRow : (a : ℕ) → FieldData → ShapePublic → List Tree → Option PublicRow
  /-- H.21/E.27 column registration, probe signs and late registration. -/
  assemble : (a : ℕ) → FieldData → List Probe → List PublicRow → Prog SparseF2
  /-- [R] §9 products and integral root (18/17 multiplier). -/
  liftRoot : (a : ℕ) → FieldData → List PublicRow → List ℕ → Prog (Res ℕ)
  /-- One slice of `T` bit steps of the **fixed round 42 program** on input `x`, started from
  scratch with fresh public bits ((119), (36)); `some fs` if it finished in time. -/
  slice42 : (x T : ℕ) → Prog (Option (List ℕ))
  /-- The constant `A` of the cushion `2^{20 A² t_d}` in (29) ([K] H.1). -/
  guardA : ℕ
  /-- `Y₁, Y₂`: maxima over the old paths of the first two ideal ceilings (29). -/
  rootY1 : ℕ → ℕ
  rootY2 : ℕ → ℕ
  columnBound : ℕ → ℕ
  confidence : ℕ → ℕ
  probeCount : ℕ → ℕ
  probeCap : ℕ → ℕ

/-- `R_s = 32 (C_col + 1) P′` draws (line 11735). -/
noncomputable def shapeCap (S : Stages) (a : ℕ) : ℕ := 32 * (S.columnBound a + 1) * invShapeProb a

/-- **Guard (29)**: `σ ≥ 2^{20 A² t_d} Y₁² Y₂` with `t_d = d bit(n)` (line 4998). -/
noncomputable def guard29 (S : Stages) (a : ℕ) (F : FieldData) : Prop :=
  2 ^ (20 * S.guardA ^ 2 * ((schedule a).d * bitLen (schedule a).n)) * S.rootY1 a ^ 2 * S.rootY2 a
    ≤ F.sigma

/-! ## Private draw and public rectangle recovery (§48, (117), lines 11891–11921) -/

def nrm (u : ℤ × ℤ) : ℤ := u.1 ^ 2 + u.2 ^ 2
def dot (u v : ℤ × ℤ) : ℤ := u.1 * v.1 + u.2 * v.2

/-- Planar (Lagrange–Gauss) reduction with fuel; returns the shorter basis vector. -/
def gauss : ℕ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ
  | 0, u, _ => u
  | f + 1, u, v =>
    if nrm v < nrm u then gauss f v u
    else
      let μ := (2 * dot u v + nrm u) / (2 * nrm u)
      let w := (v.1 - μ * u.1, v.2 - μ * u.2)
      if nrm u ≤ nrm w then u else gauss f w u

/-- `X_j = 2^{L_j}` ((117)). -/
noncomputable def sideX (a : ℕ) (j : Side) : ℕ := 2 ^ sideBits a j

open Classical in
/-- Recovery of the ordered pair from the public square `R`: reduce the lattice with basis
`(X₂N, 0), (X₂R, X₁)`, unscale, fix the sign with positive denominator, and require a
positive primitive unit pair in `[1, X₁] × [1, X₂]`; return any proper gcd with `N`. -/
noncomputable def rectRecover (a R : ℕ) : Res (ℕ × ℕ) :=
  let X1 : ℤ := sideX a .one
  let X2 : ℤ := sideX a .two
  let s := gauss (8 * (bitLen a + 1)) (X2 * a, 0) (X2 * R, X1)
  let u0 := s.1 / X2
  let v0 := s.2 / X1
  let u := if v0 < 0 then -u0 else u0
  let v := if v0 < 0 then -v0 else v0
  if v = 0 ∨ u ≤ 0 ∨ X1 < u ∨ X2 < v then .fail
  else if Int.gcd u v ≠ 1 then .fail
  else
    let gu := Nat.gcd u.toNat a
    let gv := Nat.gcd v.toNat a
    if 1 < gu ∧ gu < a then .split gu
    else if 1 < gv ∧ gv < a then .split gv
    else if gu ≠ 1 ∨ gv ≠ 1 then .fail
    else .ok (u.toNat, v.toNat)

/-- Fixed polynomial charge. -/
def polyCharge (a : ℕ) : ℕ := (bitLen a + 1) ^ 8

/-- One private draw ([K] E.4 block, lines 11898–11899): a uniform `bit(N)`-bit root,
rejection outside `[1, N)`, a proper-gcd exit, the public square `R = root² mod N`, and the
rectangle recovery. Every branch is charged to the draw row. -/
noncomputable def drawShape (a : ℕ) : Prog (Res Shape) := do
  charge tagDraws (polyCharge a)
  charge (.sub .lattice) (polyCharge a)
  let r ← bits (bitLen a)
  if r = 0 ∨ a ≤ r then return .fail
  let g := Nat.gcd r a
  if 1 < g ∧ g < a then return .split g
  if g ≠ 1 then return .fail
  let R := r ^ 2 % a
  match rectRecover a R with
  | .split u => return .split u
  | .fail => return .fail
  | .ok uv => return .ok ⟨⟨uv, R⟩, r⟩

/-! ## Bounded elliptic split tree (r09 verbatim: §12 lines 1754–1821 of the r09 supplement) -/

inductive EPt (a : ℕ)
  | inf
  | aff (x y : ZMod a)

def ecAdd {a : ℕ} (A : ZMod a) : EPt a → EPt a → Sum ℕ (EPt a)
  | .inf, Q => .inr Q
  | P, .inf => .inr P
  | .aff x1 y1, .aff x2 y2 =>
    let g := Nat.gcd (x2 - x1).val a
    if 1 < g ∧ g < a then .inl g
    else if g = 1 then
      let l := (y2 - y1) * (x2 - x1)⁻¹
      let x3 := l ^ 2 - x1 - x2
      .inr (.aff x3 (l * (x1 - x3) - y1))
    else
      let g' := Nat.gcd (y1 + y2).val a
      if 1 < g' ∧ g' < a then .inl g'
      else if g' = 1 then
        let l := (3 * x1 ^ 2 + A) * (2 * y1)⁻¹
        let x3 := l ^ 2 - 2 * x1
        .inr (.aff x3 (l * (x1 - x3) - y1))
      else .inr .inf

def ecMul {a : ℕ} (A : ZMod a) (P : EPt a) (k : ℕ) : Sum ℕ (EPt a) :=
  if _hk : k = 0 then .inr .inf
  else
    match ecMul A P (k / 2) with
    | .inl g => .inl g
    | .inr Q =>
      match ecAdd A Q Q with
      | .inl g => .inl g
      | .inr Q2 => if k % 2 = 1 then ecAdd A Q2 P else .inr Q2
termination_by k
decreasing_by omega

def scalarPowers (a z : ℕ) : List ℕ :=
  ((List.range (z + 1)).filter fun ℓ => decide (ℓ.Prime ∧ ℓ % 2 = 1)).map
    fun ℓ => ℓ ^ Nat.log ℓ (16 * a ^ 2)

def ecMulAll {a : ℕ} (A : ZMod a) : EPt a → List ℕ → Sum ℕ (EPt a)
  | P, [] => .inr P
  | P, k :: ks =>
    match ecMul A P k with
    | .inl g => .inl g
    | .inr Q => ecMulAll A Q ks

def ecmTrial (a z : ℕ) : Prog (Option ℕ) := do
  let A ← bits (bitLen a)
  let x0 ← bits (bitLen a)
  let y0 ← bits (bitLen a)
  if a ≤ A ∨ a ≤ x0 ∨ a ≤ y0 then return none
  let A' : ZMod a := A
  let x' : ZMod a := x0
  let y' : ZMod a := y0
  let B := y' ^ 2 - x' ^ 3 - A' * x'
  let g := Nat.gcd (4 * A' ^ 3 + 27 * B ^ 2).val a
  if 1 < g ∧ g < a then return some g
  if g ≠ 1 then return none
  match ecMulAll A' (.aff x' y') (scalarPowers a z) with
  | .inl u => return some u
  | .inr _ => return none

open Classical in
noncomputable def smallFactor (c z : ℕ) : Option ℕ :=
  if h : ∃ p, p ≤ z ∧ p.Prime ∧ p ∣ c then some (Nat.find h) else none

open Classical in
noncomputable def ecmTree (tag : ChargeTag) (z trials : ℕ) : ℕ → List ℕ → Harvest → Prog Harvest
  | 0, _, acc => pure acc
  | _ + 1, [], acc => pure acc
  | fuel + 1, c :: rest, acc => do
    charge (.sub .control) (controlCharge c)
    if c ≤ 1 then ecmTree tag z trials fuel rest acc
    else if c.Prime then ecmTree tag z trials fuel rest { acc with primes := c :: acc.primes }
    else
      match perfectRoot c with
      | some r => ecmTree tag z trials fuel (r :: c / r :: rest) acc
      | none =>
        match smallFactor c z with
        | some p => ecmTree tag z trials fuel (p :: c / p :: rest) acc
        | none => do
          let res ← repeatCap trials (do charge tag (z * (bitLen c + 1) ^ 8); ecmTrial c z)
          match res with
          | some u => ecmTree tag z trials fuel (u :: c / u :: rest) acc
          | none => ecmTree tag z trials fuel rest { acc with exhausted := c :: acc.exhausted }

/-- `t_X / log 2` for `X = 2^e`, `t_X = √(log X log log X)`. -/
noncomputable def tXbits (e : ℕ) : ℝ :=
  Real.sqrt ((e : ℝ) * Real.log 2 * Real.log ((e : ℝ) * Real.log 2)) / Real.log 2

/-- Elliptic caps at band `i` with `l = t' = .707107`: scalar cutoff `2^{⌈l t_X⌉}` and
trial cap `2^{⌈t' t_X⌉} L_c` at `X = 2^{E_i}` (lines 11706–11708, §12). -/
noncomputable def ellipticCaps (S : Stages) (a i : ℕ) : ℕ × ℕ :=
  let e := ⌈((Round44.scalar : ℚ) : ℝ) * tXbits (bandUpper a i)⌉₊
  (2 ^ e, 2 ^ e * S.confidence a)

def treeFuel (c : ℕ) : ℕ := 4 * bitLen c + 4

/-- Partial elliptic harvest of coordinate `c` at band `i` of side `j`. -/
noncomputable def privateScreen (S : Stages) (a : ℕ) (j : Side) (i c : ℕ) : Prog Harvest :=
  let zt := ellipticCaps S a i
  ecmTree (tagHarvest j) zt.1 zt.2 (treeFuel c) [c] {}

open Classical in
/-- Distinct certified primes of band `i` in a harvest. -/
noncomputable def certifiedIn (a i : ℕ) (hv : Harvest) : List ℕ :=
  (hv.primes.filter fun p => decide (InBand a i p)).dedup

/-! ## One side: ordered lower stages, exact division, size gate, timed r42 call, verification -/

/-- Outcome of a side or an attempt: overflow abort, rejection (counters kept), or success. -/
inductive Att (α : Type)
  | abort
  | reject (c : Ctr)
  | ok (c : Ctr) (x : α)

/-- Increasing lower stages; each takes exactly `k_{ji}` distinct certified band primes. -/
noncomputable def lowerStages (S : Stages) (a : ℕ) (j : Side) (c : ℕ) :
    List ℕ → Ctr → List (ℕ × ℕ) → Prog (Att (List (ℕ × ℕ)))
  | [], ctr, acc => pure (.ok ctr acc)
  | i :: is, ctr, acc =>
    match tick a (.harvest j i) ctr with
    | none => pure .abort
    | some ctr' => do
      let hv ← privateScreen S a j i c
      let ps := certifiedIn a i hv
      if groupSlots a j i ≤ ps.length then
        lowerStages S a j c is ctr' (acc ++ (ps.take (groupSlots a j i)).map fun p => (i, p))
      else pure (.reject ctr')

/-- Re-tag a cited stage's whole bill to one ledger row (the timer row pays the slice). -/
def retag {α : Type} (t : ChargeTag) (p : Prog α) : Prog α := fun ω i =>
  let r := p ω i
  ⟨r.val, r.pos, [(t, r.bill.total)]⟩

open Classical in
/-- Up to `k` fresh slices of the r42 program; each returned list is verified. Each slice is
charged its full length times a polynomial (interruptible simulation, counters,
verification) on every invocation, also on timeout (lines 12026–12031, 5605–5614); the
slice's own bill is also kept, re-tagged to the timer row (at most `T` by contract). -/
noncomputable def timedCall (S : Stages) (a : ℕ) (j : Side) (x : ℕ) : ℕ → Prog (Option (List ℕ))
  | 0 => pure none
  | k + 1 => do
    charge (tagTimer j) (sliceLen a j * polyCharge a)
    let r ← retag (tagTimer j) (S.slice42 x (sliceLen a j))
    match r with
    | some fs =>
      if fs.prod = x ∧ ∀ p ∈ fs, p.Prime then pure (some fs) else timedCall S a j x k
    | none => timedCall S a j x k

/-- Complete verification of one coordinate (line 11765): squarefree product, all group
counts, primality and band membership, including the terminal band. -/
def verifySide (a : ℕ) (j : Side) (c : ℕ) (sel : List (ℕ × ℕ)) (fs : List ℕ) : Prop :=
  ((sel.map Prod.snd) ++ fs).Nodup ∧ ((sel.map Prod.snd) ++ fs).prod = c ∧
    (∀ e ∈ sel, InBand a e.1 e.2) ∧ (∀ p ∈ fs, InBand a mIdx p) ∧
    fs.length = groupSlots a j mIdx ∧
    ∀ i ∈ lowerIdx j, (sel.filter fun e => e.1 = i).length = groupSlots a j i

open Classical in
/-- Side `j` on coordinate `c`: lower stages, division, gate, timer, verification. Returns the
top parents `(i, p)` of the side (all its group primes). -/
noncomputable def screenSide (S : Stages) (a : ℕ) (j : Side) (c : ℕ) (ctr : Ctr) :
    Prog (Att (List (ℕ × ℕ))) := do
  charge (.sub .verify) (polyCharge a)
  match ← lowerStages S a j c (lowerIdx j) ctr [] with
  | .abort => pure .abort
  | .reject ctr' => pure (.reject ctr')
  | .ok ctr' sel =>
    let D := (sel.map Prod.snd).prod
    if ¬ (D ∣ c ∧ 1 ≤ c / D ∧ c / D ≤ 2 ^ gateExp a j) then pure (.reject ctr')
    else if c / D = 1 then
      pure (if verifySide a j c sel [] then .ok ctr' sel else .reject ctr')
    else
      match tick a (.timer j) ctr' with
      | none => pure .abort
      | some ctr'' => do
        match ← timedCall S a j (c / D) (bitLen a) with
        | none => pure (.reject ctr'')
        | some fs =>
          pure (if verifySide a j c sel fs then .ok ctr'' (sel ++ fs.map fun p => (mIdx, p))
            else .reject ctr'')

/-! ## Scalar-projection Wiedemann kernel (r09 verbatim; §13 of the r09 supplement) -/

open Polynomial

open Classical in
noncomputable def SparseF2.mat (M : SparseF2) : Matrix (Fin M.h) (Fin M.h) (ZMod 2) :=
  fun j i => ((M.entries.filter fun e => decide (e.1 = i.val ∧ e.2 = j.val)).length : ZMod 2)

def randVec (h : ℕ) : Prog (Fin h → ZMod 2) := do
  let r ← bits h
  pure fun i => if r.testBit i.val then 1 else 0

noncomputable def scalarSeq {h : ℕ} (A : Matrix (Fin h) (Fin h) (ZMod 2)) (v w : Fin h → ZMod 2)
    (j : ℕ) : ZMod 2 :=
  dotProduct w ((A ^ j).mulVec v)

noncomputable def seqPoly {h : ℕ} (A : Matrix (Fin h) (Fin h) (ZMod 2)) (v w : Fin h → ZMod 2) :
    (ZMod 2)[X] :=
  ∑ j ∈ Finset.range (2 * h), C (scalarSeq A v w j) * X ^ (2 * h - 1 - j)

open Classical in
noncomputable def euclidStop (h : ℕ) :
    ℕ → (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X]
  | 0, _, _, _, b => b
  | fuel + 1, rPrev, r, bPrev, b =>
    if r.degree < (h : WithBot ℕ) then b
    else
      let q := rPrev / r
      euclidStop h fuel r (rPrev - q * r) b (bPrev - q * b)

noncomputable def observerPoly {h : ℕ} (A : Matrix (Fin h) (Fin h) (ZMod 2))
    (v w : Fin h → ZMod 2) : (ZMod 2)[X] :=
  normalize (euclidStop h (2 * h + 2) (X ^ (2 * h)) (seqPoly A v w) 0 1)

def observers (h : ℕ) : ℕ → Prog (List (Fin h → ZMod 2))
  | 0 => pure []
  | k + 1 => do
    let w ← randVec h
    let ws ← observers h k
    pure (w :: ws)

open Classical in
noncomputable def wiedemann (n : ℕ) (M : SparseF2) : Prog (Option (List ℕ)) := do
  let k := bitLen (8 * M.h)
  charge tagDependence (k * M.h * (M.entries.length + M.h) * (n + 1) ^ 4)
  let A := M.mat
  let v ← randVec M.h
  let ws ← observers M.h k
  let mPoly := ws.foldl (fun acc w => lcm acc (observerPoly A v w)) 1
  if X ∣ mPoly then
    let zv := (aeval A (mPoly /ₘ X)).mulVec v
    if zv ≠ 0 ∧ A.mulVec zv = 0 then
      return some (((List.finRange M.h).filter (fun i => decide (zv i ≠ 0))).map Fin.val)
    else return none
  else return none

/-! ## The epoch -/

/-- Finite-size backup guards: `d ≥ 3`, both rectangle sides at least one bit, nonempty
occupied bands (line 11896 "usual finite-size backup"). -/
noncomputable def guardsOK (a : ℕ) : Prop :=
  3 ≤ (schedule a).d ∧ 1 ≤ sideBits a .one ∧ 1 ≤ sideBits a .two ∧
    ∀ i ∈ occupied .one ++ occupied .two, bandLower a i < bandUpper a i

noncomputable def buildProbes (S : Stages) (a : ℕ) (F : FieldData) :
    ℕ → List Probe → Prog (Res (List Probe))
  | 0, acc => pure (if S.probeCount a ≤ acc.length then .ok acc else .fail)
  | k + 1, acc =>
    if S.probeCount a ≤ acc.length then pure (.ok acc)
    else Res.andThen (S.probeSample a F) fun o =>
      buildProbes S a F k (match o with | some p => p :: acc | none => acc)

/-- Top requests at every group prime of one admitted shape (`K` of them), then the row. -/
noncomputable def descend (S : Stages) (a : ℕ) (F : FieldData) (bk : Bank) (pub : ShapePublic) :
    List (ℕ × ℕ) → List Tree → Prog (Res PublicRow)
  | [], ts => pure (match S.assembleRow a F pub ts with | some r => .ok r | none => .fail)
  | (i, p) :: rest, ts =>
    Res.andThen (S.topRequest a F bk i p) fun t => descend S a F bk pub rest (t :: ts)

def rowsNeeded (S : Stages) (a : ℕ) : ℕ := S.columnBound a + 1

/-- Up to `R_s` private draws until `C_col + 1` rows. Side 1 finishes before side 2 starts
(§47); counters persist over the epoch; an overflow ends the epoch (`.fail`). -/
noncomputable def collectRows (S : Stages) (a : ℕ) (F : FieldData) (bk : Bank) :
    ℕ → Ctr → List (PublicRow × ℕ) → Prog (Res (List (PublicRow × ℕ)))
  | 0, _, acc => pure (.ok acc)
  | k + 1, ctr, acc =>
    if rowsNeeded S a ≤ acc.length then pure (.ok acc)
    else do
      match ← drawShape a with
      | .split u => pure (.split u)
      | .fail => collectRows S a F bk k ctr acc
      | .ok sh =>
        match ← screenSide S a .one sh.pub.coords.1 ctr with
        | .abort => pure .fail
        | .reject c1 => collectRows S a F bk k c1 acc
        | .ok c1 tops1 =>
          match ← screenSide S a .two sh.pub.coords.2 c1 with
          | .abort => pure .fail
          | .reject c2 => collectRows S a F bk k c2 acc
          | .ok c2 tops2 =>
            match tick a .admission c2 with
            | none => pure .fail
            | some c3 => do
              charge tagAdmissions (polyCharge a)
              match ← descend S a F bk sh.pub (tops1 ++ tops2) [] with
              | .split u => pure (.split u)
              | .fail => collectRows S a F bk k c3 acc
              | .ok row => collectRows S a F bk k c3 ((row, sh.root) :: acc)

def privateRoot (a : ℕ) (rows : List (PublicRow × ℕ)) (dep : List ℕ) : ℕ :=
  (dep.map fun i => (rows.getD i (⟨[], 0⟩, 1)).2).prod % a

/-- The factor-exit filter (release 2.1.0): a claimed factor counts only if it is a proper
divisor, `1 < u < a` and `u ∣ a`. Any other claimed factor becomes `none`. -/
def properExit (a : ℕ) : Option ℕ → Option ℕ
  | some u => if 1 < u ∧ u < a ∧ u ∣ a then some u else none
  | none => none

open Classical in
/-- The body of one capped r44 epoch. A small batch ends the epoch only with a proper divisor;
otherwise the epoch goes on to the field draw. -/
noncomputable def fastEpochCore (S : Stages) (a : ℕ) : Prog (Option ℕ) := do
  charge (.sub .setup) (polyCharge a)
  if ¬ guardsOK a then return none
  match properExit a (← S.smallBatch a) with
  | some u => return some u
  | none =>
    let F0 ← S.rawField a
    let body : Prog (Res ℕ) :=
      Res.andThen (S.acceptField a F0) fun F =>
      if ¬ guard29 S a F then pure .fail else
      Res.andThen (S.bankSetup a F) fun bk =>
      Res.andThen (buildProbes S a F (S.probeCap a) []) fun probes =>
      Res.andThen (collectRows S a F bk (shapeCap S a) (fun _ => 0) []) fun rows =>
      if rows.length < rowsNeeded S a then pure .fail
      else do
        let pubs := rows.map Prod.fst
        let M ← S.assemble a F probes pubs
        match ← wiedemann (bitLen a) M with
        | none => pure .fail
        | some dep =>
          Res.andThen (S.liftRoot a F pubs dep) fun X => do
            charge (.sub .finalGcd) (polyCharge a)
            let Y := privateRoot a rows dep
            pure (.split (Nat.gcd ((X + a - Y) % a) a))
    match ← body with
    | .split u => return some u
    | _ => return none

/-- One capped r44 epoch on cofactor `a`. Every exit passes `properExit`, so the epoch returns
either `none` or a proper divisor of `a`; the controller still verifies it. -/
noncomputable def fastEpoch (S : Stages) (a : ℕ) : Prog (Option ℕ) := do
  let o ← fastEpochCore S a
  pure (properExit a o)

/-- The fixed r44 program: the controller of CostModel.lean driving the r44 epoch. -/
noncomputable def factorR44 (S : Stages) : EpochFamily := fastEpoch S

end Step3.Program
