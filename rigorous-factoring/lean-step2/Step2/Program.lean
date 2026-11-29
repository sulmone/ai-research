import Step2.CostModel
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Step 2, phase A: the fixed fine-grid program (§13, `m = 2^44`)

Line numbers refer to `publish/release-1.1/frozen/supplement-c2.15463.tex`.

What is concrete here (a transcription of the supplement text):
* every integer schedule, through step 1's `Ledger` definitions (degree, base, bands, first
  children, internal recurrence, small elliptic cutoff `U`, elliptic exponents, quotas)
  (lines 121–174, 832–870, 1917–1932, 2108–2131);
* the search and shape caps of §4 and §13 (lines 404–416, 2009–2017);
* the bounded elliptic split tree of §12/§13 with gcd-checked affine arithmetic
  (lines 1754–1821, 1971–1994);
* the scalar-projection Wiedemann kernel of §13 (lines 2023–2087);
* the epoch glue: one field per epoch, probes, capped shape attempts, stopped private screens,
  admission, tagged top requests, assembly, kernel, integral lift and the E.5 gcd;
* the controller (CostModel.lean): fresh epochs, persistent trial division, verified recursion.

What is a *stage signature* only (field of `Stages`): the subroutines the supplement imports by
citation from KeyBreak [K], [T2] and [R] without restating them: the H.1 sampler and its
acceptance tests, one H.24 probe proposal, the §4 private shape draw, [R]'s partial-harvest pass
rule, the H.2–H.4 top request (with the §13 top test inside), row formation (H.5/H.21), matrix
assembly (H.21/E.27, retained signs) and the [R] §9 integral lift. DESIGN.md lists each one and
why it cannot be transcribed from the supplement alone.

The type discipline enforces the E.5 rule "the public side reads no private records": stage
signatures receive only `ShapePublic`; the private root enters only the final gcd.
-/

namespace Step2.Program

open Step2 Prog

/-! ## Schedules (lines 121–174, 832–870, 1928–1932, 2108–2131) -/

/-- `⌊a^{1/d}⌋`. -/
def rootFloor (a d : ℕ) : ℕ := Nat.findGreatest (fun M => M ^ d ≤ a) a

/-- The integer schedule of the fixed program at input `a`. -/
structure Schedule where
  /-- `n = bit(a)` -/
  n : ℕ
  /-- least odd `d ≥ 3` with `d³ bit(n) ≥ κ³ n` (step 1 `Ledger.degree`) -/
  d : ℕ
  /-- `t = d · bit(n)` -/
  t : ℕ
  /-- `e_B = ⌈b t / κ⌉`, `B = 2^{e_B}` -/
  eB : ℕ
  /-- `M = ⌊a^{1/d}⌋` -/
  M : ℕ
  /-- `U = 2^{⌈√d⌉ e_B}` (line 1928) -/
  eU : ℕ

noncomputable def schedule (a : ℕ) : Schedule :=
  let n := bitLen a
  let d := Ledger.degree n
  let eB := Ledger.baseExp n d
  { n := n, d := d, t := d * Ledger.bitLength n, eB := eB, M := rootFloor a d,
    eU := Ledger.smallCutoffExp d eB }

/-- Band index `h : Fin m` is the supplement's band `h+1`. -/
def bandIdx (h : Fin Ledger.m) : ℕ := h.val + 1

/-- Private band exponents: primes in `(2^{lower}, 2^{upper}]` (lines 156–160, 859–861). -/
noncomputable def bandUpper (a : ℕ) (h : Fin Ledger.m) : ℕ :=
  Ledger.upperExp (bandIdx h) (schedule a).n (schedule a).d
noncomputable def bandLower (a : ℕ) (h : Fin Ledger.m) : ℕ :=
  Ledger.lowerExp (bandIdx h) (schedule a).n (schedule a).d

/-- A prime of band `h`. -/
def InBand (a : ℕ) (h : Fin Ledger.m) (p : ℕ) : Prop :=
  p.Prime ∧ 2 ^ bandLower a h < p ∧ p ≤ 2 ^ bandUpper a h

/-- First-child exponent of path `h`: `e_{h,1} = ⌊x_h n / d⌋`, `Y_{h,1} = 2^{e_{h,1}}`. -/
noncomputable def firstChildExp (a : ℕ) (h : Fin Ledger.m) : ℕ :=
  Ledger.firstChild (bandIdx h) (schedule a).n (schedule a).d

/-- `Y_{max,1}`: the largest first-child cutoff (band `m`). -/
noncomputable def yMax (a : ℕ) : ℕ := 2 ^ Ledger.firstChild Ledger.m (schedule a).n (schedule a).d

/-- `U`. -/
noncomputable def cutU (a : ℕ) : ℕ := 2 ^ (schedule a).eU

/-- Internal recurrence along one tagged path (lines 141–150, 862–866): exponents above the base. -/
def descentPath (eB : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, e => if e ≤ eB then [] else e :: descentPath eB fuel (Ledger.nextChild eB (e - eB))

/-- Path depth `j` (maximum over bands is attained at band `m`). -/
noncomputable def depth (a : ℕ) : ℕ :=
  let e := Ledger.firstChild Ledger.m (schedule a).n (schedule a).d
  (descentPath (schedule a).eB e e).length

/-- Dyadic prime cells `(2^j, 2^{j+1}]`. -/
def dyadicPrimes (j : ℕ) : Finset ℕ := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime

/-- The complete private cells of all bands (lines 994–997, 1958–1961): `D^{O(1)}` of them. -/
noncomputable def cells (a : ℕ) : List (Finset ℕ) :=
  (List.finRange Ledger.m).flatMap fun h =>
    (List.range' (bandLower a h) (bandUpper a h - bandLower a h)).map dyadicPrimes

/-! ## Private tuples and caps (lines 380–416, 1832–1838, 2009–2017) -/

noncomputable def tupleCount (a : ℕ) (h : Fin Ledger.m) : ℕ :=
  Ledger.tupleCount (bandIdx h) (schedule a).n (schedule a).d
/-- `k_h = t_h + ⌈t_h / l_h⌉` -/
noncomputable def slots (a : ℕ) (h : Fin Ledger.m) : ℕ := Ledger.slots (tupleCount a h)
/-- `l_h = bit(t_h)` -/
noncomputable def slotBits (a : ℕ) (h : Fin Ledger.m) : ℕ := Ledger.bitLength (tupleCount a h)

/-- `K_t = 2 Σ_h k_h` -/
noncomputable def Kt (a : ℕ) : ℕ := 2 * ∑ h : Fin Ledger.m, slots a h
/-- `M_c = n + 1` -/
noncomputable def Mc (a : ℕ) : ℕ := (schedule a).n + 1
/-- `L_s = bit(64 K_t M_c)` -/
noncomputable def Ls (a : ℕ) : ℕ := Ledger.bitLength (64 * Kt a * Mc a)
/-- `q_s = 128 L_s` -/
noncomputable def qs (a : ℕ) : ℕ := 128 * Ls a

/-- Inverse shape probability bound `P'` with the §12 constant `1024` (lines 392, 1834–1836). -/
noncomputable def invShapeProb (a : ℕ) : ℕ :=
  2 ^ (10 * (Ledger.m + 1)) * ((schedule a).n + 2) ^ (4 * Ledger.m) *
    ∏ h : Fin Ledger.m, (1024 * slots a h * slotBits a h) ^ (2 * slots a h)

/-- The §13 cap multiplier on all three H.15 search caps (line 2009). -/
def capMult : ℕ := Ledger.capFactor

/-! ## Data passed between stages -/

/-- One H.1 field draw: `G = QX - r₀Y` and the coefficients of `F` (lines 165–170). -/
structure FieldData where
  d : ℕ
  Q : ℤ
  r0 : ℤ
  coeffs : List ℤ

/-- Homogeneous value `F(x, y) = Σ_i f_i x^i y^{d-i}`. -/
def FieldData.evalF (F : FieldData) (x y : ℤ) : ℤ :=
  ((List.range (F.d + 1)).map fun i => F.coeffs.getD i 0 * x ^ i * y ^ (F.d - i)).sum

/-- The linear form `G(x, y) = Q x - r₀ y`. -/
def FieldData.evalG (F : FieldData) (x y : ℤ) : ℤ := F.Q * x - F.r0 * y

/-- The rational environment fixed before the field's algebraic side (G.20 conditioning). -/
def FieldData.env (F : FieldData) : ℤ × ℤ := (F.Q, F.r0)

/-- The public part of a private shape: its two coordinates and the public square residue
(the "public ratio" of E.5). -/
structure ShapePublic where
  coords : ℕ × ℕ
  sq : ℕ

/-- A private shape: public part and the padded private root record (lines 421, 1856–1859). -/
structure Shape where
  pub : ShapePublic
  root : ℕ

/-- A degree-one probe: prime and root (H.22–H.26). -/
abbrev Probe := ℕ × ℕ

/-- A descent tree from one top request: its retained points (H.2–H.5). -/
abbrev Tree := List (ℤ × ℤ)

/-- A completed public row (H.5/H.21): retained atoms and the public square residue. -/
structure PublicRow where
  atoms : List (ℤ × ℤ)
  sq : ℕ

/-- Certified output of an elliptic split tree. -/
structure Harvest where
  primes : List ℕ := []
  exhausted : List ℕ := []

/-- The retained parity matrix, transposed and zero-padded to `h × h` (lines 2024–2041). -/
structure SparseF2 where
  h : ℕ
  /-- `(row, column)` occurrences; parity is the count modulo two. -/
  entries : List (ℕ × ℕ)

/-! ## Stage signatures (cited subroutines, not restated in the supplement) -/

/-- The cited subroutines of the fixed program, with frozen types. Each field is a phase-B
transcription target; its source is given in DESIGN.md §"Stages". -/
structure Stages where
  /-- [T2] H.1 finite Gaussian field: the **original** draw, before acceptance (lines 165–169). -/
  rawField : (a : ℕ) → Prog FieldData
  /-- H.1/H.2 guards, failure atom, setup timeouts, proper-gcd exits (lines 169–174). -/
  acceptField : (a : ℕ) → FieldData → Prog (Res FieldData)
  /-- One H.24 short-probe proposal: accepted probe or rejection (lines 1056–1066). -/
  probeSample : (a : ℕ) → FieldData → Prog (Res (Option Probe))
  /-- §4 private shape draw ([T2] central tuples, [R] §2) (lines 386–394). -/
  drawShape : (a : ℕ) → FieldData → Prog (Res Shape)
  /-- [R] §§3–6 certified partial-harvest pass rule for stage `h` (lines 394–400, 1840–1850). -/
  harvestPass : (a : ℕ) → Fin Ledger.m → ShapePublic → Harvest × Harvest → Bool
  /-- H.2–H.4 top request at private prime `p` of band `h`, tagged path `h`, with the §13
  bounded elliptic top test and H.3 at `U` inside (lines 1971–2022). -/
  topRequest : (a : ℕ) → FieldData → Fin Ledger.m → ℕ → Prog (Res Tree)
  /-- H.5/H.21 row formation from the trees of one admitted shape. -/
  assembleRow : (a : ℕ) → FieldData → ShapePublic → List Tree → Option PublicRow
  /-- H.21/E.27 column registration, probe signs (H.27 Jacobi) and late registration
  (lines 2024–2041, 423–463). -/
  assemble : (a : ℕ) → FieldData → List Probe → List PublicRow → Prog SparseF2
  /-- [R] §9 products and integral root with the §5 18/17 multiplier (lines 2088–2107):
  the public square root `X` modulo `a`. -/
  liftRoot : (a : ℕ) → FieldData → List PublicRow → List ℕ → Prog (Res ℕ)
  /-- `C(a)`: H.21 column bound (coefficient `b`). -/
  columnBound : ℕ → ℕ
  /-- `L_c(a)`: H.30–H.32 confidence parameter (polynomial in `n`). -/
  confidence : ℕ → ℕ
  /-- `t*(a)`: H.22 number of accepted probes (polynomial in `n`). -/
  probeCount : ℕ → ℕ
  /-- `Q_pr(a)`: H.24 proposal cap (polynomial in `n`). -/
  probeCap : ℕ → ℕ

/-- `R_s = 32 (C+1) P'` shape attempts (line 412). -/
noncomputable def shapeCap (S : Stages) (a : ℕ) : ℕ := 32 * (S.columnBound a + 1) * invShapeProb a

/-! ## Bounded elliptic split tree (§12 lines 1754–1821; §13 lines 1971–1994) -/

/-- Affine points modulo `a`, with infinity kept separate. -/
inductive EPt (a : ℕ)
  | inf
  | aff (x y : ZMod a)

/-- gcd-checked addition on `Y² = X³ + AX + B` modulo `a`. Returns a
proper divisor of `a` (left) or the sum (right). Every left value is a proper gcd.
(Branches: lines 1783–1792.) -/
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

/-- Binary scalar multiplication with gcd exits (line 1806: "binary multiplication"). -/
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

/-- The H.13 odd scalar in successive prime powers: each odd prime `ℓ ≤ z` to its largest
power at most `16 a²` (lines 1769–1772). -/
def scalarPowers (a z : ℕ) : List ℕ :=
  ((List.range (z + 1)).filter fun ℓ => decide (ℓ.Prime ∧ ℓ % 2 = 1)).map
    fun ℓ => ℓ ^ Nat.log ℓ (16 * a ^ 2)

/-- Apply the prime powers successively. -/
def ecMulAll {a : ℕ} (A : ZMod a) : EPt a → List ℕ → Sum ℕ (EPt a)
  | P, [] => .inr P
  | P, k :: ks =>
    match ecMul A P k with
    | .inl g => .inl g
    | .inr Q => ecMulAll A Q ks

/-- One elliptic trial on composite `a` (lines 1754–1762): three fresh `bit(a)`-bit words,
discard if any is `≥ a`, discriminant gcd, then the odd scalar with gcd exits. -/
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
/-- Least prime `≤ z` dividing `c`, if any (trial division through `z`, line 1757). -/
noncomputable def smallFactor (c z : ℕ) : Option ℕ :=
  if h : ∃ p, p ≤ z ∧ p.Prime ∧ p ∣ c then some (Nat.find h) else none

open Classical in
/-- The bounded split tree on a work list (lines 1794–1808, 1974–1979). Each unresolved node
gets at most `trials` elliptic trials; exhaustion ends that branch. Certified prime leaves
are kept with multiplicity by exact division. Per-trial charge `z · (bit c + 1)^8`
("scanning to `z` with deterministic primality tests and applying each prime power by binary
multiplication", lines 1805–1807). -/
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

/-- Elliptic parameters at cutoff exponent `e` (`Y = 2^e`): `k_Y` of H.3, scalar cutoff
`z = 2^{⌈l k_Y⌉}`, trial cap `2^{⌈t' k_Y⌉} L_c` (lines 1755–1757, 1794, 1974–1976). -/
noncomputable def ellipticCaps (S : Stages) (a e : ℕ) : ℕ × ℕ :=
  let kY := Ledger.ellipticScale (2 ^ e)
  (2 ^ Ledger.scalarExp kY, 2 ^ Ledger.trialExp kY * S.confidence a)

/-- Tree fuel: the compressed factor tree has fewer than `2n` nodes; allow `4n + 4`. -/
def treeFuel (c : ℕ) : ℕ := 4 * bitLen c + 4

/-- Stage `h` private screen on both coordinates, charged to the ledger row `screen h`. -/
noncomputable def privateScreen (S : Stages) (a : ℕ) (h : Fin Ledger.m) (pub : ShapePublic) :
    Prog (Harvest × Harvest) := do
  let (z, trials) := ellipticCaps S a (bandUpper a h)
  let tag : ChargeTag := .row (.screen h)
  let r1 ← ecmTree tag z trials (treeFuel pub.coords.1) [pub.coords.1] {}
  let r2 ← ecmTree tag z trials (treeFuel pub.coords.2) [pub.coords.2] {}
  pure (r1, r2)

open Classical in
/-- Stopped screens over the bands in order: the first failed stage stops the attempt.
Returns the top parents `(h, p)`: the first `k_h` distinct band primes of each coordinate. -/
noncomputable def screenAll (S : Stages) (a : ℕ) (pub : ShapePublic) :
    List (Fin Ledger.m) → Prog (Option (List (Fin Ledger.m × ℕ)))
  | [] => pure (some [])
  | h :: hs => do
    let r ← privateScreen S a h pub
    if S.harvestPass a h pub r then
      match ← screenAll S a pub hs with
      | some ps =>
        -- the k_h band primes of each coordinate become top parents of path h (at most K_t)
        let pick (hv : Harvest) : List ℕ :=
          ((hv.primes.filter fun p => decide (InBand a h p)).dedup.take (slots a h))
        pure (some ((pick r.1 ++ pick r.2).map (fun p => (h, p)) ++ ps))
      | none => pure none
    else pure none

/-! ## Scalar-projection Wiedemann kernel (lines 2023–2087) -/

open Polynomial

open Classical in
/-- Transposed, padded binary matrix `A` (entry `(j, i)` = parity of column `j` in row `i`). -/
noncomputable def SparseF2.mat (M : SparseF2) : Matrix (Fin M.h) (Fin M.h) (ZMod 2) :=
  fun j i => ((M.entries.filter fun e => decide (e.1 = i.val ∧ e.2 = j.val)).length : ZMod 2)

/-- A uniform binary vector from `h` fresh bits. -/
def randVec (h : ℕ) : Prog (Fin h → ZMod 2) := do
  let r ← bits h
  pure fun i => if r.testBit i.val then 1 else 0

/-- The scalar stream `w Aʲ v`. -/
noncomputable def scalarSeq {h : ℕ} (A : Matrix (Fin h) (Fin h) (ZMod 2)) (v w : Fin h → ZMod 2)
    (j : ℕ) : ZMod 2 :=
  dotProduct w ((A ^ j).mulVec v)

/-- `S(X) = Σ_{j<2h} (w Aʲ v) X^{2h-1-j}`. -/
noncomputable def seqPoly {h : ℕ} (A : Matrix (Fin h) (Fin h) (ZMod 2)) (v w : Fin h → ZMod 2) :
    (ZMod 2)[X] :=
  ∑ j ∈ Finset.range (2 * h), C (scalarSeq A v w j) * X ^ (2 * h - 1 - j)

open Classical in
/-- Euclid on `X^{2h}, S`, stopping at the first remainder of degree `< h` (zero allowed);
returns its Bezout coefficient `b` of `S` (lines 2052–2058). -/
noncomputable def euclidStop (h : ℕ) :
    ℕ → (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X]
  | 0, _, _, _, b => b
  | fuel + 1, rPrev, r, bPrev, b =>
    if r.degree < (h : WithBot ℕ) then b
    else
      let q := rPrev / r
      euclidStop h fuel r (rPrev - q * r) b (bPrev - q * b)

/-- Minimal annihilator of the scalar stream for one observer: `m_w = b` normalized. -/
noncomputable def observerPoly {h : ℕ} (A : Matrix (Fin h) (Fin h) (ZMod 2))
    (v w : Fin h → ZMod 2) : (ZMod 2)[X] :=
  normalize (euclidStop h (2 * h + 2) (X ^ (2 * h)) (seqPoly A v w) 0 1)

/-- Draw `k` observers. -/
def observers (h : ℕ) : ℕ → Prog (List (Fin h → ZMod 2))
  | 0 => pure []
  | k + 1 => do
    let w ← randVec h
    let ws ← observers h k
    pure (w :: ws)

open Classical in
/-- One capped Wiedemann attempt: uniform `v`, `k = bit(8h)` observers, LCM of the observer
annihilators, and if `X ∣ m`, the candidate `z = (m/X)(A) v` checked for `z ≠ 0`, `Az = 0`.
Returns the dependence (rows with `z_i = 1`) or `none`. Charged to the `dependence` row:
`k h (s_A + h) (n+1)^4` (lines 2081–2084). -/
noncomputable def wiedemann (n : ℕ) (M : SparseF2) : Prog (Option (List ℕ)) := do
  let k := Ledger.bitLength (8 * M.h)
  charge (.row (.other .dependence)) (k * M.h * (M.entries.length + M.h) * (n + 1) ^ 4)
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

/-! ## The epoch (§4 lines 404–496, §13 lines 1971–2107, 2147–2156) -/

/-- Fixed polynomial charge for one shape draw, one admission or one setup. -/
def polyCharge (a : ℕ) : ℕ := (bitLen a + 1) ^ 8

/-- Degenerate-range guards that fail the fast epoch (lines 173, 1930–1932): `d ≥ 3`,
`B < U < Y_{1,1}` and a nonempty first band. -/
noncomputable def guardsOK (a : ℕ) : Prop :=
  let sc := schedule a
  3 ≤ sc.d ∧ sc.eB < sc.eU ∧ sc.eU < Ledger.firstChild 1 sc.n sc.d ∧
    ∀ h : Fin Ledger.m, bandLower a h < bandUpper a h

/-- H.24 probe construction: proposals up to the cap until `t*` are accepted. -/
noncomputable def buildProbes (S : Stages) (a : ℕ) (F : FieldData) :
    ℕ → List Probe → Prog (Res (List Probe))
  | 0, acc => pure (if S.probeCount a ≤ acc.length then .ok acc else .fail)
  | k + 1, acc =>
    if S.probeCount a ≤ acc.length then pure (.ok acc)
    else Res.andThen (S.probeSample a F) fun o =>
      buildProbes S a F k (match o with | some p => p :: acc | none => acc)

/-- Tagged top requests for every harvested band prime of one admitted shape, then the row. -/
noncomputable def descend (S : Stages) (a : ℕ) (F : FieldData) (pub : ShapePublic) :
    List (Fin Ledger.m × ℕ) → List Tree → Prog (Res PublicRow)
  | [], ts => pure (match S.assembleRow a F pub ts with | some r => .ok r | none => .fail)
  | (h, p) :: rest, ts => Res.andThen (S.topRequest a F h p) fun t => descend S a F pub rest (t :: ts)

/-- Rows needed: `h = C + 1`. -/
def rowsNeeded (S : Stages) (a : ℕ) : ℕ := S.columnBound a + 1

/-- Capped shape attempts (`R_s`) until `C + 1` rows; each row keeps its own private root. -/
noncomputable def collectRows (S : Stages) (a : ℕ) (F : FieldData) :
    ℕ → List (PublicRow × ℕ) → Prog (Res (List (PublicRow × ℕ)))
  | 0, acc => pure (.ok acc)
  | k + 1, acc =>
    if rowsNeeded S a ≤ acc.length then pure (.ok acc)
    else do
      charge (.row (.other .shapeDraws)) (polyCharge a)
      match ← S.drawShape a F with
      | .split u => pure (.split u)
      | .fail => collectRows S a F k acc
      | .ok sh =>
        match ← screenAll S a sh.pub (List.finRange Ledger.m) with
        | none => collectRows S a F k acc
        | some ps => do
          charge (.row (.other .admissions)) (polyCharge a)
          match ← descend S a F sh.pub ps [] with
          | .split u => pure (.split u)
          | .fail => collectRows S a F k acc
          | .ok row => collectRows S a F k ((row, sh.root) :: acc)

/-- The private root of a dependence: product of the selected rows' private records mod `a`. -/
def privateRoot (a : ℕ) (rows : List (PublicRow × ℕ)) (dep : List ℕ) : ℕ :=
  (dep.map fun i => (rows.getD i (⟨[], 0⟩, 1)).2).prod % a

open Classical in
/-- One fast epoch on cofactor `a`. Returns a proposed divisor; the controller verifies it. -/
noncomputable def fastEpoch (S : Stages) (a : ℕ) : Prog (Option ℕ) := do
  charge (.sub .setup) (polyCharge a)
  if ¬ guardsOK a then return none
  let F0 ← S.rawField a
  let body : Prog (Res ℕ) :=
    Res.andThen (S.acceptField a F0) fun F =>
    Res.andThen (buildProbes S a F (S.probeCap a) []) fun probes =>
    Res.andThen (collectRows S a F (shapeCap S a) []) fun rows =>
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

/-- The fixed program: the controller of CostModel.lean driving the fine-grid epoch. -/
noncomputable def factorR09 (S : Stages) : EpochFamily := fastEpoch S

end Step2.Program
