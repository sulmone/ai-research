module

public import DLP.Algorithm.Network
public import DLP.Net.Multiplier.Layout

@[expose] public section

namespace DLP.Algorithm

open Groundwork DLP.Net DLP.Net.NetGraph

/-- Ordered incident edge IDs, end vertices, and the external edge IDs. -/
abbrev MultiplierGraphCode := List (List ℕ) × List (ℕ × ℕ) × List ℕ

def graphCode {w : ℕ} (P : ParsimoniousMultiplier w) : MultiplierGraphCode :=
  (List.ofFn fun v => (P.G.ports v).map Fin.val,
    List.ofFn fun e => ((P.G.endpoints e).1.val, (P.G.endpoints e).2.val),
    List.ofFn fun i => (P.ext i).val)

/-- The multiplier supplies both its semantics and the uniform encoded data that
the layout compiler can read. -/
structure MultiplierFamily (M : Type) [Enc M] where
  multiplier : (w : ℕ) → ParsimoniousMultiplier w
  evaluator : MultiplierEvaluator M
  describe : List Unit → M × MultiplierGraphCode
  describe_poly : PolyT describe
  describe_eq : ∀ w, (describe w).2 = graphCode (multiplier w.length)
  evaluator_eq : ∀ w, evaluator.Realizes (describe w).1 (multiplier w.length)

/-- The corrected, compiled M6 LZR family plugs into the abstract interface. -/
def lzrFamily : MultiplierFamily (List Unit) where
  multiplier := lzrMultiplier
  evaluator := lzrEvaluator
  describe w := (w, lzrGraphCode w)
  describe_poly := (PolyT.id').prodMk lzrGraphCode_poly
  describe_eq w := lzrGraphCode_eq w
  evaluator_eq w := by
    have hw : List.replicate w.length () = w := by
      induction w with
      | nil => rfl
      | cons a w ih => cases a; simp [List.replicate_succ, ih]
    have h := lzrEvaluator_realizes w.length
    rw [hw] at h
    exact h

open MultiplierFamily in
/-- The multiplier enters only through its corrected width-two interface. -/
def Interval.fromMultiplier {M : Type} [Enc M] (A : MultiplierFamily M)
    (b lower upper limit : ℕ) (field : FieldCode) (precision : ℕ) (target inverse : List ℕ) :
    Interval M where
  b := b
  multiplier := A.multiplier (2*b)
  parameter := (A.describe (List.replicate (2*b) ())).1
  lower := lower
  upper := upper
  limit := limit
  field := field
  precision := precision
  target := target
  inverse := inverse

theorem Interval.fromMultiplier_valid {M : Type} [Enc M] (A : MultiplierFamily M)
    (b lower upper limit : ℕ) (field : FieldCode) (precision : ℕ) (target inverse : List ℕ)
    (hb : 2 ≤ b) (hu : upper ≤ 2^b) (hl : limit ≤ 2^b) (hp : 1 < field.1)
    (hn : 0 < field.2.length) (hR : field.1 ≤ 2^precision) :
    (fromMultiplier A b lower upper limit field precision target inverse).Valid A.evaluator := by
  refine ⟨hb, hu, hl, hp, hn, hR, ?_⟩
  let q := List.replicate (2*b) ()
  have he (k : ℕ) (hk : q.length = k) :
      A.evaluator.Realizes (A.describe q).1 (A.multiplier k) :=
    hk ▸ A.evaluator_eq q
  exact he (2*b) List.length_replicate

def lzrInterval (b lower upper limit : ℕ) (F : FieldCode) (s : ℕ) (h aInv : List ℕ) :
    Interval (List Unit) :=
  Interval.fromMultiplier lzrFamily b lower upper limit F s h aInv

def lzrOrder (b lower upper limit : ℕ) (F : FieldCode) (s : ℕ) (h aInv : List ℕ) :
    (lzrInterval b lower upper limit F s h aInv).graph.PortOrdering :=
  assemblePortOrdering (lzrMultiplier (2*b)) lower upper limit
    (packedOn F (2^s) h) (packedOn F (2^s) aInv)

theorem lzr_describe_eq (b lower upper limit : ℕ) (F : FieldCode) (s : ℕ) (h aInv : List ℕ)
    (g : ℕ) (hg : 0 < g) :
    (lzrInterval b lower upper limit F s h aInv).describe
      (lzrOrder b lower upper limit F s h aInv) g hg =
      lzrContext b hg lower upper limit F (2^s) s h aInv := rfl

end DLP.Algorithm
