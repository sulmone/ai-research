module

public import DLP.Algorithm.Outer
public import DLP.Algorithm.Packing
public import DLP.Algorithm.Preparation

@[expose] public section

namespace DLP.Algorithm

open Groundwork DLP.Net
set_option maxHeartbeats 1800000

/-- Polynomial field input, with normalized modulus and dense base and target coordinates. -/
abbrev FieldInputCode := FieldCode × List ℕ × List ℕ

structure FieldInputFacts (i : Input) (code : FieldInputCode) : Prop where
  characteristic : code.1.1 = i.p
  degree : code.1.2.length = i.f.natDegree
  root : (AdjoinRoot.root i.f) ^ code.1.2.length + evalCoeffs (AdjoinRoot.root i.f) code.1.2 = 0
  base : evalCoeffs (AdjoinRoot.root i.f) code.2.1 = i.a
  target : evalCoeffs (AdjoinRoot.root i.f) code.2.2 = i.h
  target_length : code.2.2.length ≤ i.f.natDegree
  target_coeff : ∀ a ∈ code.2.2, a < i.p

private theorem codeWidth_eq (i : Input) (code : FieldInputCode) (hc : FieldInputFacts i code) :
    codeWidth code.1 = i.width := by
  rw [codeWidth, ← clog_two_eq_size, fieldCardCode, hc.characteristic, hc.degree]
  rfl

section Format

variable {M : Type} [Enc M] [HasSize M] [Carried M]
  {E : MultiplierEvaluator M} {L : IntervalLayout M E}

/-- Certificates that requests use a common binary input and the field arithmetic
supplied by the frontend. The arithmetic checks and packed decoder are derived. -/
structure FieldFormat (L : IntervalLayout M E) where
  encode : Input → List Bool
  parse : List Bool → FieldInputCode
  request : List Bool × ℕ → List Bool
  parse_poly : PolyT parse
  request_poly : PolyT request
  input_length : ∃ c d : ℕ, ∀ i, (encode i).length ≤ c * (i.width + 1) ^ d
  field_facts : ∀ i, FieldInputFacts i (parse (encode i))
  request_valid : ∀ i, 2 ≤ i.width → i.h ≠ 0 → ∀ m ≤ i.limit, L.valid (request (encode i,m))
  request_agrees : ∀ i, 2 ≤ i.width → i.h ≠ 0 → ∀ m ≤ i.limit,
    let I := L.interval (request (encode i,m))
    let code := parse (encode i)
    I.b = i.width ∧ I.lower = 0 ∧ I.upper = m ∧ I.limit = i.limit ∧ I.field = code.1 ∧
      I.precision = codePrecision code.1 ∧ I.target = code.2.2 ∧
      I.inverse = inverseByPower code.1 code.2.1

namespace FieldFormat

variable (F : FieldFormat L)

def handleSmall (x : List Bool) : Option (Option ℕ) :=
  if (F.parse x).2.2.all (· == 0) then some none
  else if codeWidth (F.parse x).1 < 2 then some (some 0) else none

def decodePrefix (x : List Bool × ℕ × ℤ) : Bool :=
  let code := (F.parse x.1).1
  reducedNonzero code (codeRadix code) (codeDigits code) x.2.2

/-- The executable field preprocessing and decoder discharge the corresponding
parts of the outer machine's interface. -/
def toPrefixCodec : PrefixCodec L where
  encode := F.encode
  limit x := fieldCardCode (F.parse x).1 - 1
  direct := F.handleSmall
  request := F.request
  nonzero := F.decodePrefix
  limit_poly := by
    have := F.parse_poly
    fun_prop
  direct_poly := by
    have := F.parse_poly
    unfold handleSmall
    fun_prop
  request_poly := F.request_poly
  nonzero_poly := by
    have hcode : PolyT (fun x : List Bool × ℕ × ℤ => (F.parse x.1).1) := F.parse_poly.comp (by fun_prop) |>.fst
    unfold decodePrefix
    exact reducedNonzero_poly.comp (g := fun x : List Bool × ℕ × ℤ =>
      ((F.parse x.1).1, codeRadix (F.parse x.1).1, codeDigits (F.parse x.1).1, x.2.2)) (by fun_prop)
  limit_eq i := by
    have h := F.field_facts i
    rw [fieldCardCode, h.characteristic, h.degree]
    rfl
  direct_eq i := by
    let : Fact i.p.Prime := ⟨i.prime⟩
    let : Fact (Irreducible i.f) := ⟨i.irreducible⟩
    let code := F.parse (F.encode i)
    have h := F.field_facts i
    have hw := codeWidth_eq i code h
    have he : (code.2.2.all (· == 0)) = true ↔ i.h = 0 := by
      rw [List.all_eq_true, ← h.target, evalCoeffs_eq_zero_iff code.2.2 h.target_length h.target_coeff]
      simp
    unfold handleSmall
    change (if code.2.2.all (· == 0) then _ else if codeWidth code.1 < 2 then _ else _) = _
    rw [hw]
    by_cases hh : i.h = 0
    · simp [hh, he.mpr hh]
    · have hfalse : (code.2.2.all (· == 0)) = false := Bool.eq_false_iff.mpr (fun h => hh (he.mp h))
      simp [hh, hfalse]
  input_length := F.input_length
  request_valid := F.request_valid
  request_width i hb hh m hm := (F.request_agrees i hb hh m hm).1
  decode_eq i hb hh m hm := by
    let : Fact i.p.Prime := ⟨i.prime⟩
    let : Fact (Irreducible i.f) := ⟨i.irreducible⟩
    let code := F.parse (F.encode i)
    let I := L.interval (F.request (F.encode i,m))
    have h := F.field_facts i
    obtain ⟨hw, hlow, hup, hlim, hf, hs, ht, hi⟩ := F.request_agrees i hb hh m hm
    change I.b = i.width at hw
    change I.lower = 0 at hlow
    change I.upper = m at hup
    change I.limit = i.limit at hlim
    change I.field = code.1 at hf
    change I.precision = codePrecision code.1 at hs
    change I.target = code.2.2 at ht
    change I.inverse = inverseByPower code.1 code.2.1 at hi
    have hprec : I.precision = packS I.b (3 * I.b) I.coeffBudget := by
      rw [hs, codePrecision, codeWidth_eq i code h, hw]
      simp only [Interval.coeffBudget, hf, codeCoeffBudget]
    have hradix : codeRadix code.1 = 2 ^ I.precision := by rw [hs, codeRadix]
    have hdigit : codeDigits code.1 = List.replicate (I.degreeBudget+1) () := by
      rw [codeDigits, Interval.degreeBudget, hf, hw, codeWidth_eq i code h]
    have hNR := I.nonzero_packedValue (congrArg (fun F : FieldCode => F.1) hf |>.trans h.characteristic)
      (congrArg (fun F : FieldCode => F.2.length) hf |>.trans h.degree)
      (by rw [hf]; exact h.root) (by rw [hup, hlim]; exact hm) hlim (by rw [hlim, hw]; exact i.limit_lt)
      hprec i.a i.h (by rw [ht]; exact h.target)
      (by
        rw [hi, inverseByPower_correct _ _ h.characteristic h.degree h.root (by rw [h.base]; exact i.nonzero), h.base])
    change reducedNonzero code.1 (codeRadix code.1) (codeDigits code.1) I.packedValue = _
    rw [hradix, hdigit, ← hf, hNR, hlow, hup]

end FieldFormat
end Format
end DLP.Algorithm
