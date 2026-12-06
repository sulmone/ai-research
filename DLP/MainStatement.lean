module

public import DLP.Algorithm

@[expose] public section

/-! Theorem 1.1, with the layout and binary input interface explicit. -/

namespace DLP

open Groundwork Groundwork.Prog Turing DLP.Net DLP.Engine DLP.Algorithm

variable {M : Type} [Enc M] [HasSize M] [Carried M]
  {E : MultiplierEvaluator M} {L : IntervalLayout M E}

/-- One deterministic, finite-alphabet TM2 for the supplied frontend, with the
time bound uniform in the prime and extension degree. -/
theorem theorem_1_1_time (F : FieldFormat L) :
    ∃ (machine : TM2ComputableAux Bool Bool) (C : ℝ), 0 < C ∧
      (∀ k, Finite (machine.tm.Γ k)) ∧
      ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
        (a h : AdjoinRoot f) (ha : a ≠ 0),
        letI : Fact p.Prime := ⟨hp⟩
        letI : Fact (Irreducible f) := ⟨hf⟩
        let x := F.encode ⟨p, hp, f, hf, a, h, ha⟩
        let b := Nat.clog 2 (p ^ f.natDegree)
        ∃ t : ℕ,
          Nonempty (TM2OutputsInTime machine.tm (x.map machine.inputAlphabet.invFun)
            (some ((PrefixCodec.answerBits (DLP.dlp ha h)).map machine.outputAlphabet.invFun)) t) ∧
          (2 ≤ b → (t : ℝ) ≤ (2 : ℝ) ^ (C * ((b : ℝ) / Real.sqrt (Real.logb 2 b)))) := by
  obtain ⟨N, C, hC, hfinite, h⟩ := time_tm2 F.toPrefixCodec
  exact ⟨N, C, hC, hfinite, fun p hp f hf a y ha => h ⟨p, hp, f, hf, a, y, ha⟩⟩

/-- The same deterministic machine realizes the time and total stack-cell
bounds under the polynomial-space clique and host premises. -/
theorem theorem_1_1_time_space (F : FieldFormat L)
    {x₀ C₀ : ℕ} {solver : CliqueMachine} {room : ℕ → ℕ → ℕ → ℕ}
    (hsolver : CliqueSolver solver x₀ C₀ room)
    (hroom : PolynomialCliqueRoom x₀ room) (host : SpaceHost) :
    ∃ (machine : TM2ComputableAux Bool Bool) (C : ℝ) (c d : ℕ), 0 < C ∧
      (∀ k, Finite (machine.tm.Γ k)) ∧
      ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
        (a h : AdjoinRoot f) (ha : a ≠ 0),
        letI : Fact p.Prime := ⟨hp⟩
        letI : Fact (Irreducible f) := ⟨hf⟩
        let x := F.encode ⟨p, hp, f, hf, a, h, ha⟩
        let b := Nat.clog 2 (p ^ f.natDegree)
        FitsCells machine x (c * b ^ d) ∧
        ∃ t : ℕ,
          Nonempty (TM2OutputsInTime machine.tm (x.map machine.inputAlphabet.invFun)
            (some ((PrefixCodec.answerBits (DLP.dlp ha h)).map machine.outputAlphabet.invFun)) t) ∧
          (2 ≤ b → (t : ℝ) ≤ (2 : ℝ) ^ (C * ((b : ℝ) / Real.sqrt (Real.logb 2 b)))) := by
  obtain ⟨N, C, c, d, hC, hfinite, h⟩ := time_space_tm2 F.toPrefixCodec hsolver hroom host
  exact ⟨N, C, c, d, hC, hfinite, fun p hp f hf a y ha => h ⟨p, hp, f, hf, a, y, ha⟩⟩

end DLP
