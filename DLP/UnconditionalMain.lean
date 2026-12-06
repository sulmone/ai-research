/- SPDX-License-Identifier: Apache-2.0 -/
module

public import DLP.Frontend
public import DLP.MainStatement
public import DLP.Space.HostSpace
public import DLP.Space.CliqueRoom

@[expose] public section

namespace DLP
open Turing DLP.Algorithm DLP.Engine

/-- A single finite-alphabet machine solves every encoded instance within the
uniform time bound. -/
theorem unconditional_theorem_1_1_time :
    ∃ (machine : TM2ComputableAux Bool Bool) (C : ℝ), 0 < C ∧
      (∀ k, Finite (machine.tm.Γ k)) ∧
      ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
        (a h : AdjoinRoot f) (ha : a ≠ 0),
        letI : Fact p.Prime := ⟨hp⟩
        letI : Fact (Irreducible f) := ⟨hf⟩
        let x := Frontend.encode ⟨p, hp, f, hf, a, h, ha⟩
        let b := Nat.clog 2 (p ^ f.natDegree)
        ∃ t : ℕ,
          Nonempty (TM2OutputsInTime machine.tm (x.map machine.inputAlphabet.invFun)
            (some ((PrefixCodec.answerBits (DLP.dlp ha h)).map machine.outputAlphabet.invFun)) t) ∧
          (2 ≤ b → (t : ℝ) ≤ (2 : ℝ) ^ (C * ((b : ℝ) / Real.sqrt (Real.logb 2 b)))) :=
  theorem_1_1_time Frontend.fieldFormat

/-- The simultaneous time and total-stack bounds, given the polynomial-room
evaluator for Appendix B half pieces. -/
theorem unconditional_theorem_1_1_time_space_of_halfPieces (pieces : Space.PolynomialHalfPieces) :
    ∃ (machine : TM2ComputableAux Bool Bool) (C : ℝ) (c d : ℕ), 0 < C ∧
      (∀ k, Finite (machine.tm.Γ k)) ∧
      ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
        (a h : AdjoinRoot f) (ha : a ≠ 0),
        letI : Fact p.Prime := ⟨hp⟩
        letI : Fact (Irreducible f) := ⟨hf⟩
        let x := Frontend.encode ⟨p, hp, f, hf, a, h, ha⟩
        let b := Nat.clog 2 (p ^ f.natDegree)
        FitsCells machine x (c * b ^ d) ∧
        ∃ t : ℕ,
          Nonempty (TM2OutputsInTime machine.tm (x.map machine.inputAlphabet.invFun)
            (some ((PrefixCodec.answerBits (DLP.dlp ha h)).map machine.outputAlphabet.invFun)) t) ∧
          (2 ≤ b → (t : ℝ) ≤ (2 : ℝ) ^ (C * ((b : ℝ) / Real.sqrt (Real.logb 2 b)))) := by
  obtain ⟨_, _, _, _, solver, room⟩ := Space.exists_poly_room_cliqueSolver_of_pieces pieces
  exact theorem_1_1_time_space Frontend.fieldFormat solver room Space.spaceHost

end DLP
