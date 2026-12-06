/- SPDX-License-Identifier: Apache-2.0 -/
module

public import DLP.UnconditionalMain
public import DLP.Space.PolyHalfPieces

@[expose] public section

namespace DLP

open Turing DLP.Algorithm DLP.Engine

/-- One finite-alphabet machine computes the discrete logarithm on every promised
finite-field input in the stated time and total stack space. -/
theorem unconditional_theorem_1_1_time_space :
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
          (2 ≤ b → (t : ℝ) ≤ (2 : ℝ) ^ (C * ((b : ℝ) / Real.sqrt (Real.logb 2 b)))) :=
  unconditional_theorem_1_1_time_space_of_halfPieces Space.polynomialHalfPieces

end DLP
