import Definitions.Def_DetDLP_OpenAIAppendixD

open Polynomial DetDLP DetDLP.AppendixD4 DetDLP.ResidualScalarOracle
open OAI.Algorithms.SubexponentialSAT Computation

namespace ClosedLean

/-- Contract for a *fixed* output tape and machine. The caller supplies the schedule. -/
def MeetsBound (C c Bprec : ℕ) (S E : PrimitiveMachine)
    (oS : Fin S.tapeCount) (oE : Fin E.tapeCount)
    (A : PrimitiveMachine) (out : Fin A.tapeCount) (K : ℕ) : Prop :=
  ∀ (scale P l Told : ℕ) (desc : Bits) (G : Graph) (f : ℤ[X]) (hf : f.Monic)
    (T : Tensor G (B f l P)) (s : Schedule),
    2 ≤ scale → 1 ≤ Told → G.nE ≤ C*scale / 8^s.start → G.nV ≤ (scale+desc.length+1)^c →
    1 ≤ P → P ≤ (scale+1)^c → 1 ≤ l → l ≤ C*scale → RingOK f → f.natDegree ≤ (scale+1)^c →
    let n := scale + desc.length
    let inp := encodeBTNInstance desc G scale P l
    RunsWithin S oS inp (s.bits f) (polyBound c n) (polyBound c n) →
    (∀ v α, RunsWithin E oE (encodePortQuery desc v.val (List.ofFn α))
      (residue f l P hf (T v α)) Told ((n : ℝ)^c)) →
    (s.H < G.nE → G.maxDeg ≤ s.cap ∧ s.cap ≤ C*scale ∧ 0 < s.κ ∧
      2^s.κ ≤ (scale+2)^c ∧ (f.natDegree = s.κ ∨ f.natDegree = 1) ∧
      Active s (C*scale) P Bprec) →
    RunsWithin A out inp (residue f l P hf (BTNContract G T))
      (polyBound K n * Told * (2 : ℝ)^((K : ℝ)*exponent s scale)) (polyBound K n)

theorem closed_iff_uniform : Closed ↔ ∀ C c Bprec, 0 < C → 0 < c → 0 < Bprec →
    ∀ (S E : PrimitiveMachine) (oS : Fin S.tapeCount) (oE : Fin E.tapeCount),
    ∃ (A : PrimitiveMachine) (out : Fin A.tapeCount) (K : ℕ),
      MeetsBound C c Bprec S E oS oE A out K := Iff.rfl

#print axioms closed_iff_uniform
end ClosedLean
