-- Adapted for DLP M6. See LICENSE for the Apache-2.0 terms.
-- Prove2me | Definitions.Def_DetDLP_W4_M5EvalSpec
-- name    : DetDLP_W4_M5EvalSpec
-- status  : Definition
-- author  : @Bingsheng
-- created : 2026-11-24T01:19:11.718096+00:00
-- url     : https://prove2.me/theorems/e53bd222-7b24-4b8b-b885-da4c5f0c668b
-- title:
--   Correctness of the clamped multiplication tensor evaluator
-- statement:
--   Proves that decoding legal framed port queries and evaluating with a quadratic width clamp gives precisely the requested tensor entry.
-- source:
--   S. Liu, B. Zhang, and K. Ren, "A Deterministic Subexponential-time Algorithm for the Discrete Logarithm Problem", Zhejiang University Preprint, 23 November 2026, Section 2.3, Lemma 2.3 (pp. 8–9)
module

public import DLP.Net.Multiplier.PortTensor

@[expose] public section

set_option autoImplicit false

namespace DetDLP.w4_M5Evaluator
open w4_M5PortTensor w4_M5GraphBounds

def evalAt (d v : ℕ) (a : List Bool) : Bool :=
  if hd : 1 ≤ d then
    if hv : v < vertexCount d then
      let q : Fin (vertexCount d) := ⟨v,hv⟩
      tensor hd q (fun i => a[i.val]?.getD false)
    else false
  else false

theorem evalAt_ofFn {d : ℕ} (hd : 1 ≤ d) (v : Fin (graph d hd).nV) (a : Fin ((graph d hd).deg v) → Bool) :
    evalAt d v.val (List.ofFn a) = tensor hd v a := by
  have hv : v.val < vertexCount d := v.isLt
  unfold evalAt; rw [dite_eq_left hd, dite_eq_left hv]
  apply congrArg (tensor hd v)
  funext i
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),Option.getD_some,List.getElem_ofFn]
  rfl


end DetDLP.w4_M5Evaluator
