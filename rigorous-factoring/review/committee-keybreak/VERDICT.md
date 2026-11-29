# KeyBreak L_N[1/3, 2.97] under Dirichlet GRH — final committee verdict (the coordinating session, 2026-11-28 01:37 clock)
**ESTABLISHED WITH ERRATA (G.3, G.6, H.2), 3/3 seats (round 2), for each fixed input, expected bit cost, under Dirichlet GRH.**
Paper-level audit of the manuscript (next/factoring/F3/src-manuscript/sjtu.pdf); not refereed; not Lean.
- Earlier: G.10 holds (4/4, g10/VERDICT.md); G.13 margins exact (keybreak-rest); G.3 erratum (add "admissible").
- keybreak-rest2: G.6 (erratum: point mass h/T; last equality of (G.27) is an upper bound), G.11, G.12, G.1+(B.19), H.1–H.9
  (H.2 erratum: nonempty box); per-epoch success ≥ 1/512; cost max 62/25+√(76313/322500) = 2.966445739…, margin 0.003554.
- Round 1 gaps closed by kb-h3 and round 2: H.3 proved under RH (Fable withdrew); H.6/H.7 use Lagarias–Odlyzko Thm 1.3,
  which is unconditional, with Stark Lemma 8 for β0 (Carbon withdrew: it had confused LO Thm 1.1 with 1.3).
- Source checks by the host: Younis arXiv:2409.05761v1 Thm 1.3 (pp. 3–4) read directly: RH; uniform for x^θ ≤ h ≤ x,
  (log x)^K ≤ y ≤ 2x; error O(min{1/u + h log(u+1)/(x log y), log(u+1)/log y}). LO Thm 1.3 unconditional (kb-h3, Astra, Fable;
  independently the outside reviewer's INDEPENDENT.md).
- Open: schedule constants (e_B, a_A, a_den, k_0) checked for arithmetic, not each against the PDF (Fable caveat 2);
  the first valid input threshold and practical running time are undetermined; Dirichlet GRH stays a hypothesis.
