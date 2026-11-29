**(1) Do the changes address findings 2–4?**
Partly. They fix scoping and disclosure, not verification.
- **Premise list:** Theorem 1.1 now names every equation it uses, and the abstract and §9 match.
- **§6.4 accumulator:** the bit-growth argument is now coherent.
- **Theorem 1.2:** it now states exactly what it takes from Remark 4.
- **Still open:** the rate still rests on Theorem B's ρ = 1/√2, exact division still rests on Eqs. (34) and (53)–(55), and the full §6 composition remains a paper proof. I have not seen [2], [6] or [10], so I cannot check any of it. No edit can close that, and the paper says so.

**(2) Is anything still inaccurate or overclaimed?**
- **§1.4, Davis:** the paper cites a theorem named `sqrtLogLog_factoring` for a √log rate, "without D.1", with no premise stated. No unconditional deterministic 2^{o(b)} factoring was known as of my training data, so this must be conditional on something. State the premise and confirm the rate; the membership concession depends on it.
- **Status paragraph:** "several independent proofs" should read "claimed proofs".
- **"Only premise":** §§5–6 also use Definitions 2, 3 and 7(b) of [2].
- **"Improves" Liu–Zhang–Ren:** the comparison is across different premises; say so in the abstract.
- **Randomized methods:** there is still no sentence saying that heuristic NFS (L_p[1/3]) is far faster.
- **My report:**
  - It called the cited preprints "fictional" and "fabricated". I had no basis for that: they post-date my training data, and I can neither confirm nor deny them. Correct or annotate this if the report is released.
  - §11 lists Fable 5.2 as a committee seat, so my report is not an independent outside review.
  - I verified only §§2–3 and the exponent arithmetic. Do not cite the report as verifying any engine or the D.1 route.

**(3) Verdict: OK-TO-PUBLISH**, as an openly labelled, conditional, unrefereed preprint, provided the Davis premise and rate are fixed and the caveats on my report are attached. This is not a certification of Theorems 1.1–1.3.