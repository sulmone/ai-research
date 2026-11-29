# Adversarial review: is KeyBreak's GRH factoring bound L_N[1/3, 2.97] now established end to end?
Attached: our AI auditor's report (RESULT.md) and its finite checks (checks.py). Earlier rounds accepted G.10 (4/4 seats),
established G.13 with explicit margins, and found erratum G.3 (add "admissible"). This report covers the rest: G.6, G.11,
G.12, G.1 + (B.19), and Appendix H (H.1–H.9), and concludes that under Dirichlet GRH the repaired argument gives expected
bit cost L_N[1/3, 2.97] for each fixed input, with per-epoch success ≥ 1/512 and per-epoch cost coefficient < 2.967.
Task, adversarially, under 800 words: (1) Is any step that the report marks ESTABLISHED actually only plausible? Name
the weakest one and say what proof is missing. (2) Are the errata in G.6 and H.2 correctly diagnosed and harmless?
(3) Check the cost table: is 2.967 the true maximum, are the coefficients right, and does the composition of epochs
give the stated expected cost (independence across fresh epochs, early factor exits)? (4) Which CITED-STANDARD inputs
(large sieve, Younis, Lenstra–Pila–Pomerance, Stark, Chebotarev) are used beyond their stated hypotheses, if any?
(5) Is "for each fixed input" weaker than the paper's claim, and does it matter? Verdict per item: AGREE / DISAGREE
(why), and an overall verdict: ESTABLISHED / ESTABLISHED WITH ERRATA / GAP (where).
