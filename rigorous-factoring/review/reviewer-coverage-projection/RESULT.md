# What the old-field column count tests

Independent check, 29 November 2026. This is a diagnostic for the factoring committee. It does not change the DLP time bound.

Fix the setup before taking probabilities. Let V be the actual binary registry, let π project onto the chosen old-field coordinates, put d = rank π, and let W be the span of the m public draws. Write Z for the number of these draws with nonzero projection. For any fixed subspace H of the dual of dimension h, and any integer z with d−z>h, the following inequality holds:

    E |W⊥ outside H| ≥ Pr(Z≤z) (2^(d−z) − 2^h).

Indeed, on the indicated event the projected row span has rank at most z. Its annihilator in the dual of the projected space pulls back injectively to W⊥, with dimension at least d−z. At most 2^h of its elements lie in H. The annihilating tests may vary with the sample. For independent identically distributed draws the expectation on the left equals the sum in Proposition 7. For independent stratified draws use the product of their individual zero-test probabilities. For a two-stage pool and draw procedure specify which randomness remains after conditioning before using either formula.

In particular, if the event has probability at least one half and d−z≥h+1 with h≥0, the sum exceeds 1/4. This rules out the Proposition 7 premise on that setup, irrespective of the private-row distribution. One need not show that any fixed functional has zero hit probability. A uniform public draw from the three nonzero vectors in two binary dimensions with m=1 illustrates the difference: each nonzero test has hit probability 2/3, yet every sample leaves one nonzero test unhit.

Application still requires a *lower* bound on the dimension of the projected registry actually used, and an upper bound on Z for public rows in that same sampling experiment. A norm cutoff alone gives neither a uniform lower estimate for the number of retained independent columns in these growing fields nor the upper estimate on the number of public draws that hit them. If only u distinct old-field records are present in a pool from which rows are resampled, the proof uses rank ≤u directly, irrespective of resampling multiplicities.

Carbon's full-packet response, section (d).3, proposes these checks at old-field cutoff .84432 and private-row exponent .80. Frozen supplement r23, lines 5921–5929 and 6017ff., gives a count of records and defines the projected pool. The small record count and the dimension lower bound play different roles. Neither this test nor failure of Proposition 7 refutes the distinct, private-law-dependent comparison (38). For example private rows confined to the public support create no problem from columns untouched by both laws. A random-private-field variant requires its own registry, public law, and column counts. No verdict on either full factoring route follows from the toy control.
