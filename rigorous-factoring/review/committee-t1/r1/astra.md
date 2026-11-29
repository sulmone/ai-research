**ESTABLISHED** under Dirichlet GRH (including RH) and corrected KeyBreak. With the specified \(\epsilon=\delta=\eta=10^{-4}\), the fixed-input expected bit-cost coefficient is at most
\[
c=\frac{79700976721}{32099715000}=2.482918515662834\ldots .
\]
The strict bound is safe for this choice. It does not extend to every admissible positive slack.

**1. Reused lemmas and hypotheses.** All hypotheses needed for the transfer hold at the new parameters. Two numerical estimates from KeyBreak need replacement.

- **Two-width Lemma 1, rational counts.** The 512 bands are disjoint and separated from their assigned denominators and children. The own-parent gaps \(2v-u\) are \(0.010\) and \(0.002\) at the two top widths. At internal level one the gap is \(0.000122\). Throughout the suffix, \(V_i^2/Y_i\ge B^{5/3}\), which pays for the inverse rational density and mesh loss. The admissible-root failure estimate and its matching population second moment therefore apply.
- **Two-width Lemma 2, ellipse cover, and corrected G.6–G.10.** The comparison uses the actual box density and each coordinate’s separate period. KeyBreak’s old clamp-gap constant and its \(d^2m_b/25\) period-error saving do not transfer verbatim. The new clamp gap is \((160/140609+o(1))t\). Writing \(L=d^2m_b\) and \(E=e_i-e_B\), the log-base-two period error is at most \(-[6849495/817036976]L-(153/640)dE+o(L+dE)\), uniformly to the clamp. The original point and joint density floors survive with respective minimum margins \(371/75000\) and \(135770089/64199430000\) in \(\Lambda\) units. Even the normalized complete-cell mean clears its required exponent by \(649/111300\) in \(\Lambda_d\) units.
- **Two-width Lemma 3 and field transfer.** Both top widths use one field law, including the same Gaussian scale, and identical internal boxes, means and child lists. Their internal bad indicators agree pointwise. Comparing the two root-weight profiles costs only \(D^{O(1)}\), which the propagation bound absorbs before the union over cells.
- **Private and public routines.** The positive band masses satisfy \(\sum_a\alpha_a z_a=1\), and the central tuple cells fit their bands. These verify the two-width supply hypotheses. The base paper’s partial-harvest lemma applies on nonsmooth coordinates. Its reciprocal divisor cover and finite-counting lemma apply because first-band square-class balance holds and admissions are bounded from the start of each fresh block. Irreducibility modulo two, E.17 integrality and the retained-height bound supply the integral-root lemma’s hypotheses. Separate private records preserve E.5 at extraction.

**2. Costs and margins.** I found no uncharged leading cost. Raw, algebraic and child-launch caps charge failed searches. Only retained occurrences incur dense arithmetic. The proof mesh is never enumerated. The moving suffix need not save a fixed power of \(M\) in every estimate. Its rational error saves \(\exp(-\Omega(\Lambda_d))\), and its separate-period error saves \(2^{-\Omega(L+dE)}\). Both dominate their respective losses, including the \(jD^{O(j)}\) propagation factor where it occurs.

**3. Independent recomputation.** I ranked the supplement’s request types, which group levels \(i\ge2\) into one suffix row. Substituting \(r=51/430\), \(x_2=.061r\), \(x_3=.061r^2\), \(v_1=.501(.061)\) and \(v_2=.51x_2\) into \(b+\epsilon+\delta+\kappa v/(3x)+s_R/(3\kappa b)\) gives these three largest charges.

| Raw-search row | Exact coefficient | Decimal |
|---|---:|---:|
| Suffix, attained at level two | \(79700976721/32099715000\) | 2.482918515663 |
| Internal level one | \(314346552137/126905850000\) | 2.477006001985 |
| High top | \(393310729601/159378817500\) | 2.467772918449 |

The next charge is high-top algebraic recognition at \(2.457593581287\). The largest private charge is \(2.437199241618\), at band 512.

**4. Slack qualification.** The binding row requires
\[
\epsilon+\delta<\frac{9035567}{32099715000}
=0.000281484337166\ldots
\]
to stay strictly below \(2.483\). The specified sum \(0.0002\) leaves \(0.000081484337166\ldots\), enough to absorb the asymptotic \(o(1)\) eventually. For example, \(\epsilon=\delta=0.00015\) already puts that row above \(2.483\), even with \(\eta=10^{-4}\). The warranted wording is **“below \(2.483\) at the stated fixed slacks.”**