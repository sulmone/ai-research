I write as the referee, giving a verdict on each of the five points, then the panel-level verdict. "Lines" below refer to the attached extracts.

## (1) Anthropic transfer — SOUND (time); GAP (space)

What the reduction needs is a *closed* integer tensor-network contraction $Z=\sum_x\prod_v T_v(x|_{\delta(v)})$ (filter-audit §1–2, d1-verification "printed statement"). Anthropic's engine computes exactly this: Theorem A's $(K_\ell,\lambda)$-clique value is the network value (Lemma 1/Lemma 8 construction; §2.1 lists these as closed-tensor/#CSP contractions). So it counts the right object, and it handles integer weights of magnitude $<2^{B}$ ($B=O(b^2)$ here).

Rate: with Theorem B's pieces $\rho=1/\sqrt2$, $\alpha'=\log(1/\rho)=\tfrac12$, so $e_\ell=\Theta((\log K_\ell)^{-1/2})$ (Thm A(a); last line of theoremAB). With $K\le N^{1/40}$, $g=3K^8$ the log-cost decomposition (Lemma 8(i); rebuild-PROOF "Anthropic's engine") is
$O(g\log K+e_\ell K^2L+K^2\log(K(L+B'))+2gP/K+\dots)$.
Checking each charge: $K^2L=O(N)$ so $e_\ell K^2L=O(N/\sqrt{\log N})$ (main term, matches); grouping $g\log K=O(N^{1/5}\log N)$; query-enumeration $2gP/K=O(N^{1-1/400})=o(N/\sqrt{\log N})$ (since $N^{1/400}\gg\sqrt{\log N}$); the multiplier is charged as $\tau=\mathrm{poly}(b)$ per entry, multiplicatively (Lemma 8 is multiplicative in table-query cost). $gD=O(N^{19/20})<N$ with $D=O(b^{3/4})$, so $gP=O(N)$. Every cost is charged; time transfer is **sound** as a paper argument.

Space: Theorem B's partition tables need $2^{O(w)}$ cells. The chunk-and-stream fix (SPACE.md; d1-verification extra step, $t=\lceil\log_2(s+2)\rceil$) is new, delicate (the $F=(Q/t+g^4)\log(2t)$ additive per level, summed over depth $O(\log\log s)$, must stay $o(N/\sqrt{\log N})$) and **unreplayed** — GAP, not fatal.

## (2) Mazor–Pass transfer — SOUND at the weaker rate; explicit rate IS justified

The reduction (rebuild-PROOF "Elementary GIR"; d1-verification MP section) does *not* feed the multiplier to Theorem 6 (its degree $O(b^{3/4})$ violates the degree-3 hypothesis). It uses GIR readers only for the $E$ two-bit endpoint equalities (reader-degree 2, entry-degree 1 — admissible), carrying vertex tensors as the weight $\chi$ and forcing all ports of a vertex to one address so $\chi$ factors per cluster per coordinate — exactly Remark 4/Eq. (5) and Claim 2. This is legitimate.

The explicit rate is **not** taken from the fixed-$\epsilon$ Theorem 1; it is **Remark 9**, which states $\delta=C\log\log N/\sqrt{\log N},\ g=\lceil1/\delta\rceil\Rightarrow 2^{O(N(\log\log N)^2/\sqrt{\log N})}$ "with an explicit accounting of construction overhead." The §4.6 budget $2^{2\delta N+3\delta\log(e/\delta)N+N/g}$ instantiates to this rate. The one real subtlety: MP prove Theorem 6 with $u,K=g^u$ *constant*; here $\delta\to0$, so $u,K$ grow and the "$O(1)$" rounding/capacity terms (dummy vertices, $O(H^4+H^2L_R)$) must be re-bounded. rebuild-PROOF steps 1–4 do this, and $\log K=O(\delta^{-2}\log^2(1/\delta))=O(\log N/C^2)$, so a large $C$ gives $K\le N^{1/100}$ and capacity $O(N)$. That derivation is correct. Result $2^{O(b(\log\log b)^2/\sqrt{\log b})}$, justified from the proof. MINOR: the capacity re-accounting and the $(N!)^u$-denominator streaming (space) are new.

## (3) Lemma 2.3 — unconditional, no D.1

Lemma 2.3 is a self-contained Schönhage–Strassen BTN gadget: its proof (verbatim in the file) uses only the Fermat ring $\mathbb Z/(2^J+1)$, root-of-unity cancellation, canonical residues and carry telescoping; it yields $<1100(d+1)$ edges, degree $<136(d+1)^{3/4}$, parsimonious (unique internal assignment), poly local evaluation. **It invokes no contraction engine, no D.1, no ETH refutation.** The abstract's "assuming OpenAI's construction" and Proposition 2.6/Theorem 3.1's "Assume Theorem 2.2" attach to the *contraction* step (Theorem 2.2 ≡ D.1), used elsewhere — not to the gadget. No problem.

## (4) Elliptic curves — NOT improved; different machinery, still D.1-bound

The whole F_p^× route rests on the Wells–Meletiou geometric-sum kernel $\sum_j(ha^{-i})^j=n\cdot\mathbf 1[a^i=h]$ (filter-audit §7), which exists only because $\mathbb F_p^\times$ is cyclic with a single multiplier gadget giving one $\Theta(b)$-edge closed network per query. There is no analogous single-network bilinear identity for $E(\mathbb F_p)$. The curve case in 2026/3020 instead uses Stage I dense factor bases (Schoof, affine-interval sumsets, conditional-expectation) + Stage II terminal-preserving contraction + Theorem 2.2 (=D.1), with the degree-sensitive estimate $O(\beta/\sqrt{\log m})=O(b/\sqrt{\log\log b})$ (§1.3/§5). The filter-audit itself concludes (§8): "specific to explicitly represented prime-field elements… yields no analogous elliptic-curve bound." So the transfer is **F_p^×-only**; the EC bound remains conditional on D.1. (Note the F_p^× transfer is in fact sharper, $2^{O(b/\sqrt{\log b})}$, than 2026/3020's $2^{O(b/\sqrt{\log\log b})}$.)

## (5) Verdict

**UNCONDITIONAL-VIA-ANTHROPIC** for F_p^× subgroup membership + least discrete log at time $2^{O(b/\sqrt{\log b})}$, conditional only on correctness of Anthropic's published Theorem A/B (ρ=1/√2). Mazor–Pass gives an independent fallback at $2^{O(b(\log\log b)^2/\sqrt{\log b})}$.

- **GAP (space):** polynomial workspace is a *new, unreplayed* argument in both routes (chunk-streaming / Lagrange-interpolation), not in either published refutation. Until checked, call the time bound unconditional but the poly-*space* claim conditional on this audit's own argument.
- **MINOR:** no Lean replay of the DLP composition; Anthropic's ρ=1/√2 pieces (Appendix B) are asserted, not independently re-derived here — but that is inside "correctness of the published refutation," hence allowed.
- **No FATAL.** Lemma 2.3 and the bilinear kernel are unconditional; D.1 is genuinely eliminable for the field case.

Bottom line: the F_p^× result survives without D.1; the EC result does not.

## Next steps
1. **Stress-test the Anthropic polynomial-space recurrence.** Payoff: upgrade the space GAP to a clean claim. First milestone: verify numerically that $(j+1)R=o(s/\sqrt{\log s})$ and $\rho+3\zeta_i<1$ hold with the chunk length $t=\lceil\log_2(s+2)\rceil$ for $s$ up to the regime where $K_\ell$ first exceeds $s^{1/100}$ (extend check_space.py beyond weight-5).
2. **Formalize the clique→filter composition in Lean against Anthropic's exported Theorem A(b).** Payoff: removes the MINOR and makes the F_p^× bound machine-checked independent of OpenAI. First milestone: a Lean statement that the bin-grouping network value equals $Z(I)$, type-checking against the published `(K,λ)`-clique interface.
3. **Probe whether any group with a usable character-sum kernel (e.g. $\mathbb F_{p^k}^\times$, class groups) admits the same single-network reduction.** Payoff: could extend the D.1-free result beyond prime fields and clarify why EC resists. First milestone: decide whether an $O(b)$-edge closed network computing $\mathbf 1[a^i=h]$ exists for $\mathbb F_{p^2}^\times$.