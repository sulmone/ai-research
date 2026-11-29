## Fable — Round 2

**Is my H.3 objection answered? Substantially yes, with two caveats.**

The four sub-objections are addressed:

- *Three dyadic scales + h = x.* With θ = 7/10 fixed, I confirm the range conditions hold at X_j = x_p/2^j (j=0,1,2): H_j/X_j^{7/10} = e^{P/10+O(1)}→∞, and the y-range (log X_j)^K ≤ w_p ≤ 2X_j holds since √(Pl)/(Kl)→∞ and t_p = o(P). The saddle gives E_j = O(l/t_p) = o(1), α_j = 1+o(1). The endpoint h = X_j is used only to compare *adjacent global densities* (ratio 1+o(1)), a weak use; and the error term's `min{·,E}` caps the relative error at O(E)=o(1) even at h = x. The dyadic subtraction S_1−S_2 = (1/4+o(1))h_p r_p for v_2 = 1 is a correct bijective argument (z↦z/2). **Answered.**
- *LPP exceptions.* Smooth orders number (1/4)p^{3/2−o(1)} ≫ p, so ≤ p exceptions give fractional loss O(p^{−1/2}/r_p) = o(1). The fibre average p^{9/2} is exactly p^6/p^{3/2}, so the "constant fraction of average" bound is the right shape. **Answered.**
- *Independence of the eight residues.* The CRT lift count gives Pr(P,Q | in range)=p^{−8}q^{−8}, i.e. exact joint uniformity/independence at two primes (and uniformity mod p even if p²|a). **Answered.**
- *Margin and coefficients.* See below.

**Caveat 1 (Younis statement).** I cannot fully certify from memory the precise error term `min{u^{-1}+(h/x)E, E}` and uniformity *up to h = x* in Younis Thm 1.3. The quoted form is plausible and internally consistent. Even if h = x were formally excluded, the endpoint is only used for a density ratio, which survives with any h = cx, c<1 — so this is not load-bearing.

**LO Thm 1.3 quote (checked against my knowledge): correct.** Thm 1.1 is the GRH-for-ζ_L bound c₁{c√z log(d_L z^{n_L})+log d_L}; Thm 1.3 is the **unconditional** version with exceptional term c·Li(z^{β₀}) + c₃z·exp(−c₄√(log z/n_L)), valid for log z ≥ 10 n_L(log d_L)². Carbon's round-1 attribution of GRH to 1.3 was the 1.1/1.3 confusion; the follow-up reads both correctly. **Carbon's H.6 objection is withdrawn, correctly.**

**Stark / exceptional-zero at the actual x, n_L=2d, d_L: sound.** The no-quadratic-subfield argument is valid (γ = b²r would force a square class, contradiction; K odd-degree has none). Hence any LO β₀ obeys 1−β₀ ≥ 1/(4(2d)!·log Δ). The decisive cancellation: x = 2^S with S = (2d)!T⁴ puts (2d)! in the *exponent*, so (1−β₀)log z ≥ (log2)T³/8 → ∞ while log log z = O(T log 2T); likewise √(log z/2d) ≫ log log z. Both the exceptional and regular terms are o(x/log x). The range (1.6) is cleared with margin (2d−1)!T². Correct.

**Cost coefficients: arithmetic verified, none wrong.**
- d ~ (3/4)D^{1/3} from (3/4)³=27/64 ✓; Λ_d ~ (3/4)Λ ✓; base 19/20 ✓; shape 2(9/10)(3/4)(1/3)=9/20 ✓.
- Raw 7/5+(3/4)(25/12)=237/80 ✓; algebraic 62/25+√(76313/322500) with h₀²=(201/100)²(40/81)=4489/2250, h₁²=h₀²·51/430=76313/322500 ✓.
- Chain ratios reconcile: log M ~ (4/3)U, log Y₀/log M→5/9, (1+289/8600)(64/27)/(3·19/15)=948160/1470600=**23704/36765** exactly ✓; density reserves 1/150 and 773/147060 both >0 ✓.
- Maximum = 2.966445739, margin 0.003554 ✓.

**Caveat 2 (thinness).** The margin rests on the 2.01 recognition coefficient (which carries a deliberate 1% padding, hence a conservative *upper* bound — safe) and on schedule constants (e_B=⌈19t/15⌉, a_A=⌈36t/25⌉, a_den=⌈25t/12⌉, k_0=⌈9d/10⌉). I verified schedule→coefficient arithmetic, not the schedules against the PDF. The intricate "differing guard status ⇒ split" Cantor argument is plausible and partially backed by the finite control.

**Verdict: ESTABLISHED WITH ERRATA (G.3, G.6, H.2)** for each fixed input under Dirichlet GRH, contingent on the Younis Thm 1.3 statement as quoted. My H.3 gap is closed.