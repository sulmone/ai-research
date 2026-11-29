# A direct exclusion at 1.923 for the current private-row model

The builder's numerical optimization reports about 1.94637 for its relaxed multiple-field architecture. A numerical minimum by itself need not be global. The weaker decision needed for prioritization has the following independent certificate. It uses only the private charge, one rational-request tier, and its area. It gives no global lower bound for factoring or for a design with different private costs.

Write C=1923/1000. Assume feasibility at cost at most C in the builder's model. The private price has minimum (4/3)^{1/3}>11/10, hence the column exponent D satisfies D≤823/1000. Denote the per-field cutoff by a>0, the field-count exponent by δ≥0, the rational cutoff by r>0 and the field-degree parameter by κ>0. Then a+δ≤D. Write X for the exponent of raw draws and e for the box width. The model requires

    X ≤ j = C−D,
    e ≥ (r+X)/2,
    X+δ ≥ 1/(3κr) + (1/κ+κe)/(3a).

The last inequality also holds in the saturated regime where the field-count gain is truncated. By AM–GM in κ, followed by r+aX/r≥2√(aX),

    3a(X+δ) ≥ √[2(1+a/r)(r+X)] ≥ √(2a)+√(2X).

The function f(x)=3a(x+δ)−√(2a)−√(2x) is convex on x≥0. Its value at zero is negative since δ√a≤(D−a)√a≤2D^{3/2}/(3√3)<√2/3. Raw draws have X>0. With X≤j and f(X)≥0, convexity therefore forces f(j)≥0. Since j+δ≤C−a this requires

    3a(C−a) ≥ √(2a)+√(2j).

But √(2a)≥1.558a for a≤0.823, and √(2j)>1.48 for j≥1.10. Completing the square over every real a gives

    3a(C−a)−1.558a ≤ (3C−1.558)²/12 < 1.48.

This is a contradiction. All rounded inequalities in this proof are outward rational bounds checked in check.py. It excludes even 1.923, slightly above (64/9)^{1/3}. It neither certifies the precise numerical infimum 1.94637 nor the 11.4% numerical sensitivity threshold. It assumes that every row pays the existing private price and every ordinary tier pays D+X. A changed public/private-row design must establish its own dependency and splitting argument.

Source model: next/mnfs-track/RESULT.md, Model and Infima, and floor_mnfs.py, tier() and P(). This is a mathematical audit of the published-to-workspace equations, not a replay of the optimizer.
