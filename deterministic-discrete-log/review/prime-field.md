# Review of the prime-field time bound

**The independent AI audit accepted the conditional paper proof for a single prime-field input.** The cost includes all preparation, subgroup membership and the least nonnegative logarithm when membership holds. The audit used Dirichlet GRH for coverage. It used the explicit OpenAI/Long construction for terminal-preserving tensor contraction, with the arithmetic gadgets and scalar contraction bounds of Liu, Zhang and Ren. No human referee has reviewed the result. [Paper, Theorem 1](../paper/paper.pdf) · [Liu, Zhang and Ren](https://eprint.iacr.org/2026/3020) · [Long’s pinned proof](https://github.com/long-mathematics/deterministic-discrete-logarithms/blob/b11be05092e0f95862d9c7a8aef57e27e9a231c2/manuscript/conditional_dlp_extensions.tex)

## What changed during review

| Round | Finding | Resolution |
|---|---|---|
| 1 | GPT-6.2 Astra and Gemini 4 Carbon accepted the conditional bound. Claude Fable 5.2 questioned whether the one-step estimates hold when the number of groups grows. | The response derived the mode count and stopped-entry cost at the proposed scale from Long’s variable-group lemma. The fixed-64 Lean interface does not state this lemma. |
| 2 | Fable accepted the group-count dependence and asked for the valuation loss of the interpolation coefficients on a growing grid. | The authors supplied an exact dyadic-shell identity. Its bound uses the sum of $j^2/2^j$ and holds for arbitrarily large grids. |
| 3 | All three seats accepted the valuation step and the conditional GRH route. Two seats accepted the separate $31/32$ analytic input. Fable requested source-level verification of the strip. | The paper identifies that strip as a separate dependency. A later Lean replay supplied a different analytic route to coverage. |

Gemini 4 Carbon first proposed the short integer product tree with a single final modular reduction in the committee’s design round on 28 November 2026. That seat shares credit for the idea. Both author and audit systems used GPT-6.2 Astra under separate configurations. [Paper, credit and review](../paper/paper.pdf) · [Authors](../AUTHORS.md)

## What the independent audit checked

Put $b=\lceil\log_2 p\rceil$, $L=\lceil\log_2(b+2)\rceil$ and $m=2^{\lceil L^{1/4}\rceil}$. For all sufficiently large input lengths, Dirichlet GRH gives a positive count of ordered $m$-prime products for each nonzero residue at cutoff $2^{\lceil3b/m\rceil}$. Direct finite computation handles the remaining lengths. The algorithm can therefore use the full interval of positive integers, including 1. The product trees spend $O(b)$ edges per level and $O(b\log m)$ in total. Unique arithmetic witnesses bound the number of completions for each address assignment. [Paper, §§1–2](../paper/paper.pdf)

The audit traced signed lookup coefficients through canonical lifting, digit expansion, recovery at reduced precision and accumulation at the original precision. At $r=64m^2$, the growing-group step costs $O(b/L^{1/8})$ in log time. The residual scalar contraction has the same bound. The digit choices, input-dependent table construction, lattice work and output checks all fit. These are asymptotic paper deductions. The finite controls check three small fields, 343 digit tuples, four symbolic input lengths and 12,336 valuation cases. [Paper, §§3–5](../paper/paper.pdf) · [Control scripts and recorded outputs](../paper/checks/)

## What Lean checked separately

The coverage endpoint is `ShortBase.scheduled_short_cover`. For natural numbers $p,b,m$, assume $p$ is prime, $m>0$, $p\le2^b$, and $X<p$, where

$$
X=\big(100(b+1)2^{\lfloor b/m\rfloor+1}\big)^8.
$$

Every unit modulo $p$ is the product of exactly $m$ positive integers strictly below $X$. The authors report that an earlier Lean run rebuilt and kernel-checked five coverage modules and printed only `propext`, `Classical.choice` and `Quot.sound` at the endpoint. This uses OpenAI’s pinned seven-eighths theorem and the GPL Sharp Miller estimates. The five dependent modules are `ShortBase`, `Cover`, `Assemble`, `Numeric` and `Schedule`. They are **to be published in ai-research-gpl**. Lean ends at the existence of the factor tuple. [OpenAI theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean) · [Planned coverage release](https://github.com/sulmone/ai-research-gpl)

In this schedule $\log_2 X=8b/m+O(\log b)$. For sufficiently large $b$, the paper’s $C=128$ interval therefore contains every Lean witness and has endpoint below $p$. The $C=3$ interval is too small for this inclusion. Using $C=128$ or the exact cutoff $X$ keeps all width and exponent estimates. This route avoids both GRH and the separate $31/32$ strip claim. The explicit tensor construction remains a premise. The improved prime-field time bound is a paper argument. The paper retains the earlier elliptic-curve rate. The square-root-of-log target remains open in this approach. [Paper, §5](../paper/paper.pdf) · [Open arithmetic interface](../paper/FULL-TARGET.md)
