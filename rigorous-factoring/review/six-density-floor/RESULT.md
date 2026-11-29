# Appendix A's density floor holds as written

Appendix A assumes that the test density is even and unimodal. That suffices. At least half the convolution mass lies between radius 3 and radius $2w\sqrt{k}$ once $w\ge24\|\phi\|_\infty$. The density at radius 3 is at least the average over that region. Every point closer to the centre has at least that density.

Section 8.1 gets its main term from Younis's short-interval theorem and the global density of smooth integers. The two proofs of estimate (6) do not share this convolution step. [Source quotations and proof](PROOF.md)

## What is proved

Let $f$ be the density of $\nu^{*k}$ and $L=ka$. For every fixed test density allowed in Appendix A and every integer $k\ge1$,

$$
\inf_{|t|\le3} f(L+t)\ \ge\ \frac{1}{8w\sqrt{k}}
\quad\text{if } w\ge24\|\phi\|_\infty,
\qquad
\|f'\|_\infty\ \le\ \frac{\|\phi'\|_\infty}{w^2}.
$$

The derivative bound holds for all positive widths. With the paper's rounded $k$ and exact $w=L/(k\log\log X)$, the width condition holds eventually. Also $\sqrt{k}/w\to0$, which validates the alternative derivative argument. At $\theta=1/2$, every smoothing window sampled for $X\le x\le2X+1$ lies inside the radius-three interval. The lower bound on the smoothed density inherits the same constant. No step here requires log-concavity or RH. The dependence of the size threshold on the fixed test function is explicit. [Finite inequalities and size test](PROOF.md)

## What was computed

The paper permits a choice of test density. The test uses a smooth sum of independent dyadic uniforms with exact peak height 1, maximum absolute derivative 2 and variance $1/9$. The table uses $\lambda=3/4$ and the actual ceiling. The endpoint is the minimum of the density on the whole interval. Each slope entry is a numerical upper estimate of the global maximum absolute derivative divided by $2/w^2$.

| $\log X$ | $k$ | $w$ | Endpoint divided by the proved floor | Slope fraction |
|---:|---:|---:|---:|---:|
| 32 | 7 | 1.2905 | 0.2827 | 0.19546 |
| 100 | 9 | 2.3960 | 4.4314 | 0.15355 |
| 1,000 | 21 | 6.8888 | 9.1599 | 0.06716 |
| 10,000 | 54 | 20.1048 | 9.5410 | 0.02636 |
| 100,000 | 146 | 59.4920 | 9.5680 | 0.009789 |
| $10^6$ | 411 | 176.1128 | 9.5725 | 0.003482 |
| $10^8$ | 3,444 | 1,576.2721 | 9.5744 | 0.000416 |
| $10^{11}$ | 90,395 | 43,676.4384 | 9.5746 | 0.00001585 |

The reference value in every row is $1/(8w\sqrt k)$. The theorem guarantees it when $w\ge24$ for this example. The first row falls below it at a smaller width. At the largest finite row the stronger derivative-proof condition $w\ge96\sqrt k$ also holds.

The eight rows use Fourier inversion of the convolution. A replay with a different period and six more sinc factors agreed within $2\times10^{-10}$ on each scaled point evaluation. Fourier tail bounds are analytic. The output is floating point. At $\log X=10^{12},10^{16},10^{20}$ the script evaluates the Gaussian local-CLT approximation only. Its predicted scaled endpoint tends to $3/\sqrt{2\pi}=1.19682684\ldots$, or 9.57461 times the floor. [Script](check_floor.py) · [Full output with separate approximation rows](NUMERICS.txt) · [Transform and truncation bounds](PROOF.md)

## Prior work and scope

- The original reviewer note already states the shape assumption, gives the Chebyshev and supremum estimates, and deduces the floor. Appendix A reproduces this argument. [Original reviewer report](../reviewer-order-window/RESULT.md) · [Original note as shipped](../../review/reviewer-order-window/paper.tex#L54) · [Appendix A](../../paper-t3/paper.tex)
- The batch-19 audit already explains how the mass between the radii forces the endpoint bound. Fable's committee read flagged the brevity of that inference. This job supplies constants, checks the derivative alternative and tests the finite widths. [Batch-19 audit](../rb-reviewer-batch19-1129/RESULT.md) · [Committee read](../committee-six-alternative-1129/r1/fable.md)
- Purkayastha's Theorem 2.1 gives the classical closure property for symmetric unimodal laws and credits Wintner. The proof here derives the density case directly. [Purkayastha (1998)](https://doi.org/10.1016/S0167-7152(98)00013-3)
- The long-window argument appears at lines 958–964 in the current paper and 1688–1702 in frozen r14. Younis's Theorem 1.3 concerns smooth counts, and his equation (1.7) records the global estimate attributed to Canfield, Erdős and Pomerance. [§8.1](../../paper-t3/paper.tex) · [Frozen r14](../../frozen/supplement-r14.tex#L1688) · [Younis v1](https://arxiv.org/html/2409.05761v1#S1)

The density question is settled for the stated hypotheses. The optimum constant and a formal proof remain outside this audit. The rest of estimate (6) retains its separate analytic inputs. The Gaussian rows have no certified finite-size error.

## Reproduce

Run in this folder. The script uses only the Python standard library and one CPU. The comparison checks the whole output.

```bash
set -o pipefail
python3 -I check_floor.py | diff -u NUMERICS.txt -
```

(The recorded run pinned one CPU and ran under a host memory cap.)
