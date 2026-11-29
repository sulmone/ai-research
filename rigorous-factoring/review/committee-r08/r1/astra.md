**Verdict — ESTABLISHED** under RH, Dirichlet GRH, and the corrected KeyBreak estimates. The fixed 128-band program has expected bit cost \(L_N[1/3,2.169]\) for complete factorization of each fixed input, with multiplicities and termination on every tape. All 128 private screens attain the same upper charge.

**1. The gain comes from changing which private primes need reliable recognition.** R08 uses Lenstra’s elliptic-curve method on the private coordinates. It keeps the common Gaussian field scale and the public genus-two recognizer. The staged harvest already existed. The saving comes from proving that the private supply can tolerate a sparse exceptional set in each dyadic cell.

For \(t_X=\sqrt{\log X\log\log X}\), the scalar cutoff costs exponent \(3/4\) in \(t_X\) units. The smooth-order argument gives the required Hasse-window count outside \(O(X^{5/6})\) prime centers per cell. I get \(X^{-13/50}\) for the shifted-line squared error, which suffices for the stated exceptional count after the low frequencies and contour joins are included. Deuring’s count then gives useful curves with probability at least \(\exp(-(2/3+o(1))t_X)\). On a useful curve the odd scalar has two affine fibres of sizes \(h/2-1\) and \(h/2\). Against any fixed nonsingular companion prime, opposite identity outcomes force a proper gcd. This also works with repeated prime factors. [Smooth orders and checked splits](../../../frozen/supplement-c2.169.tex:1626)

The trial exponent \(17/25\) exceeds \(2/3\) by \(1/75\). Every arrival pays the full capped price \((3/4+17/25)w_h=1.43w_h\), including exhausted branches. A missed required prime must lie in an exhausted node. Conditional on the history, each such node exhausts with probability at most \(e^{-64L_c}\). Fewer than \(2n\) nodes suffice per coordinate, including on nonsmooth inputs. The lower supply count uses the **same** surviving product set for both coordinates, with at least half of each cell available. The upper arrival count uses the **full** bands. Passing certifies \(k_j\) distinct divisors on each coordinate, so each completed band earns its \((k_j!)^2\) rebate even when the next call fails. The union bound over \(2mR_s\) calls covers partial-harvest misses on the counted shapes. [Harvest and stopped arrivals](../../../frozen/supplement-c2.169.tex:1787)

**2. Recomputed ledger.** Solving the mass normalization gives \(b=261965039136407/312872140800000\). Writing \(S_h=\sum_{j\ge h}A_j\), adjacent screen charges differ by \(\tau T/128-A_h/3=0\) for \(h<128\). Substitution gives the following three largest distinct charges in the frozen ledger. [Fixed parameters](../../../frozen/supplement-c2.169.tex:1854)

| Operation | Recomputed coefficient |
|---|---:|
| Each private screen, \(b+\xi+S_h/3+1.43w_h\) | **2.169 exactly** |
| Products and verified integral root, \(2.59b\) | 2.168583785148 |
| Near-base raw draws, \(b+2\xi+\kappa g/3+(2+2H)/(3\kappa b)\) | 2.168116204844 |

The root row has \(0.000416214852\) headroom. Using the tighter Karatsuba bound \((1+\log_2 3)b<2.585b=2.164397329964\) reverses the two runners-up. Both still exceed all initial shape draws at \(2.163246484375\). The largest remaining public search row is top recognition at \(2.159885890886\).

I found no omitted arithmetic charge. Short-probe setup costs coefficient \(0\). Retained signs and sparse sorting each cost \(b\). Expanded-input sign scans and dense assembly each fit \(2b=1.674582073473\). Verified dependence costs \(2.5b=2.093227591841\). Product expansion and integral-root recovery include failed reconstructions. The public square is verified before the first private gcd, preserving the conditional split probability of at least one half. [Probe charges](../../../frozen/supplement-c2.169.tex:1021) · [Arithmetic and completion](../../../frozen/supplement-c2.169.tex:461)

**3. The \(913/400\) gap was repaired.** The long-probe implementation reduces signed operands in \(s\)-bit Horner blocks with a stored reciprocal. Its front end costs \(O((1+H_{\rm in}/s)s^{18/17})\) per operand, which restores the claimed r04 row. R08 evaluates short probes on individual \(O(n)\)-bit atoms before dependence selection. Even supplying expanded operands gives the separately covered \(2b\) charge. [Reduction proof](../../../frozen/supplement-c2.169.tex:586)

**Frozen-file identity.** The supplied TeX has SHA-256 `7246ec0643532f9a78b86c72d7795079924b578b7ac1715df5dc9d0b741861b3`. I compared it with the independent audit’s `7de6f1b7…` snapshot. The only differences are two bibliography author-name substitutions.

### Next steps

1. Test a scalar exponent \(7/10\) and trial exponent \(18/25>5/7\). Their sum lowers the private price to \(1.42w_h\). The first milestone is an exact 128-band witness below **2.1682**, retaining the current public parameters and using the proved \(2.585b\) root bound.