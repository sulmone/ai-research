## Summary

Both bounds are genuine *conditional upper bounds* and the algorithmic changes are legitimate — but r04's margin lives entirely in one row whose cost model is undercharged. 7/3 survives; 913/400 does not, as written.

## 1. What changed, and is it a complete algorithm?

Three changes from the 2.479 staged descent. (a) **Cutoff rule:** the affine deep-level map (fixed point `e_* = (247e_B+1125t)/1137`, which needs `b/κ>225/178` to drop below the base) is replaced by an *excess* contraction `e_{i+1}=e_B+⌊r·(e_i−e_B)⌋`. Both T3 tuples violate `b/κ>225/178`, so they *must* use the new map; it reaches the base in `Θ(log D)` steps. (b) **Retained signs:** modular exponentiation (Euler's criterion, `s³`) → binary Jacobi reciprocity (`s²`). (c) **Jacobi evaluation / construction multiplication** retuned. Completeness (E.5 split, persistent trial division, verified `O(n)`-node tree) is intact: these are complete fixed-`N` algorithms with expected-cost bounds, not one-stage bounds. ✔

## 2. The "exponential bit length" and the multiplier

The object of bit length `exp(Θ(Λ))` is the **probe prime** `p`: `S*=(2d)!(T*)^4`, `log S* = 2d log d = (2κ/3+o(1))Λ`. So `s=bit(p)=L[1/3,2κ/3]`. It is a *single* prime drawn from `(2^{S*−1},2^{S*}]`, **not** a product of `L[1/3]`-many primes, so product-tree/Bernstein batch constructions are irrelevant. It must be built because you must find and certify a splitting probe; finding one needs `~S*` candidates, each costing `O(s)` multiplications, giving `s·s·M(s)`.

The claimed `O(s^{18/17})` Toom‑`2^17` multiplier is sound: `(2Q₀−1)^17<Q₀^18` gives exponent `a<18/17`, and the recursion `T(s)=(2Q₀−1)T(s/Q₀+C_{Q₀})+O(s)` is leaf-dominated, so the additive `C_{Q₀}` and linear scans are absorbed. No uncharged exponent factor. (It is only a weak substitute for FFT, chosen to make the ledger clean.) ✔

## 3. Coexistence with the 2.479 floor

The 2.479 result is a **lower bound inside a model** that fixes the affine cutoff *and* charges retained signs at the schoolbook `b+2κ` (via `s³` modular powering). T3 drops **both**: the affine cutoff (→ excess contraction) and the `b+2κ` sign charge (→ `b+4κ/3`). r03's own §1 floor proof confirms this: with schoolbook signs the infimum is `3(8/15)^{1/3}=2.4329`; r03 beats it *only* because it uses binary Jacobi for signs. So no contradiction — different, and legitimately weaker, accounting.

## 4. Recomputing the two binding rows

**r03 probe construction (7/3).** Schoolbook `M(s)=s²`, `s³` per candidate, `s` candidates ⇒ `s⁴`. Coefficient `4·(2κ/3)=8κ/3=8(.875)/3=7/3`. ✔

**r04 retained signs (913/400).** Occurrences `L[1/3,b]`, per-occurrence binary Jacobi `s²=L[1/3,4κ/3]`: `b+4κ/3 = .7905+4(1.119)/3 = .7905+1.492 = 2.2825 = 913/400`. ✔ (r04 construction with fast mult = `(52/17)(2κ/3)=104κ/51=4849/2125=2.2819`, just under signs; gain `7/3−913/400=61/1200`. ✔)

So arithmetic is correct **given** `per-occurrence sign cost = s²` and `input already s-bit`.

## 5. The hole in r04 (and why r03 is safe)

The sign is evaluated on `(a′−b′u) mod p′`. Per H.30 the **retained occurrences carry expanded bit height with coefficient `b`** ("log expanded bit height … `(b+o(1))Λ`"): the sign *input* is `L[1/3,b]`-bit, while the modulus `p′` is `s=L[1/3,2κ/3]`-bit. For **r04, `b=.7905 > 2κ/3=.746`**, so the input is *larger* than the modulus.

The supplement reduces this input by **"signed schoolbook division"** and charges the whole step `O((S+O(n))²)=s²`. But schoolbook reduction of an `L[1/3,b]`-bit number mod an `s`-bit prime costs `L[1/3, b+2κ/3] = L[1/3,1.5365]`, which **exceeds** the `4κ/3=1.492` Jacobi itself. The retained row is then
`occurrences × per-occurrence = L[1/3, b + (b+2κ/3)] = L[1/3, 2b+2κ/3] = L[1/3, 2.327] > 913/400`.

Because the gain over r03 is *only* this row, and the stated runner-up (private screen, `2.282476…`) sits `~2.3×10⁻⁵` below `913/400`, the undercharge flips the maximum. The ledger cannot see it: `t3-ledger.py` hard-codes `"retained signs": bh+4*kh/3` and never derives the per-occurrence cost from the input height; the finite `jacobi`/`finite_signs` checks test only *correctness* on small inputs, not the cost model when `bit(input)>bit(modulus)`.

**Repairability.** The row is rescued *iff* the big input is reduced with the fast multiplier they already proved: Barrett reduction costs `(H/s)·M(s)=L[1/3, b+2κ/51]≈L[1/3,.834] ≪ 1.492`, so the `s²` Jacobi again dominates and `913/400` returns. The supplement never invokes fast multiplication inside the sign routine (it explicitly says schoolbook), so **as written** the bound is not established; it is a repairable GAP, not a dead flaw — provided the expanded height really attaches to the sign inputs (if `a′,b′` are genuinely `O(s)`-bit, there is no gap and `913/400` is fine).

**Why r03 is immune.** The same schoolbook-reduction effect gives r03 signs `≈2b+2κ/3=2.313`, but that is still below the binding construction row `7/3=2.333`. r03's maximum is schoolbook `s⁴` construction, a valid (if loose) upper bound independent of the sign subtlety.

## Verdicts (conditional on RH + Dirichlet GRH + corrected KeyBreak)

- **c = 7/3 (r03): ESTABLISHED.** Binding row is `s⁴` probe construction = `8κ/3 = 7/3`, a correct upper bound; the sign subtlety cannot raise anything above it.
- **c = 913/400 (r04): GAP.** The entire improvement rests on `retained signs = b+4κ/3`, which assumes per-occurrence cost `s²`. With the stated schoolbook reduction and the expanded `L[1/3,b]` sign input (`b>2κ/3`), the true row is `L[1/3, 2b+2κ/3] ≈ 2.327 > 913/400`, exceeding the `~2.3×10⁻⁵` cushion to the private screen. **Exact gap to close:** prove that `(a′−b′u) mod p′` is formed at cost `≤ s^{1+o(1)}` per occurrence — i.e., either that `bit(a′),bit(b′)=O(s)`, or that the fast multiplier (not schoolbook division) is used for the reduction. Until then the audit's ESTABLISHED for 913/400 is unsupported; the ledger's pass is vacuous on this point.