# Polynomial workspace for the clique route

Anthropic’s Theorem A(b) gives a time bound with query access. Its Theorem B computes the crossing factors by listing partition-indexed tables. Listing the tables can take exponential space. The following replacement computes any requested entry in $2^{O(\lambda)}$ bit operations and $\operatorname{poly}(\lambda)$ space. It retains the pieces, their exact values and $\rho=1/\sqrt 2$. It can increase the absolute constant $c$ in Definition 7. The recursion permits any fixed such constant. [Anthropic, Definition 7, Eq. (47) and proof of Theorem B](https://hexagonmath.org/2610.00577v1)

## Computing one partition matrix entry

Write $p(w)$ for the partition number. As in Theorem B, let $h\ge2$ be least with $p(h)\ge 2^\lambda$. The paper proves $h=O(\lambda^2)$ and $\sum_{w\le4h}p(w)=2^{O(\lambda)}$. A depth-first generator lists the partitions of any such weight in lexicographic order with polynomial delay and space. One may instead count suffixes by the usual integer partition recurrence to rank and unrank a term. All index lists, $h!$, the row and column widths and the sign from (54)–(55) can consequently be computed within the claimed resources.

We use a coefficient identity. Suppose $F$ is a product of $m$ linear homogeneous forms in variables indexed by $j$, and the target powers $q_j$ are nonnegative. Set all other variables to zero. If $\sum_j q_j\ne m$, the coefficient is zero. Otherwise
$$
 [X^q]F=
 \frac{1}{\prod_j q_j!}
 \sum_{0\le v_j\le q_j}(-1)^{\sum_j(q_j-v_j)}
             \prod_j\binom{q_j}{v_j}\ F(v).
$$
This is the product of forward differences at zero. It kills every monomial with an exponent below its target. With total degree fixed, only the target survives, with multiplier $\prod_j q_j!$. Iterate the grid points with one accumulator. For multiplicities $q_j$ of a subpartition of weight at most $4h$, the number of grid points $\prod_j(q_j+1)$ counts subpartitions. It is at most $\sum_{w\le4h}p(w)$. Two independent such grids still cost $2^{O(\lambda)}$.

To obtain $[t_{\tau}]\,t_\nu[r]\,t_\sigma$ by (47), first check $r=|\tau|-|\sigma|$, where vertical bars denote partition weight. Write $S_j,T_j$ for the multiplicities in the input and output monomials. Stream all derivative counts $0\le d_j\le S_j$. After differentiation, the required creation counts are $f_j=T_j-(S_j-d_j)$. Skip a vector with any negative $f_j$. In (47) a positive mode $+j$ differentiates first, and a negative mode $-j$ creates. For this vector of counts:

1. Give each nonzero signed mode $k$ its own variable $X_k$, retaining just modes with positive target multiplicity. A part $n$ of $\nu$ contributes the form $\sum_k\binom{-k-1}{n-1}X_k$ with the generalized integer binomial. Multiply these forms, one per distinguished part. The coefficient at multiplicities $q_{+j}=d_j$, $q_{-j}=f_j$ counts precisely the mode choices in (47), with their signs and weights. The net weight condition already enforces $\sum k=-r$.
2. Evaluate this coefficient by the identity above. Multiply by $\prod_j j^{d_j}S_j!/(S_j-d_j)!$ for the derivatives. Sum over $d$. The number of choices of $d$ is a subpartition count, as are the positive and negative grids at fixed $d$ because $d_j\le S_j$ and $f_j\le T_j$. The product of these three bounds is $2^{O(\lambda)}$.
3. There are $O(h)$ parts and all relevant $|k|$ are at most $4h$. Each generalized binomial has $O(h)$ bits. Each evaluated product, derivative multiplier, factorial, difference numerator and accumulated integer uses $\operatorname{poly}(h)$ bits. Indeed each product has $O(h)$ factors of polynomial bit length, and summing $2^{O(\lambda)}$ terms adds $O(\lambda)$ bits. The grid, partitions and counters fit in polynomial workspace.

For $a_\mu$ of Lemma 10, stream all $\nu$ of weight $w\le h$. Its coefficient of $t_\nu$ is a coefficient of the product of the linear forms $(-1)^{n-1}\sum_{j=1}^n\binom nj t_j$ over parts $n$ of $\mu$. Compute it with the same difference identity. Multiply by $\binom{h+w}{i}$ for $a_{\langle i\rangle}$, then by the streamed matrix element for $t_\nu[r]$, and add. For $b_\mu$, just multiply the single monomial’s matrix element by $h!/z_\mu$. Each extra enumeration has $2^{O(\lambda)}$ terms and a constant number of loops is nested. The two factors in either (54) or (55) are now available. A whole $A_s$ is one further streamed sum over $i,\sigma$ in either factorization. The result is the paper’s exact crossing piece. [Anthropic, Lemma 10 and Eqs. (53)–(56)](https://hexagonmath.org/2610.00577v1)

## Space across all recursion levels

Use Theorem A(b)’s depth-first recursion. For a fixed rectangle-index tuple, retain that tuple and its chosen grouping. Generate each group assignment on demand in Lemma 8, Eq. (26). A child table query calls its parent table evaluators on individual settings. The query chain ends at the original bin oracle. It needs at most one such evaluation frame per level in addition to the main recursive frames. Discard each term after adding it. Padding bits, good-grouping tests, row and column totals, and the check for unused positions need polynomially many labels per active level. The number of calls remains within the multiplicative per-query bounds (43)–(45). Storing a whole clique table gives no step in that time analysis.

For detail, write $M=K_{\rm parent}^2\lambda$ at a recursion step and $g^2=K_{\rm parent}$ for its internal grid. Equation (42) gives $M_{\rm child}\le O(M)$, since $\log(2\lambda)=O(\lambda)$ and the child side is smaller. Depth is $O(\log\log b)$ because $K_{\rm parent}\ge K_{\rm child}^2$. The first $M$ is $O(b)$. Hence every $M$ is polynomial in $b$. The bound on child table bit length in Lemma 8 and Theorem A’s proof is
$$
 B_{\rm child}\le g^3 B_{\rm parent}+\operatorname{poly}(b).
$$
Indeed $B_1=gB_{\rm parent}+g^2(2\lambda)^c$ and $B_{\rm child}\le M+g^2 B_1+O(1)$. The first bit length is polynomial by the top-level packing. The product of $g^3$ over a descending chain is at most $K_{\rm top}^3$, by summing the geometric series in $\log K_{\rm parent}$. This prevents an iteration of polynomial bit lengths from becoming superpolynomial.

Each recursive scalar is bounded in bits by the sum of the local bit bounds over its nodes plus the number of assignment bits. Each partial sum over a rectangle tuple family adds at most the logarithm of the number of tuples to the largest such absolute-value bit bound. This logarithm is $O(g^4\log(2\lambda))$. The divisor $d^{|R|}$ also has polynomial bit length. All sums, exact divisions, and grouping searches therefore fit in polynomially many bits per active frame. The new evaluator meets Definition 7(c) within $2^{c\lambda}$ time after enlarging $c$. Choose the associated fixed $x_0$ in (40). The logarithmic saving with exponent $1/2$ and the bit-time bound in [the main proof](PROOF.md) follow unchanged from Theorem A. Scanning polynomial workspace for an address costs at most a polynomial factor on a multitape machine.

## Finite check

The check compares 6,859 streamed monomial matrix entries against the independently coded recurrence (O2), for all three partition weights from zero through five. At $\lambda=1$ it also checks both factorizations for every $s,x,y,u,v$, and sums over $s$ to recover the scaled crossing. These checks exercise the coefficients and signs. The space conclusion uses the bounds above. [Script](../../../../code/bilinear/audits/gir/check_space.py) · [Output](../../../../code/bilinear/audits/gir/EXPECTED-check_space.txt)
