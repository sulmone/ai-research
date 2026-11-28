# The packet identity that Lemma 5.1(ii) of ePrint 2026/3020 assumes

Sources checked: ePrint 2026/3020 (S. Liu, B. Zhang, K. Ren, "A Deterministic Subexponential-time
Algorithm for the Discrete Logarithm Problem", 23 November 2026), pp. 18-20, read from the page
images; and OpenAI, "The Exponential Time Hypothesis is false", preprint, 25 October 2026
(github.com/openai/math, `preprints/`), Appendix D.4.2-D.4.6, cited in 2026/3020 as [12].

This note was written before the Lean files in `GrhConsequences/Eprint3020/Recombination/`.
It is the dictionary between the paper's objects and the Lean definitions.

## 1. What Lemma 5.1(ii) says (the source says)

Setting (p. 18). `G_c` is a bipartite Boolean tensor graph with `M` internal
edges and `beta_c` open boundary edges, indexed by `eta in {0,1}^{beta_c}`.
Every vertex has total degree at most `Delta` and at most `tau` open boundary
edges. `Z_{G_c}(eta) in A_varpi` is the internal-edge contraction at `eta`.

(ii), verbatim from the page image (p. 19): "For each active (t, zeta) with
i = v2(t), there is a polynomial-delay enumerable set of at most
exp(O(sqrt(M varpi_t / D_t))) mode vectors beta, each defining 64 bipartite
child graphs G_{g,beta} (1 <= g <= 64) such that pointwise in eta,

    F_eta(t + 2^{a+1} zeta)  ==  sum_beta prod_{g=1}^{64} Z_{g,beta}(eta_{i,g})   (mod 2^{varpi_t})."

The proof (p. 20) gives one paragraph and cites [12, Appendix D, "Modes for
interactions between groups"]. It adds only the open-boundary sentence: "In
child G_{g,beta}, all retained old vertices with i-th symbol g (from both
sides of G_c, carrying eta_{i,g}) form one bipartition side".

## 2. Objects, all defined (the source says; notation unified)

Fix one active call, one node `t` with `i = v2(t) < u`, and one interpolation
value `zeta in O`. Put `T = t + alpha*zeta`, `alpha = 2^{a+1}`, `D = L/2^i`,
precision `p_t = varpi_t`. All arithmetic is in `A = O[z]/(z^ell)` (the paper's
`A_varpi` before reduction), modulo `2^{p_t}`.

1. **Labels and groups.** A labeling `V(G_c) -> [64]^a`, chosen once and
   independent of `eta` (p. 19, conditional expectations on `Psi`). Group of a
   vertex := its symbol in coordinate `i`. `eta_{i,g}` := the bits of `eta` on
   boundary edges whose host vertex lies in group `g`. Every boundary edge has
   exactly one host vertex, so `eta = (eta_{i,1}, ..., eta_{i,64})` is a
   partition.
2. **Packets** ([12] Lemma D.3). At most `3M/L` packets of `L` slots. Each
   internal edge occupies the same slot at its row end and its column end.
3. **Lifted tensors at eta.** For a row vertex `v`, `T_v(. ; eta)` is its
   lifted tensor with its open boundary edges fixed to the bits of `eta`.
   `A(Y; eta) = prod_{row v} T_v(Y|v; eta)`,
   `B(X; eta) = prod_{col v} T_v(X|v; eta)`, `X, Y in {0,1}^M` independent.
4. **Deformation** ([12] (D.7), (D.8); p. 19).
   `S_a = {-L, ..., L-1}`, `C(T) = prod_{s in S_a} (T - s)`,
   `W_xy(T) = C(T) / (C'(0) (T - (y - x)))` inside a packet, 0 across packets.
   `F_eta(T) = sum_{X,Y} A(Y;eta) B(X;eta) prod_{row ports x} l_{Y_x}((W(T)X)_x)`,
   with `l_0(u) = 1 - u`, `l_1(u) = u` (the paper writes
   `(1 - Y_x) + (2Y_x - 1) u`, the same affine form).
5. **Modes** ([12] (D.12), (D.13)). In a packet whose two coordinate-`i`
   symbols differ, tile the columns `y = y0 + 2^{i+1} j`. For each packet,
   tile and `b >= 0` with `b + 1 < p_t` there is a mode variable `Z` of weight
   `w_Z = b + 1`, with target group (the row group), source group (the tile's
   column group) and substitution `L_Z(X) = sum_{real columns y in tile} j^b X_y`
   (`0^0 = 1`). `L_Z` reads only column bits of its source group.
6. **Row-form expansion (D.12).** For every row port `x` of group `g`:

       (W(T)X)_x  ==  loc_x(X_g) + sum_{Z : target Z = g} c_{x,Z} L_Z(X_{src Z})   (mod 2^{p_t}),

   where `loc_x` is the local part (columns of the same group, kept
   unchanged), and the constant `c_{x,Z} in O` satisfies `2^{w_Z} | c_{x,Z}`.
   The constants do not depend on `X`, `Y` or `eta`.
7. **Mode monomials and the truncation (D.14).** A mode vector is
   `beta = (beta_Z)_Z`. Keep only `sum_Z w_Z beta_Z < p_t`.
8. **Child networks (D.4.6).** For one `beta` and one group `g`: one side holds
   all old vertices of group `g` (row and column), with their lifted tensors
   reduced mod `2^{p_t}` and, in the open-boundary version, their open boundary
   edges. The other side holds one packet vertex per packet. Its tensor is:
   the coefficient of `prod_{Z : target g, in packet} Z^{beta_Z}` in
   `prod_{rows x of group g in packet} l_{Y_x}(loc_x + sum_Z c_{x,Z} Z)`,
   times `prod_{Z : source g, in packet} L_Z(X)^{beta_Z}`.
   `Z_{g,beta}(eta_{i,g})` := contraction of this child at `eta_{i,g}`.

## 3. The identity assumed (we infer: exact statement)

Lemma 5.1(ii) assumes **[12] (D.16), applied pointwise to the closed network
`G_c|eta`**, together with one fact that [12] does not state because [12] has
no open edges:

> **(OB) Boundary separation.** For every `eta`, the children of the closed
> network `G_c|eta` (old tensors restricted at `eta`) are the open children
> `G_{g,beta}` with their boundary edges fixed at `eta_{i,g}`. This holds
> because (a) labels, packets, modes, the constants `c_{x,Z}`, `loc_x` and
> `L_Z`, and so every packet tensor, are built from the graph and from `W(T)`
> alone, never from tensor entries, so they do not depend on `eta`; and
> (b) every open boundary edge sits on one old vertex, and each old vertex is
> retained, unchanged, in exactly one child (the child of its group).

With (OB), the assumed identity is, for every `eta`:

    F_eta(t + alpha zeta)  ==  sum_{beta : sum_Z w_Z beta_Z < p_t}  prod_{g=1}^{64} Z_{g,beta}(eta_{i,g})   (mod 2^{p_t}).   (*)

It rests on four ingredients of [12]:

- (I1) D.12: the row-form expansion in item 6, including `2^{w_Z} | c_{x,Z}`
  (a 2-adic valuation fact about `W(T)`, needs `i < u` and `v2(t - y0 + x) <= i`).
- (I2) Distribution: expand `prod_x l_{Y_x}(...)` as a polynomial in the
  mode variables; each monomial's coefficient is divisible by
  `2^{sum w_Z beta_Z}`, so monomials with `sum w_Z beta_Z >= p_t` vanish.
- (I3) Factorization: every mode has one target and one source group;
  coefficient extraction factors over (group, packet) row products; each
  substitution `L_Z` reads only its source group's bits; so after summing the
  independent bits of each group the sum over `X, Y` splits into a product
  over the 64 groups.
- (I4) Packet factorization inside a group: the group-`g` factor is the
  contraction of a bipartite network whose second side is one vertex per
  packet (coefficient extraction of a product of polynomials in disjoint mode
  sets is the product of the coefficients).

(I2) and (I3) are ring-generic. They hold over any commutative ring `R`, any
ideal `J` (here `J = (2)`) and any ideal `I` with `J^{p} <= I` (here
`I = (2^{p_t})`). (I1) is specific to `O`, the grid `S_a` and the 2-adic
valuation. (I4) is a statement about how the per-group factor is computed,
not about its value.

## 4. What the paper leaves implicit (we infer)

- The paper never states (OB). It follows from the construction in [12], as
  argued above. It is the only new ingredient of 5.1(ii) over (D.16).
- `F_eta` uses tensors lifted entrywise for each `eta` value separately.
  (*) is an identity of numbers for one fixed `eta`; no uniformity in `eta`
  is needed for (ii) itself. Part (i) needs the coefficients `c_{t,zeta}` to
  be `eta`-independent; they are (Hermite-Lagrange weights only).
- Notation: the paper uses `beta` for mode vectors and `beta_c` for the
  boundary count; and the child "Z_{g,beta}" is a contraction, not a mode
  variable `Z`.
