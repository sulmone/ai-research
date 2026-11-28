# Model-relative barriers to a better subexponential ECDLP exponent from Boolean tensor contraction: mode weights and partial sums, with a reproduced parity obstruction

**Author:** Diana Sulmone.

> Author: Diana Sulmone. Produced by AI systems under her direction, coordinated by her self-hosted home AI system, and reviewed by an AI committee (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2). See "Provenance and AI disclosure" (Section 9).

Version 3.1, 2026-11-27. This version was revised after three publication review rounds; `DEFENSE-R1.md`, `DEFENSE-R2.md` and `DEFENSE-R3.md` list every objection and its answer. License: Apache License 2.0 (see `LICENSE`).

## Abstract

Two counting engines were claimed in October 2026, one by OpenAI and one by Anthropic. Neither paper is refereed. On these engines, index calculus solves the elliptic-curve discrete logarithm problem (ECDLP) on prime-order curves over a $b$-bit field in expected time $2^{O(b/(\log b)^{1/4})}$. This is the algorithm of Akshima et al. (Bochum and MPI-SP); Kaarelson gives a related algorithm. The exponent comes from a balance. A decomposition query is a Boolean tensor network with $\Theta(mb)$ edges, and OpenAI's Theorem D.1 contracts a network with $s$ edges in $2^{O(s/(\log s)^{\alpha_E})}$ time with engine rate $\alpha_E=1/2$. There are three natural routes to a better exponent: raise $\alpha_E$; replace the exact count by a cheaper parity-only contraction; or build decomposition networks with $O(b)$ edges. For the first and third route we state the obstruction as a theorem inside a precisely stated model and list the exits. For the second route the obstruction was **largely found earlier by others**; Section 3 reproduces it and adds a few extensions.

- **Barrier 1 (mode weights).** Fix every part of the proof of Theorem D.1 except its mode expansion, and fix its pruning to additive 2-adic valuation tests. Then two things hold.
  - In a full packet, the sorted weights of any integral linear mode scheme have prefix sums (through the rank of the block) at most those of an explicit list that grows linearly.
  - Every such scheme enumerates at least $2^{1.8M/\sqrt u}$ mode tuples at every active node of D.1's recursion. This holds with uniform or per-row pruning, and for packets that are only $1/8$ dense.

  So $\alpha_E=1/2$ is optimal for the exponent certified by this reduction and enumeration. The constant $1.8$ holds only for D.1's own packing and precision schedule.
- **Parity (Section 3: reproduction and extension of known results).** Prior notes in a public repository (Section 7) already showed three things: the tapered Hermite witness, which makes the $MD_t/u$ precision scale necessary on D.1's admissible polynomial lattice; that parity needs about the same precision as the full count; and finite certificates that real one-packet networks realize the witness at packet length $L=8$. We add five things:
  - an equal-aggregate, different-parity pair of networks inside any packing;
  - the remark that additive recovery needs only the span of real networks;
  - that products across packets carry a fixed-$L$ witness to any number of full packets;
  - a pinned network pair, due to the reviewer Astra, showing that at fixed packet length $L\in\{4,8\}$ **any** recovery map from the aggregates, additive or not, needs precision of order $MD_t/u'$ at some node (Proposition 3.6);
  - a few failed alternative recurrences.

  For packet length growing as in D.1, both the precision bound on real networks and the membership of the tapered witness stay **open**.
- **Barrier 3 (partial sums).** Consider decomposition networks in which each factor-base block's index is interpreted only by that block's own vertices. Whatever their topology, these networks need at least $\tfrac12\sum_i\log_2|Q_i|$ internal wires. Heuristically, by a sumset estimate we do not prove, this is about $(m-1)b/2$. Chains in which only the last group sees the target need $\sum_j\log_2|I_j|$ wires. Outside these models, cut ranks cannot do better. An expander with $O(b)$ edges satisfies every cut-rank inequality when the target enters on open edges. For an explicit polynomial-time membership predicate with $O(b)$ input bits, any $\omega(b)$ edge lower bound would imply a superlinear Boolean circuit lower bound. The barrier applies to the elliptic-curve address of ePrint 2026/3020 only under a local-attachment hypothesis. A general lower bound for the counting task stays open.

None of these is a lower bound for ECDLP. Each says that a named kind of change to the existing method cannot help, and why.

![Routes, barriers and exits](figures/barriers.svg)

*Figure 1. The three routes, the result recorded for each, and the exits each model leaves open. Source: `figures/barriers.d2`. [Full-size SVG](figures/barriers.svg).*

---

## 1. Introduction

### 1.1 The rate and where it comes from

Write $b=\lceil\log_2 p\rceil$ for a prime-order curve $E/\mathbb F_p$. Bochum-style index calculus [BOC] uses $m$ factor-base blocks of about $2^{b/m}$ points. A decomposition query asks for points $A_i\in F_i$ with $A_1+\dots+A_m=R$, or counts them. It is a Boolean tensor network with $s=\Theta(mb)$ edges and degree $O(b^{3/4})$. Suppose the engine costs $2^{c\,s/(\log s)^{\alpha_E}}$. Then the total expected time is
$$2^{O(b/m)}+2^{O(b/m+mb/(\log b)^{\alpha_E})},$$
which balances at $m=\Theta((\log b)^{\alpha_E/2})$ and gives $2^{O(b/(\log b)^{\alpha_E/2})}$. OpenAI's Theorem D.1 [OAI, App. D] gives $\alpha_E=1/2$. Anthropic's engine [ANT] also has rate $1/2$, and Kaarelson [KAA] builds the decomposition network for that engine. This trade-off is elementary; it is the balance of [BOC]. It gives three levers:

1. **The engine rate $\alpha_E$.** In D.1, $\alpha_E=1/2$ comes from a partition count. At an active node the modes have linearly growing 2-adic weights. Only tuples of total weight below the precision $p_t=\Theta(MD/u)$ are enumerated, and there are $\exp(\Theta(M/\sqrt u))$ of them. The packing lemma caps the number $u$ of valuation levels at $O(\log s)$. Superlinear weights would lower the count.
2. **The oracle.** The companion note [`../ecdlp-every-curve/`](../ecdlp-every-curve/) uses a unique-decomposition argument to show that parity (mod-2) queries suffice for relation finding. A parity contraction that avoids D.1's lifted precisions might be cheaper.
3. **The network size.** With $O(b)$ edges per query, independent of $m$, any $m\ge\sqrt{\log b}$ would give $2^{O(b/\sqrt{\log b})}$.

### 1.2 Status of every claim

- **Conditional premises.** No claim in this note is unconditional on the cited unrefereed texts:
  - OpenAI's Appendix D [OAI] for the engine and its interior;
  - Anthropic's engine [ANT];
  - Bochum's [BOC], Kaarelson's [KAA] and Liu–Zhang–Ren's [LZR] constructions for the ECDLP framing.

  OpenAI's Lean development covers only a weaker bound. Szeider [SZE] computed that the Appendix D algorithm is exhaustive search for every input with $n+m\le 2^{131071}$. Vandebroek [VAN] gives explicit constants for D.1. All results here are asymptotic and far beyond any real key size. No deployed system is affected.
- **Model-relative.** Each barrier is a theorem about a stated class of algorithms or networks. None is a lower bound for ECDLP, or for tensor contraction in general.
- **Labels.**
  - *We prove*: a paper proof given here.
  - *We compute*: an exact computation, with the script named.
  - *Open*, or *we conjecture*: we have no proof.

  No proof in this note is machine-checked, and no human referee has checked any of them.

### 1.3 Notation from Appendix D

We use the notation of [OAI, §§D.3–D.5]:

- packets of $L=2^a$ slots, and the interpolation scale $\alpha=2^{a+1}$. This $\alpha$ is unrelated to the engine rate $\alpha_E$.
- the grid $S=\{-L,\dots,L-1\}$, $C(T)=\prod_{q\in S}(T-q)$, and the Cauchy deformation $W_{xy}(T)=C(T)/\bigl(C'(0)(T-(y-x))\bigr)$ (D.7);
- nodes $t\in S\setminus\{0\}$, with $i=v_2(t)$ and $D=D_t=L/2^i$;
- $u$ retained valuation levels, $h=\lceil3M/u\rceil$, multiplicities $q_t=h\max(0,u-i)$, and precisions $p_t=p+8hD_t+8M(a+1)$ (Lemma D.5), so $p_t\ge24MD_t/u$;
- an interpolation value $\zeta\in\mathcal O$, a unit at active centres. D.1 fixes "an active $t$ and an interpolation value $\zeta\in\mathcal O$ for $z$" and sets $T=t+\alpha\zeta$. At $\zeta=0$ there are no crossing terms.
- modes $Z$ of weight $w_Z$, the budget $\sum_Zw_Z\beta_Z<p_t$ (D.14), and the recursion identity $F(t+\alpha\zeta)=\sum_\beta\prod_gZ_{g,\beta}\pmod{2^{p_t}}$ (D.16);
- $M$ wires in a call; $r=64$ groups; $\lambda=\lceil\log_2s\rceil$; maximum degree $\Delta\le\lceil s^{9/10}\rceil$; $D_{\rm arr}=r^{2a}$ pair labels in the packing Lemma D.3, whose load bound is $M/D_{\rm arr}+\sqrt{2M\Delta}$ per pair label, with $H_{\rm pad}\le3M/D_{\rm arr}$ padded slots per label;
- the packing conditions (D.6): $M\ge2D_{\rm arr}^2\Delta$, $M\ge LD_{\rm arr}$ and $2L\le\Delta$;
- the parameter conditions (D.5) at every active call: $u=\Theta_C(\lambda/2^d)$ at depth $d$, $\lambda^{4/5}\le u\le M$, $a\le4\varepsilon\lambda$, and $L,D_{\rm arr}\le s^{1/1000}$. Also $a_d\ge2u_d$, and $u=\lfloor\varepsilon\lambda\rfloor$ at the root.
- D.1's coefficient ring $A=\mathcal O[V]/(V^\ell)$, where $\mathcal O$ is an unramified extension of $\mathbb Z_{(2)}$. For $f=\sum_{j<\ell}c_jV^j\in A$ we write $v_2(f)=\min_jv_2(c_j)$.

---

## 2. Barrier 1: mode weights are at best linear

### 2.1 The model M

**Fixed.** These parts of D.1's proof stay as they are:

- Lemma D.3's labeling and packets, with $r=64$;
- the deformation (D.7) on $S$;
- the nodes, multiplicities and precisions of Lemma D.5 and (D.11);
- the grouping by the symbol in coordinate $i=v_2(t)$;
- the child construction of §D.4.6.

**Free: the mode expansion.** Fix an active node $T=t+\alpha\zeta$ with $\zeta\in\mathcal O^\times$. Take a packet $P$ whose two symbols differ in coordinate $i$, and a bit $\beta$. The crossing block $N=N_{P,\beta}$ has:

- rows: the real row slots $x$ of $P$ with $\mathrm{bit}_i(x)=\beta$;
- columns: the real column slots $y$ with $\mathrm{bit}_i(y)=\beta$;
- entries: $W_{xy}(T)\in\mathcal O$, taken modulo $2^{p_t}$.

A **linear mode scheme** is a family of modes $Z$. Each mode has integral linear forms $\varphi_Z(X)=\sum_y\Phi_{Z,y}X_y$ and row coefficients $\kappa_{x,Z}$, with entries in $A$, such that $N\equiv\kappa\Phi\pmod{2^{p_t}}$ row by row. Row-by-row exactness is what an expansion of each row factor separately needs, because two linear forms agree on all Boolean points only if their coefficients agree. The weight of $Z$ is
$$w_Z=\min_xv_2(\kappa_{x,Z})+\min_yv_2(\Phi_{Z,y}).$$
The scheme enumerates every tuple $\beta$ with $\sum_Zw_Z\beta_Z<p_t$ (uniform pruning). A per-row test is defined in Theorem 2.5. Pruning is always by these additive valuation tests.

**Members.** The model contains the *mode families* of the published schemes:

- OpenAI's power modes $\sum_j j^bX_y$;
- Vandebroek's Newton modes [VAN];
- per-tile or per-group basis changes;
- overcomplete families;
- the Smith basis of §2.5.

Their *declared* weights are lower bounds on the model's exact weights: $b+1$ for the power modes, and $1+b+v_2(b!)$ for the Newton modes. A smaller declared weight only enlarges the enumerated set, so Theorem 2.5 applies to them *a fortiori*. Modes are per packet, as in §D.4.6. Mixing packets cannot help, because $N$ is block-diagonal over packets.

### 2.2 Lemmas

**Lemma 2.1 (Cauchy–Binet majorization).** Suppose $N\equiv\kappa\Phi\pmod{2^p}$ with $N$ over $\mathcal O$ and $\kappa,\Phi$ over $A$. If some $k\times k$ minor of $N$ has valuation $d<p$, then the $k$ smallest weights of the scheme sum to at most $d$.

*Proof.* Specialize $V\mapsto0$. This is a ring map $A\to\mathcal O$. It fixes $N$ and cannot lower $v_2$, so we may assume that $\kappa$ and $\Phi$ lie over $\mathcal O$. Modulo $2^p$ the minor equals $\sum_{|J|=k}\det\kappa[R,J]\det\Phi[J,C]$. Each term has valuation at least $\sum_{Z\in J}w_Z$, which is at least the sum of the $k$ smallest weights. If that sum exceeded $d$, the minor would vanish modulo $2^{d+1}$. That is false. $\square$

**Lemma 2.2 (matching form).** In the setting of Lemma 2.1, put $c(x,Z)=v_2(\kappa_{x,Z})+\min_yv_2(\Phi_{Z,y})\ge0$. If the minor on rows $R$ and columns $C$ has valuation $d<p$, then there are $k$ modes $J$ and a bijection $\sigma:R\to J$ with $\sum_{x\in R}c(x,\sigma(x))\le d$.

*Proof.* Some term $\det\kappa[R,J]\det\Phi[J,C]$ has valuation at most $d$. By Leibniz, some bijection $\sigma$ has $\sum_xv_2(\kappa_{x,\sigma(x)})\le v_2\det\kappa[R,J]$. Also $v_2\det\Phi[J,C]\ge\sum_{Z\in J}\min_yv_2(\Phi_{Z,y})$. $\square$

**Lemma 2.3 (Cauchy valuation).** Fix a crossing block, a unit $\zeta$, and a residue class $r$ modulo $2^{i+1}$ with $\mathrm{bit}_i(r)=\beta$. Take row slots $x=r+2^{i+1}m$ for $m\in\mathcal M_r$ and column slots $y=r+2^{i+1}m'$ for $m'\in\mathcal M_c$, with $|\mathcal M_r|=|\mathcal M_c|=k$. Write $V(\mathcal M)=\sum_{m<m'\in\mathcal M}v_2(m-m')$. Then
$$v_2\det N[\mathcal M_r,\mathcal M_c]=k(a-i)+k^2+V(\mathcal M_r)+V(\mathcal M_c).$$
Each edge occupies the same slot at both ends [OAI, Lemma D.3(1)], so in a full or partial packet the real rows and real columns of a class coincide. For principal minors, therefore, $\mathcal M_r=\mathcal M_c$. Now take a union of such principal minors over several classes $r$ of one block. Its valuation is the sum of the per-class valuations.

*Proof.* $W_{xy}(T)=\frac{C(T)}{C'(0)}\cdot\frac1{T+x-y}$. The scalar has valuation exactly $a+1$, because only the factor $q=t$ carries $\alpha\zeta$ and $v_2(C'(t))=v_2(C'(0))$ (proof of Lemma D.4). With $X_x=T+x$ and $Y_y=y$, Cauchy's formula gives
$$\det\Bigl[\frac1{X_x-Y_y}\Bigr]=\frac{\prod_{x<x'}(X_{x'}-X_x)(Y_x-Y_{x'})}{\prod_{x,y}(X_x-Y_y)}.$$
Each pair factor equals $(X_x-X_{x'})(Y_{x'}-Y_x)$, so this agrees with the other common form. In one class, $v_2(x-x')=i+1+v_2(m-m')$, and $v_2(T+x-y)=v_2(t+2^{i+1}(m-m'))=i$, because $v_2(\alpha\zeta)=a+1>i$. Adding up, the valuation is $k(a+1)+2(i+1)\binom k2+V(\mathcal M_r)+V(\mathcal M_c)-ik^2$, which equals the formula.

For two classes $r\ne r'$ of one block, both residues have bit $i$ equal to $\beta$. They therefore differ only in bits below $i$, so $0<|r-r'|<2^i$. Then $v_2(x-x')=v_2(r-r')<i$ and $v_2(t+x-y)=v_2(r-r')$. Each pair of classes adds $2k_rk_{r'}v_2(r-r')$ through the two Vandermonde products and removes the same amount through the denominator. $\square$

### 2.3 The cap and the lower bound

**Theorem 2.4 (prefix cap in a full packet).** Suppose all $L$ slots of the packet are real. Then the crossing block of each class has elementary divisors exactly
$$e_k=(a+1-i)+2(k-1)+2v_2((k-1)!),\qquad k=1,\dots,D/2.$$
Consider the whole block of a source group (one packet, one bit, $2^i$ classes) at an active node of D.1's recursion, and any linear mode scheme. For every $k$ up to the rank of the block, the sum of the $k$ lightest weights is at most the sum of the $k$ smallest entries of the list made of $2^i$ copies of $(e_k)$. So, in prefix sums, weights grow at most linearly, with slope at most $4+o(1)$ per tile. Modes beyond the rank are unconstrained; they can be heavy, and they do no harm.

*Proof.* Every square minor of a Cauchy matrix is a Cauchy determinant. By Lemma 2.3, the least $k\times k$ minor valuation of one class is $d_k=k(a-i)+k^2+2\sum_{l<k}v_2(l!)$. The reason: $k$ distinct integers have Vandermonde product divisible by $\prod_{l<k}l!$, with equality for $\{0,\dots,k-1\}$. Over a discrete valuation ring the elementary divisors are $e_k=d_k-d_{k-1}$. For the whole block, unions of consecutive-index principal minors across classes add (Lemma 2.3). The prefix sums of the $2^i$-copy list are therefore minor valuations.

Lemma 2.1 needs these valuations below $p_t$. Every minor used has valuation at most the full-block value, which is at most $2^i\bigl(\tfrac D2(a-i)+\tfrac{D^2}4+2\sum_{l<D/2}v_2(l!)\bigr)\le\tfrac L2(a+D)$. At an active node, $p_t\ge8M(a+1)+24MD/u$. By (D.6), $M\ge LD_{\rm arr}$, and $D_{\rm arr}=r^{2a}\ge u$, so both $La/2<8M(a+1)$ and $LD/2<24MD/u$ hold. $\square$

The one-class closed form is a classical Cauchy-determinant computation, and it appeared earlier in [INT-S] (Section 7). Theorem 2.4 is proved only for **full** packets. For padded and clustered packets, linear growth is only computed (§2.5). Theorem 2.5 does not use Theorem 2.4. We compute that the Smith basis attains the whole-block cap at $a=6$ and $a=7$; we have no proof for general $a$.

**Theorem 2.5 (no gain in $\alpha_E$ inside model M).** Let $s\ge s_0$. Take any active node $t$ of any active call of D.1's recursion with $M$ wires. Such calls satisfy (D.5) and (D.6). D.1 evaluates each active centre at distinct residue lifts $\zeta$, which may include $\zeta=0$ (no crossing terms); every active centre also has unit values $\zeta\in\mathcal O^\times$. At each unit value, every linear mode scheme enumerates at least $2^{1.8M/\sqrt u}$ tuples. This holds for the uniform test (D.14). It also holds for any finer test that charges each row its own cost $c(x,Z)$ along an assignment of mode copies to rows. At the root $u=\lfloor\varepsilon\lambda\rfloor$. So, inside model M, the recursion visits $2^{\Omega(M/\sqrt{\log s})}$ tuples on every network whose root call is active. When $M=\Theta(s)$, this matches the exponent of D.1's upper bound.

*Proof.*

1. *Most edges cross.* By Lemma D.3, every pair label carries at most $M/D_{\rm arr}+\sqrt{2M\Delta}$ edges. Pairs with equal symbols in coordinate $i$ fill $D_{\rm arr}/r$ labels. By (D.6), $D_{\rm arr}\sqrt{2M\Delta}\le M$. So at most $2M/r=M/32$ edges have equal symbols, and at least $31M/32$ edges are crossing.
2. *Dense crossing classes.* Each of the $D_{\rm arr}$ labels has at most $H_{\rm pad}\le3M/D_{\rm arr}$ slots, so there are at most $3M$ slots. A *class* is a (packet, residue mod $2^{i+1}$) pair with $D/2$ slots. Call a crossing class *good* if at least $D/16$ of its slots are real (density $\delta=1/8$). Non-good classes hold fewer than $\frac18\cdot3M=3M/8$ real slots. An edge's slot lies in exactly one class. So good crossing classes hold at least $31M/32-3M/8\ge M/2$ edges. Their number $G$ satisfies $M/D\le G\le6M/D$.
3. *A spread subset.* A class has $n=D/2=2^{a-i-1}$ slots, indexed by $m\in\{0,\dots,n-1\}$. Let $X$ be its real index set, with $|X|\ge n/8$ and $|X|\ge2$. For $2^e\le n$, a residue class mod $2^e$ in $\{0,\dots,n-1\}$ has exactly $n/2^e$ elements. Draw two distinct elements of $X$ uniformly at random. Then, for $2^e\le n$, $P[2^e\mid m-m']\le(\min(|X|,n/2^e)-1)/(|X|-1)$. For $2^e>n$ this fraction can be negative and is not used: there $P[2^e\mid m-m']=0$, because $0<|m-m'|<n$. The bound is at most 1 for $e\le3$. For $e\ge4$ with $2^e\le n$ it is at most $(8|X|/2^e-1)/(|X|-1)\le2^{3-e}$. So $\mathbb E\,v_2(m-m')=\sum_{e\ge1}P[2^e\mid m-m']\le3+1=4$. A uniformly random $k$-subset therefore has $\mathbb E\,V\le4\binom k2$, and some $k$-subset has $V\le4\binom k2\le5\binom k2$. By Lemma 2.3 its principal minor has valuation at most $k(a-i)+6k^2$. We keep the safe constant 5 from the earlier draft; with 4 the final constant would be about $2.0$.
4. *One large minor.* Let $R^*=C^*$ be the union of these subsets over the $G$ good crossing classes, so $|R^*|=K=Gk$. The call's crossing matrix is block-diagonal over (packet, bit), and Lemma 2.3's union formula applies inside a block. So $v_2\det N[R^*,C^*]\le G(k(a-i)+6k^2)\le7Gk^2<p_t$ for $k=\lfloor\sqrt{p_t/(7G)}\rfloor-1$, using $a-i\le k$ (step 7).
5. *$2^K$ surviving tuples.* Lemma 2.2 gives $K$ modes and a bijection $\sigma:R^*\to J$ of total cost below $p_t$. For each subset $R'\subseteq R^*$, the square-free monomial $\prod_{x\in R'}Z_{\sigma(x)}$ has an assignment of cost below $p_t$, so it passes the per-row test. Its uniform weight is no larger, so it also passes (D.14). The $2^K$ monomials are distinct, and each row carries at most one mode copy. Modes are per packet, so $\sigma$ maps each row to a mode of its own block.
6. *Size of $K$.* $K\ge\sqrt{Gp_t/7}-2G\ge\sqrt{24/7}\,M/\sqrt u-12M/D$, using $G\ge M/D$, $p_t\ge24MD/u$ and $G\le6M/D$. Here $\sqrt{24/7}\approx1.85$, and $12M/D=o(M/\sqrt u)$ because $D\ge2^{u+1}$ ($a\ge2u$, $i<u$).
7. *Side conditions.* By (D.5), $u\ge\lambda^{4/5}\to\infty$ at every active call. We need $k\le D/16$, so that the subsets exist; this holds because $k=O(D/\sqrt u)$, from $p_t=O(MD/u)$ and $G\ge M/D$. We also need $k\ge a-i$; this holds because $k\ge D\sqrt{4/(7u)}-2$ (from $G\le6M/D$) with $D\ge2^{u+1}$, while $a\le4\varepsilon\lambda\le u^{O(1)}$. Both hold for $s\ge s_0$. $\square$

**Corollary 2.6 (certified ECDLP exponent, inside model M).** The randomized ECDLP exponent certified by D.1's reduction and enumeration stays at $b/(\log b)^{1/4}$ under any re-choice of linear modes, with additive valuation pruning (uniform or per row) and with the packing, nodes and $p_t$ fixed. This concerns the exponent that this fixed reduction and enumeration certify. It says nothing about the true complexity of the ECDLP instances.

### 2.4 Scope of the constant, and a failed transfer

The constant $1.8$ belongs to **D.1's own schedule only**: the packing with $r=64$, $p_t\ge24MD/u$, and $D\ge2^{u+1}$. An earlier draft claimed a transfer to any schedule with two properties: (i) $p_t\ge c_1MD/u$, and (ii) at least $c_2M$ crossing edges in classes of density at least $\delta$. That claim is **false**, because the two conditions omit the scale needed to choose $k$. The reviewer Astra gave a counterexample:

- take $D=2$, dense crossing classes, and $p_t=\Theta(M/u)$;
- one mode per crossing column gives $O(M)$ modes of weight at least one;
- then at most $2^{O((M/u)\log u)}$ tuples are affordable.

D.1 excludes this regime through $D\ge2^{u+1}$. Vandebroek's full algorithm [VAN] uses $r=17$ groups and its own precision schedule. Only his mode family belongs to model M; his algorithm as a whole is outside the numerical claim.

### 2.5 Computations (we compute)

All arithmetic is exact: Python `fractions`, standard library only. The scripts are in `scripts/modes/`.

- **`smith_profile.py`** builds $W(t+\alpha\zeta)$ from (D.7) with $\zeta=1$. It computes 2-adic elementary divisors by complete minimal-valuation pivoting.
  - At $a=6$, $u=5$ and at $a=7$, $u=6$ (blocks up to $64\times64$), every tested node has class-block divisors exactly $e_k$. Four nodes per level were tested, at every level $i<u$. Example, $a=6$, $i=0$: $7,9,13,15,21,23,27,29,37,\dots,121$.
  - The whole source-group block has exactly the $2^i$-copy list at $a=6$ (every $i\le4$) and at $a=7$ (every $i\le5$), for the first node of each level.
  - The published bases have exact minimum weights $(a+1-i)+b$ for power modes (slope 1) and $(a+1-i)+b+v_2(b!)$ for Newton modes (slope about 2). Smith modes have slope about 4.
- **`padded_check.py`.** Random real-slot sets of density $2/3$ and $1/3$, and a clustered set: every computed profile stays linear. This is evidence only; Theorem 2.4 covers full packets.
- **`subset_bound_check.py`.** On the tested sets, the mean pairwise valuation in step 3 is at most $\log_2(1/\delta)+1$.
- **`tuple_counts.py`.** Exact tuple counts $N(p)=\#\{\beta:\sum w\beta<p\}$ for $V$ identical tiles, with weight profiles truncated at rank 32. In the tested range ($p\le4000$) the three realizable profiles follow the $\sqrt{Vp}$ law, with constants ordered as predicted. A hypothetical quadratic profile follows $V^{2/3}p^{1/3}$. Because the Smith profile is truncated at rank 32, $\ln N/\sqrt{Vp}\to0$ for fixed $V$ as $p\to\infty$. So these counts describe a finite range only.

**By-product (a prediction, not a theorem).** The Smith basis of each (packet, source group) block is a legal mode family, and §D.4.6 is unchanged. Suppose the whole-block spectrum equals the $2^i$-copy list, which we computed only at $a=6,7$. Suppose also that the rank grows with the precision as in D.1's regime. Then the partition estimate's leading constant would halve against the power basis and improve by $\sqrt2$ on the Newton basis. Neither hypothesis is proved here, and no exponent changes.

### 2.6 Exits from model M

1. **Pruning by exact cancellation**: dropping monomials whose coefficients cancel modulo $2^{p_t}$ across assignments, or vanish for the given tensors.
2. **Other deformations.** The proof uses that the crossing block is a Cauchy matrix.
3. **Non-linear modes**: polynomials in the column bits.
4. **Smaller precision $p_t$.** The count is at least $2^{\sqrt{Mp_t/(7D)}-O(M/D)}$, so a gain needs $p_t\ll MD/u$. That is a change to the taper and to Lemma D.5. Section 3 records why D.1-shaped recovery cannot simply lower $p_t$.
5. **Larger $u$**, which needs a new packing lemma.
6. **Confluent kernels** (higher-order poles). Lemma 2.1 still applies; Lemma 2.3 does not.

Ramified coefficient rings are not an exit: every valuation scales by the ramification index.

---

## 3. Parity in D.1's shape: a reproduction and extension of known results

> **Most of this section is prior work.** Notes of the public repository `1337isnot1337/integer-factoring`, dated 2026-10-30 and 2026-10-31, contain the following (Section 7 gives the exact references):
> - the tapered witness of Lemma 3.3 and its consequence on D.1's admissible polynomial lattice [INT-H];
> - parity-versus-count thresholds showing that parity needs about the same precision as the count [INT-D];
> - single-packet binary networks whose local data vanish to high precision [INT-A, INT-T]. These are stronger than our Lemma 3.1 inside one packet.
> - finite certificates that one $L=8$ packet with a fixed binary row tensor realizes the tapered witnesses at full wire scale $M=8$, for $u=1,2,3$ [INT-8]. This is membership in the span used in Proposition 3.4.
>
> We restate the obstruction in one model and add: Corollary 3.2; the remark that additive recovery needs only the span of real networks (Proposition 3.4); its fixed-$L$ propagation to any number of packets (Corollary 3.5); the fixed-$L$ bound for any aggregate recovery map (Proposition 3.6, due to the reviewer Astra); and the alternatives of §3.5.

### 3.1 The model

- A **D.1-shaped parity recurrence** keeps D.1's packets, the deformation, the grid, the nodes, the mode expansion and the children $Z_{g,\beta}$ of (D.16). It may change the multiplicities $q_t$, the precisions $p_t$ (down to $p_t=1$), and the recovery map, with the aim of returning $Z\bmod2$.
- (D.16) is exact. So the children at precision $p_t$ give exactly the **aggregates** (jets) $F(t+\alpha z)\bmod2^{p_t}$ to order $q_t$. We use only aggregates. We make no claim about recovery maps that read individual children.
- A recovery map is **additive** if it is a group homomorphism, into $\mathbb Z/2$ (or $\mathbb Z/2^p$), on the subgroup of jet data generated by attainable inputs.
- *When recovery is additive.* Let $J$ be the finite-precision jet map, $F\mapsto\bigl(F(t+\alpha z)\bmod(2^{p_t},z^{q_t})\bigr)_t$. Let $f(F)=F(0)\bmod2$. Let $\Lambda_{\rm gen}$ be the polynomial lattice generated by the attainable inputs (for networks, this is $\Lambda_{\rm net}$ of Proposition 3.4). Both $J$ and $f$ are additive on $\Lambda_{\rm gen}$. The hypothesis we need is
  $$\ker J\subseteq\ker f\quad\text{on }\Lambda_{\rm gen}.$$
  Under this hypothesis, $f$ induces a homomorphism on the data group $J(\Lambda_{\rm gen})$. Any recovery map that is correct on the attainable inputs agrees with that homomorphism on their data. So it can be replaced by an additive map with the same outputs on attainable inputs.
- *Correctness on attainable inputs alone does not give additivity.* Example (due to Astra): take the even-coordinate-sum lattice in $\mathbb Z^3$, with $f(v)=\sum_iv_i/2\bmod2$, which is additive there. Take the attainable inputs $000,110,101,011$ (vectors of $\mathbb Z^3$), and read their coordinates mod 2. Half the sum of the displayed bits recovers $f$ on all four. But $110+101=011$ in the data group, and all three outputs are 1, so this map is not a homomorphism on the generated data subgroup. Here the hypothesis fails: $(2,0,0)$ lies in $\ker J$ but not in $\ker f$.
- *Hermite-type rules.* Hermite and interpolation rules such as D.9 and D.1's own recovery apply fixed rational multipliers to the jet coefficients. These multipliers may have even denominators. We invoke D.9 only at precisions where its guarantee holds on the whole lattice $\Lambda_{\rm gen}$. There the data determine $f$ on $\Lambda_{\rm gen}$, so $\ker J\subseteq\ker f$ holds and the rule is additive. (Applying a $\mathbb Z_{(2)}$-linear combination of the coordinates and reducing mod 2 would use only the coordinates mod 2; Corollary 3.2 rules that out.)
- Proposition 3.4 assumes additivity as a hypothesis. Its proof does not use this paragraph, so it stands as stated.

### 3.2 Mod-2 data carry no parity

**Lemma 3.1 (we prove).** Let $G_1(T)=\prod_{s\in S\setminus\{0\}}(s-T)/s=C(T)/(T\,C'(0))$. This is the diagonal entry $W_{xx}(T)$. Then $G_1(0)=1$ and $\deg G_1=2L-1$. For every $t\in S\setminus\{0\}$ with $i=v_2(t)$, all coefficients of $G_1(t+\alpha z)\in\mathbb Q[z]$ lie in $2^{a+1-i}\mathbb Z_{(2)}$.

*Proof.* Write
$$G_1(t+\alpha z)=\frac{-\alpha z}{t}\cdot\Bigl(\prod_{s\ne0,t}\frac{s-t}{s}\Bigr)\cdot\prod_{s\ne0,t}\Bigl(1-\frac{\alpha z}{s-t}\Bigr).$$
Individual factors $(s-t-\alpha z)/s$ can have non-integral constant terms; for example $s=-L$, $t=1$ gives $(L+1)/L$. So we extract the scalar product first. It has valuation $\sum_{s\ne0,t}[v_2(s-t)-v_2(s)]=v_2(C'(t))-v_2(C'(0))=0$. Each normalized factor $1-\alpha z/(s-t)$ is integral, since $v_2(\alpha/(s-t))\ge1$. The first factor has valuation $a+1-i$. $\square$

**Corollary 3.2 (a network pair in any packing; we prove).** Take a packing and a packet containing an edge $e$ with slot $x$. On the graph of any network with that packing, define two networks $G^\pm$ whose tables are products of single-port pins, as follows:

- pin both ends of every edge outside $e$'s packet to 0;
- in $e$'s packet, pin $e$'s row port to 1, and pin $e$'s column port to 1 for $G^+$ or to 0 for $G^-$;
- pin the packet's other column ports to 0, and leave its other row ports unconstrained.

Then $Z(G^+)=1$ and $Z(G^-)=0$. Each unconstrained row contributes $\ell_0+\ell_1=1$. So $F_{G^+}=W_{xx}\cdot F_{\rm rest}$ with $F_{\rm rest}(t+\alpha z)$ integral (D.1's integrality lemma), while $F_{G^-}=0$. By Lemma 3.1, the D.16 aggregates of $G^+$ and $G^-$ agree modulo $2^{a+1-i}$ at every node, and in particular modulo 2.

We claim this only for aggregates. Realizing the pair using only the pins that Bochum's fixed gadgets allow is **open**. We compute (`net_lattice.py`, `net_index.py`) that mod-2 data never determine $F(0)\bmod2$ on the span of real networks ($v^*=0$), in all 18 packing and schedule cases tested.

### 3.3 The lift

**Lemma 3.3 (tapered witness; prior work [INT-H], restated with its proof).** Let $1\le u'\le a$ and $M\ge u'$. Set $c=\lfloor M/u'\rfloor\ge M/(2u')$, $q'(i)=c\,(u'-i)^+$, $q'_t=q'(v_2(t))$, and $G_{q'}(T)=\prod_{t\in S\setminus\{0\}}((t-T)/t)^{q'_t}$. Then:

1. $G_{q'}(0)=1$, and $\deg G_{q'}=cL(2u'-2+2^{1-u'})\le M(2L-1)=N$, because $L(2-2^{1-u'})\ge2^{u'}\ge u'$.
2. At $t=0$, every factor of $G_{q'}(\alpha z)=\prod_s(1-\alpha z/s)^{q'_s}$ is integral, since $v_2(\alpha/s)\ge1$. At every grid point $t\ne0$, with $i=v_2(t)$, every coefficient of $G_{q'}(t+\alpha z)$ has valuation at least
$$\ell_t=(a+1-i)q'_t+D_t\sum_{j=1}^{a-i}\frac j{2^j}\bigl(q'(i)-q'(i+j)\bigr)\ \ge0.$$
This is (D.10) of [OAI] with $q'$ in place of $q$. Also $G_{q'}(t+\alpha z)$ is divisible by $z^{q'_t}$. So $G_{q'}$ lies in the admissible lattice
$$\Lambda=\{F\in\mathbb Q[T]:\deg F\le N,\ F(0)\in\mathbb Z_{(2)},\ F(t+\alpha z)\in\mathbb Z_{(2)}[z]\ \forall t\in S\}.$$
3. For $i<u'$, the $j=1$ term alone gives $\ell_t\ge cD_t/2\ge MD_t/(4u')$.

Consequently, take any multiplicities $q$ on nodes of valuation below $u'$ and any precisions $p_t$. Any recovery map, additive or not, that returns $F(0)\bmod2$ correctly on $\Lambda$ from these jets needs some node with both $q_t>q'_t$ and $p_t>\ell_t\ge MD_t/(4u')$.

*Proof of the consequence.* At a node with $q_t\le q'_t$, the jet of $G_{q'}$ modulo $z^{q_t}$ is zero. At a node with $p_t\le\ell_t$, the jet is zero modulo $2^{p_t}$. If every node falls under one of these two cases, then $G_{q'}$ and $0$ are both in $\Lambda$, have the same data, and have $F(0)=1$ and $0$. $\square$

We compute an exact check of the valuation bound (`lemma_check.py`): it holds with equality at every grid point in the six tested cases. D.1 uses about $24MD_t/u$.

**Proposition 3.4 (additive recovery sees only the span of real networks; we prove).** Fix a packing. Let $\Lambda_{\rm net}$ be the $\mathbb Z$-span of the deformed polynomials of all networks with that packing and arbitrary 0/1 tables. Suppose an additive recovery map is correct on all such networks. Then it is correct on $\Lambda_{\rm net}$ and on $\Lambda_{\rm net}\otimes\mathbb Z_{(2)}$, because odd denominators are invertible on the data group $\prod\mathbb Z/2^{p_t}$. So any $F\in\Lambda_{\rm net}\otimes\mathbb Z_{(2)}$ with $F(0)$ odd and zero data refutes the map.

We do **not** claim that every element of $\Lambda_{\rm net}$ is a difference of two binary networks; that is not needed. Non-additive maps would need a two-network realization, which is **open** for packet length growing as in D.1 (at fixed $L\in\{4,8\}$, Proposition 3.6 gives one).

**Corollary 3.5 (fixed packet length; we prove from computed or prior certificates).** Fix $L$. Suppose a one-packet tapered witness $G_1$, for $M=L$ wires, lies in the one-packet module $\Lambda_{\rm net}\otimes\mathbb Z_{(2)}$. Then for every number $P$ of full packets of length $L$, the power $G_1^P$ lies in the $P$-packet module. The reason: write $G_1=\sum_jc_jN_j$ with $c_j\in\mathbb Z_{(2)}$ and one-packet network polynomials $N_j$. Then $G_1^P=\sum_{j_1,\dots,j_P}\bigl(\prod_pc_{j_p}\bigr)\prod_pN^{(p)}_{j_p}$, where $N^{(p)}_{j}$ is $N_j$ placed in packet $p$. Each cross term $\prod_pN^{(p)}_{j_p}$ is the polynomial of one $P$-packet network, namely the disjoint-packet product of the chosen one-packet networks, so it is a generator. The power $G_1^P$ is a tapered witness with slope $Pc_1$ for $M=PL$ wires: it has the form of Lemma 3.3 with $q'(i)=Pc_1(u'-i)^+$. The slope $Pc_1$ need not equal Lemma 3.3's $c=\lfloor M/u'\rfloor$. For example, $L=8$, $u'=3$ and $P=3$ give $Pc_1=6$, while Lemma 3.3 prescribes $\lfloor24/3\rfloor=8$. In every certified case below $Pc_1\ge M/(2u')$, so the $j=1$ term still gives $\ell_t\ge MD_t/(4u')$ (Lemma 3.3, part 3). So additive D.1-shaped recovery on networks with full packets of length $L$ needs $p_t\gtrsim MD_t/u'$ at some node, for all $M$. The one-packet hypothesis holds in two cases:

- $L=4$: we computed it with $c_1=1$, $u'=2$ (`net_member.py`), and also directly for 2 and 3 packets;
- $L=8$: [INT-8] certifies it for $u=1,2,3$, with $c_1=\lfloor8/u'\rfloor=8,4,2$.

The certified schedules are therefore $q'(i)=Pc_1(u'-i)^+$ with $(L,u',c_1)\in\{(4,2,1),(8,1,8),(8,2,4),(8,3,2)\}$, that is, slopes $P$, $8P$, $4P$ and $2P$.

**Proposition 3.6 (fixed packet length, any aggregate recovery map; we prove; due to the reviewer Astra).** Take $P$ full packets of length $L$, so $M=PL$. In each packet, apply Corollary 3.2's pins to one edge $e_p$. Call this network $G^+$. Flip the column pin of one distinguished $e_{p_0}$ to get $G^-$, which has the same graph. Then $Z(G^+)=1$, $Z(G^-)=0$, $F_{G^+}=G_1^P$ (with $G_1=W_{xx}$ of Lemma 3.1, the same in every packet), and $F_{G^-}=0$. By Lemma 3.1, every jet coefficient of $F_{G^+}$ at a node of level $i$ is divisible by $2^{P(a+1-i)}$. So **any** recovery map from the aggregates, additive or not, needs some node with $p_t>P(a+1-i)=M(a+1-i)/L$. For $L\in\{4,8\}$ and $i<u'\le a$, one has $16u'(a+1-i)2^i\ge L^2$, so $P(a+1-i)\ge MD_t/(16u')$. At these fixed lengths, then, any aggregate recovery map needs precision of order $MD_t/u'$ at some node, for every $M$.

For growing $L$, the bound $M(a+1-i)/L$ is far below $MD_t/u'=ML/(2^iu')$. So this pair does not settle D.1's asymptotic regime.

**Open.** In D.1's asymptotic regime the packet length grows ($a=\Theta(\log s)$). Two questions are open there. (i) Is the precision $MD_t/u'$ needed on real networks, for additive or for arbitrary aggregate recovery? (ii) Does the tapered witness lie in the span of real networks? Also open: Bochum's fixed gadgets, recovery that reads individual children, and pruned enumeration.

**Further computations (`net_index.py`, `net_member.py`; we compute).** On the 1/8 grid, the least tested $\kappa$ with $p_t=1+\lceil\kappa D_t\rceil$ is the same on $\Lambda_{\rm net}$ and on $\Lambda$ in four cases: $5.625$, $12.125$, $24.375$ and $18.625$. Each value is the least grid point that passes; real values slightly below it give the same integer precisions. The least uniform precision is also the same for full packets: $17$ (one packet) and $35$ (two packets) at $L=4$, and $51$ (one packet) at $L=8$. Sparse packets need slightly less: 12 vs 13, 24 vs 26, 29 vs 33, 36 vs 39. Also $\Lambda_{\rm net}\ne\Lambda$, with 2-adic indices $2^{74}$, $2^{285}$ and $2^{759}$.

**Cost at the forced node (we prove, under stated conditions).** Suppose the forced node has $p_t\gtrsim MD_t/u'$, and suppose the recursion enumerates D.1's tuples (D.14). Then the node costs at least $2^{\Omega(M/\sqrt{u'})}$ tuples, provided two conditions hold:

- $a\ge u'+O(\log u')$, which D.1's $a_d\ge2u_d$ supplies;
- a constant fraction of packets has unequal symbols in each active coordinate.

With the packing cap $u'=O(\log s)$ this is D.1's exponent. Theorem 2.5 shows that re-choosing linear modes does not lower it.

### 3.4 Computations on toy decomposition networks (we compute)

`net_test.py` uses toy decomposition networks on $y^2=x^3+2x+2$ over $\mathbb F_{17}$ (order 19), with every pinned prefix: 765 networks in total.

| Candidate | Outcome |
|---|---|
| D.9 with exact jets (harness check) | correct on 765/765 |
| D.9 with jets mod $2^{p_t}$ at D.1's $p_t$ | parity correct on 765/765 |
| D.9 with children mod 2 (no lift) | wrong or non-integral on 40/127, 47/127 and 177/511 networks |
| Any recovery from mod-2 jets (`hermite_lattice.py`, full lattice $\Lambda$) | $v^*=0$ in every case |
| Least tested $\kappa$ on the 1/8 grid with $p_t=1+\lceil\kappa D_t\rceil$ (full lattice; 13 distinct triples $(a,u,M)$ with $a\le4$, from the 15 rows of `latticeA_out*.txt`, where $(3,3,2)$ and $(3,3,4)$ appear twice) | $1.625$ to $5.625$, which is $2.6$ to $4.1$ times $M/u'$; D.1's $8h$ is $5.8$ to $9.9$ times larger |

The script's "Lemma A pair" lines are an **aggregate** test. The parent polynomial's jets are compared after multiplying by the extra diagonal factor. The positive sides have counts $Z(G^+)=3$, $4$ and $14$, so only the first pair (count 3) separates parity.

### 3.5 Other candidate recurrences (observations)

These are observations, checked by computation (`extra_tests.py`). They are not lower bounds.

- **Characteristic 2.** Put the slots in an $\mathbb F_2$-subspace of $\mathbb F_{2^e}$ and use its additive polynomial. Hermite recovery then loses nothing. But the order-$z$ crossing coefficient matrix has full rank: 2, 4 and 8 at $a=2,3,4$. So the 2-adic smallness that D.1 uses to truncate the mode expansion is absent. We did not prove an exponential monomial count for any specific recovery, because jet truncation (modulo $z^q$) can kill products.
- **$V$-adic deformation** over $\mathbb F_2[V]/(V^\ell)$. Polynomials of degree at most $a$ form a residue system with the same valuation counts, so (D.10) holds unchanged, and the loss moves to $V$-adic precision. At $a=6$, $u=5$, $M=5$ we computed losses of 936, 408, 162, 54 and 12, equal to the 2-adic loss at every level.
- **Involutions.** Slot swaps on a common box give a parity identity only where parity carries no information. Independent boxes, which isolation needs, are odd in 145 of 300 tested cases.
- **Separators.** Summing over a separator of $w$ wires is exact mod 2 with no lift, at cost $2^w$. We did not analyse separator widths of decomposition networks, so this is not a barrier.
- **Another small modulus $q$.** A $q$-adic D.1 has the same structure. We conjecture the same obstruction.

### 3.6 Scope

| Claim | Status |
|---|---|
| Mod-2 aggregates never determine parity, in every packing, for networks with arbitrary 0/1 tables | **Proved** (Corollary 3.2); stronger single-packet versions are prior work [INT-A, INT-T] |
| Any recovery on $\Lambda$ needs $p_t\gtrsim MD_t/u'$ at some node | **Proved**; prior work [INT-H] |
| Any aggregate recovery map on networks with full packets of fixed length $L\in\{4,8\}$ needs $p_t\gtrsim MD_t/u'$ at some node, for all $M$ | **Proved** (Proposition 3.6, a pinned pair due to Astra) |
| A tapered witness with slope $Pc_1$ lies in the span of real networks with $P$ full packets of fixed length $L\in\{4,8\}$, for all $P$ | **Proved** from finite certificates (Corollary 3.5), for the certified schedules $(L,u',c_1)=(4,2,1)$ (ours) and $(8,1,8),(8,2,4),(8,3,2)$ (prior [INT-8]) |
| Packet length growing as in D.1: the precision bound on real networks, or membership of the tapered witness | **Open** |
| Bochum's fixed gadgets; child-reading recovery; pruned enumeration | **Open** |
| Effect on the ECDLP exponent | none shown |

---

## 4. Barrier 3: partial sums force many wires in local models

### 4.1 Model

**Boolean tensor network over a field $\mathbb F$.**

- A finite multigraph with internal edges $E_{\rm int}$.
- Open edges $X=X_1\sqcup\dots\sqcup X_m$; block $i$'s open edges carry its index $x_i\in\{0,1\}^{k_i}$.
- Each edge carries one bit. Each vertex has a table $T_v:\{0,1\}^{\delta(v)}\to\mathbb F$.
- The value is $W(x)=\sum_\sigma\prod_vT_v$.

**Instance.**

- Public data $\mathcal D=(p,E,m,k)$ and a target $R$. The curve $E$ has prime order $r$, and $b=\log_2r$.
- Block seeds $\mathrm{seed}_i$. An index $x_i$ names a point $P_i(\mathrm{seed}_i,x_i)$, or is invalid.
- $\mathrm{Sol}=\{x:\text{all indices valid},\ P_1+\dots+P_m=R,\ \mathrm{gen}(P_1,\dots,P_m)\}$. Here $\mathrm{gen}$ is an optional genericity predicate on the decoded point tuple alone; it does not depend on seeds or index representations. Kaarelson's conditions are of this form.

**Properties.**

- *Support-exact:* $W(x)\ne0$ in $\mathbb F$ if and only if $x\in\mathrm{Sol}$.
- *Seed-uniform:* the graph and the attachment of open edges do not depend on the seeds.
- *Seed-local:* each vertex has a home $h(v)\in\{0,\dots,m\}$. Its table depends on $\mathcal D$ and $R$, and also on $\mathrm{seed}_i$ when $h(v)=i\ge1$. Let $V_i=\{v:h(v)=i\}$.
- *R-oblivious:* tables outside one designated group do not depend on $R$.

**Index model.** In 2026/3020's Stage II [LZR] and in the counting task BCD (§4.4), the free bits are $k$-bit indices, about $b$ in total. Bochum's Lemma 11 network [BOC] instead exposes coordinates, so its $\Theta(mb)$ size is trivial.

### 4.2 Theorems

**Lemma 4.1 (cut rank; standard).** Let $U$ be a vertex set, and $C$ the internal edges with exactly one end in $U$. Index rows by $(\xi,x_U)$, where $\xi$ ranges over any set of choices of the tables inside $U$. Index columns by $(\eta,x_{\rm out})$, where $\eta$ ranges over choices of the tables outside $U$. Then the value matrix has rank at most $2^{|C|}$.

*Proof.* $W=\sum_{\sigma_C}L_\xi(x_U,\sigma_C)B_\eta(\sigma_C,x_{\rm out})$. $\square$

This is the usual flattening bound; Tulsyan [TUL] uses it for engine barriers.

**Theorem 4.2 (seed-local barrier, any topology; we prove).** Take a network that is seed-uniform, seed-local and support-exact over $\mathbb F$, with one of the following two hypotheses:

- **(H-loc)(a):** $X_i$ attaches only to vertices of home $i$, and the family is covering: every $P\ne O$ is $P_i(\mathrm{seed}_i,x_i)$ for some seed and index.
- **(H-loc)(b), common-index covering:** for some index value $h_0$ and every block $j$, every $P\ne O$ is $P_j(\mathrm{seed}_j,h_0)$ for some seed. The open edges may attach anywhere.

Define $Q_i$ as follows. Under (a), fix the other seeds; $Q_i$ is the set of $P\ne O$ such that inserting $P$ as block $i$ into some $x_{-i}$ gives an element of $\mathrm{Sol}$. Under (b), fix every index at $h_0$; $Q_i$ is the set of $P\ne O$ that complete to a solution for some choice of the other seeds. Then
$$|\delta(V_i)|\ge\log_2|Q_i|\qquad\text{and}\qquad|E_{\rm int}|\ge\tfrac12\sum_i\log_2|Q_i|.$$

*Proof.* Apply Lemma 4.1 with $U=V_i$ and $\xi=\mathrm{seed}_i$.

- Under (a), the rows are $(\mathrm{seed}_i,x_i)$, one naming each $P\in Q_i$, and the columns are $x_{-i}$. Membership in $\mathrm{Sol}$ depends on $(\mathrm{seed}_i,x_i)$ only through the decoded point. So the row for $P$ is supported on $\{x_{-i}:(P,x_{-i})\in\mathrm{Sol}\}$.
- Under (b), pin every open edge to $h_0$; pinning does not change the graph. The rows are values of $\mathrm{seed}_i$, one per $P\in Q_i$, naming $P$ at $h_0$. The columns are tuples of the other seeds. By seed-locality the tables inside $V_i$ depend only on $\mathrm{seed}_i$, and the tables outside depend only on the other seeds. This holds wherever other blocks' index bits attach.

In both cases the supports are nonempty by the definition of $Q_i$. They are disjoint for distinct $P$, because $P=R-\sum_{j\ne i}P_j$ is determined by the column. One column in each support gives a diagonal submatrix with a nonzero diagonal. Each internal edge lies in at most two of the disjoint sets $\delta(V_i)$. $\square$

- *Why (H-loc) is needed.* Give each block a seed-independent index that lists all nonzero points, and let one home-0 vertex read every index. Then $|Q_i|=r-1$ while $\delta(V_i)=\emptyset$.
- *Size (heuristic).* With $T$ valid indices per block and $T^{m-1}\ll r$, generically $|Q_i|\approx T^{m-1}$. Then $\log_2|Q_i|\approx(1-1/m)b$ and $\tfrac12\sum_i\log_2|Q_i|\approx(m-1)b/2$, while there are only about $b$ free bits. This is not proved; it needs a sumset estimate. The estimate is measured in §4.3.

**Theorem 4.3 (R-oblivious chains; we prove).** Let the groups be $V_1,\dots,V_m$, with edges only inside a group or between consecutive groups, and with $X_i$ attached to $V_i$. Assume **(H-R)**: the graph, the cut and the attachment of open edges do not depend on $R$, and $R$ enters only through tables in $V_m$. Assume support-exactness for every $R$. Let $C_j$ be the edges between $V_j$ and $V_{j+1}$, and
$$I_j=\{S_{\le j}(x_{\le j}):x_{\le j}\text{ is a prefix of some solution, for some }R\}.$$
Then $|C_j|\ge\log_2|I_j|$, and $|E_{\rm int}|\ge\sum_{j<m}\log_2|I_j|$.

*Proof.* Apply Lemma 4.1 with $U=V_1\cup\dots\cup V_j$ and columns $(R,x_{>j})$. Under (H-R) one left factor serves every $R$. For each $g\in I_j$, choose a witness prefix $x^{(g)}_{\le j}$ that extends to a solution for some $R^{(g)}$. These $|I_j|$ rows have nonempty supports. The supports are pairwise disjoint, because the column $(R,x_{>j})$ determines $g=R-S_{>j}(x_{>j})$. $\square$

- *Variants.* If edges may join groups at distance at most $w$, divide the bound by $w$. A tree layout gives a sum over tree edges; for a balanced binary tree this is about $b\log_2m$.
- *Why (H-R) is needed.* With wiring that depends on $R$, prefix bits can be routed to fixed tests of $R-T$ without crossing the cut.
- *Size (heuristic).* About $(m-1)b/2$, measured up to $m=6$. A proof needs a sumset estimate.

**Theorem 4.4 (cut-rank ceiling; we prove).** Consider networks whose tables are fixed, and in which every varying input, including the target $R$ when it varies, is supplied on open edges. Such tables may use all fixed data, for example one shared factor base. Let $n=O(b)$ be the number of open bits. Take a $d$-regular graph on $N$ vertices, with $n\le N\le cn$ and edge expansion $h\ge1$. Attach the open edges to distinct vertices. Then for every vertex set $U$,
$$|\delta(U)|\ge h\min(|U|,N-|U|)\ge\min(n_U,n-n_U)\ge\log_2\operatorname{rank}(\text{unfolding across }U),$$
where $n_U$ is the number of open bits at $U$. So a constant-degree graph with $O(b)$ edges meets every cut-rank inequality over every field. In this input model no argument that uses only cut ranks can prove $\omega(b)$ edges. The theorem does not cover inputs that enter as table parameters on few vertices. Whether tensors on such a graph compute the function is a separate question.

- *Existence.* Random $d$-regular graphs have edge expansion bounded away from 0 [FRI, BOL], and bipartite Ramanujan graphs exist at every size [MSS]. These are background, not re-read.
- *Numerical estimate* (`expander.py`, floating-point eigenvalues rounded to three decimals). Random 8-regular graphs on 500, 2000 and 4000 vertices have computed $\lambda_2\le5.275$. Cheeger's bound then gives $h\ge1.36$.

**Proposition 4.5 (circuit barrier; we prove).** Let $F(\mathcal D,x)$ be an explicit membership predicate computable in deterministic polynomial time, on total input $(\mathcal D,x)$ of $O(b)$ bits. An example: Kaarelson's box $\{x(P)<p^{1/m}\}$, with a quadratic non-residue added to the data (or $p\equiv3\pmod4$), so that point decoding is deterministic [KAA, Remark 4.1]. Seed descriptions that exceed $O(b)$ bits are excluded.

Take a fan-in-2 circuit for $F$ of size $s$. Make one vertex per gate, add degree-3 copy vertices for fan-out, pin the output to 1, and hard-wire the data. This gives a parsimonious network with $O(s)$ edges and degree at most 3. So an $\omega(b)$ edge lower bound for such networks, at any degree bound of at least 3, would give a superlinear circuit lower bound for an explicit function in P. The best known explicit bounds are about $3.1n$ [LY], and $(3+1/86)n$ before that [FGHK].

**Proposition 4.6 (fixed-target chains; we prove).** Suppose every group of a chain may use $R$, and $\mathrm{Sol}\ne\emptyset$. There is a chain network whose bond $j$ carries $\lceil\log_2|U_j|\rceil$ bits, where $U_j$ is the set of states. Two choices of states work:

- the generic $j$-prefix sums of solutions, with core $k$ testing Kaarelson's genericity conditions locally (they depend only on $(S_{k-1},P_k)$);
- the nodes of a trie of solution prefixes.

In both cases $|U_j|\le|\mathrm{Sol}|$. If $\mathrm{Sol}=\emptyset$, use the zero tensor. Conversely, cut ranks can force at most this much. At a fixed target, the unfolding of any support-exact network at bond $j$ has exactly $|\mathrm{Sol}|$ nonzero entries, so its rank is at most $|\mathrm{Sol}|$. For plain sums (no genericity predicate) the indicator's rank equals the number of distinct useful prefix sums. With a genericity predicate it can exceed that number. In Astra's example, a cut after block two has prefixes $(A,B),(B,A)$ and suffixes $(C,D),(D,C)$, with $R=A+B+C+D$, and a point-only predicate accepts exactly the two matching orderings. There is one useful prefix sum, but the unfolding is a $2\times2$ diagonal matrix of rank 2. (The generic-prefix-sum chain above uses Kaarelson's local conditions; for an arbitrary point-only predicate, use the trie.)

So cut-rank arguments for fixed-target chains are capped at $\log_2|\mathrm{Sol}|$ bits per bond. That cap is small exactly when the instance has few solutions, as Bochum's parameters give on average. Cut ranks **can** force $\log_2|\mathrm{Sol}|$. Take $F_1=\{P_j\}_{j\le K}$ and $F_2=\{R-P_j\}_{j\le K}$ with distinct, generic pairs. Then the support matrix is diagonal of rank $K$, and every chain needs $\lceil\log_2K\rceil$ bits at that bond. That example is due to Astra.

### 4.3 Measurements on toy networks (we compute)

We built word-level networks:

- Kaarelson's §3.1 identities, as a chain and as a tree;
- Bochum-style hashed bases in the index model;
- Semaev's $S_3$ $x$-only chain.

The parameters were $p\in\{251,1009,4099\}$ and $m\in\{3,4\}$. Ranks are exact, over $\mathbb Q$ and $\mathbb F_2$ (python-flint). Every network value equals the brute-force decomposition count at $p=67,101$ (`validate.py`). Scripts: `scripts/partial_sums/`.

- **Point-index networks (Kaarelson §3.1 chain and tree; Bochum-style chain).** At every measured separator, the rank of the left half-network equals $|I_j|$, the image of point-sums, over $\mathbb Q$ and $\mathbb F_2$ (`measure.json`). The wires exceed $\log_2|I_j|$ by a factor of 1.2 to 5. Over a whole chain the explicit encoding uses about 4 times the Theorem 4.3 requirement.
- **$S_3$ chain.** This chain is $x$-only and not parsimonious in point tuples. Two separate measurements were made.
  - *Fixed target* (`measure.json`). At $p=1009$, $m=4$, on a curve of order 1021, cut $j=2$, the left half-network has rank 24 over $\mathbb Q$ and 20 over $\mathbb F_2$. The comparator 48 there is the number of distinct $x$-coordinates of nonidentity partial sums, not a rank of this network. The full fixed-target unfolding has rank 4 over $\mathbb Q$ and 0 over $\mathbb F_2$; the network's value vanishes mod 2.
  - *Open target* (`s3_robl.json`). With $x_R$ as an open word, on a different curve (order 1051), the open-target unfolding ranks of the left half-network equal the Theorem 4.3 requirement computed over each field, for example 40 over $\mathbb Q$ and 35 over $\mathbb F_2$ at $m=4$, $j=2$.
- **Seed cuts (Bochum-style hash vertices, $p=251$).** The rank of the cut matrix $M_i$ equals $|Q_i|$: 130, 127 and 172, over $\mathbb Q$ and $\mathbb F_2$. In these networks $h_i$ attaches to the vertex $\mathrm{hash}_i$ of home $i$, so (H-loc)(a) holds. Every toy network has $R$-independent wiring, so (H-R) holds.
- **Scaling to $p\approx2^{20}$, $m\le6$ (`scaling.py`; sums only, genericity ignored).**
  - For independent hashed bases, $\log_2|\mathrm{Im}\,S_{\le j}|$ is within 0.7 bits of $\min(jk,b)$. The largest gap is 0.66 bits, at $p=1048573$, $m=5$, $j=4$.
  - For a shared base it is about $\log_2j!$ lower.
  - The "Thm 1 total" column is an **estimate**: $m/2$ times one omitted-block measurement.
- **Proposition 4.6 (`prop5_check.py`, `prop5_states.py`).** With blocks $\{P\},\{P\}$ and $R=2P$, the generic network value is 0, but the original chain (states: prefix sums of plain-sum solutions) accepts $(P,P)$. On three toy box instances, `prop5_check.py` counts plain-sum tuples that are not generic solutions: 11, 16 and 9. `prop5_states.py` simulates the chains on the same instances and shows that these are exactly the original chain's false accepts (every plain-sum tuple passes its states). With states restricted to prefix sums of generic solutions, the false accepts are 0, 0 and 0 on these instances, even without the local tests; Astra found the same. (In the $\{P\},\{P\}$ case there are no generic solutions, so that chain is the zero tensor.) The local tests cannot be dropped in general. Example (due to Astra; we checked it by exact computation): on $y^2=x^3+6x+5$ over $\mathbb F_{11}$ (order 17), take $m=3$ blocks equal to the box $x<11^{1/3}$, the target $R=(6,9)$, and the points $A=(1,1)$, $B=(0,4)$, $C=(2,6)$. Both $(A,B,A)$ and $(C,B,B)$ are generic solutions. So $A\in U_1$ and $2A=C+B=(10,8)\in U_2$. The chain without local tests therefore accepts $(A,A,B)$, whose first addition doubles $A$, so it is not generic. The construction keeps the local tests, and the three reported runs above are unchanged. The state counts are 6 to 9 for generic prefix sums and up to 32 for the trie.

### 4.4 Scope of Barrier 3

- **The 2026/3020 address.** In ePrint 2026/3020 the index is $\mathrm{idx}_i(x,y)=(\alpha_{i,\varepsilon}x+\beta_{i,\varepsilon}\bmod p)+T\cdot(y\bmod2)$, with $\varepsilon=y\bmod2$ [LZR, p. 12]. A fixed index value names points of only one parity class, so (H-loc)(b) fails. Theorem 4.2 applies **only under (H-loc)(a)**, that is, when each block's index bits attach to vertices of that block's own home.
- **The counting task.** BCD asks for $N(R,\pi)=\#\{(A_1,\dots,A_m)\in F_1\times\dots\times F_m:\sum A_i=R,\ \text{indices extend }\pi\}$. It is a counting task and imposes no wiring. **A general time lower bound for BCD stays open.** By Theorem 4.4 (open-edge inputs) and Proposition 4.5 (explicit predicate, $O(b)$ input bits), cut ranks cannot supply one in those input models. Any $\omega(b)$ edge bound there would be a new circuit lower bound.
- **Edges, not time.** These bounds count edges, not running time.
- **Kaarelson's X and V8x networks** share one group of middle nodes, so they sit outside both theorems.
- **What survives** the committee's rulings: the local edge bounds, the cut-rank ceiling in its input model, and the circuit implication.

---

## 5. The exits, in one place

| Route | Result holds in | Exits left open |
|---|---|---|
| Raise $\alpha_E$ by better modes | Model M: D.1's packing, deformation (D.7), nodes and $p_t$ fixed; integral linear modes; additive valuation pruning | exact-cancellation pruning; other deformations; non-linear modes; a smaller $p_t$ (a taper change); larger $u$ (a new packing lemma); confluent kernels |
| Parity-only contraction (mostly prior work) | Any recovery on the polynomial lattice; any aggregate recovery on real networks of fixed packet length $L\in\{4,8\}$ (Proposition 3.6) | growing packet length; Bochum's fixed gadgets; child-reading recovery; pruned enumeration; a parity engine outside D.1's shape (parity is easier than counting in some unstructured settings [BH, GLV, BKW]) |
| $O(b)$-edge networks | Seed-local networks under (H-loc); R-oblivious chains under (H-R) | global or structured factor bases with non-chain layouts; compressed tree messages (requirement about $b\log_2m$); engines whose cost depends on separator size |

---

## 6. What this note does not show

- No lower bound for ECDLP, and none for Boolean tensor contraction in general.
- Not that $\alpha_E=1/2$ is optimal for D.1 under arbitrary changes of its proof. Model M fixes everything except the linear mode expansion, and fixes additive valuation pruning.
- Not that parity is as hard as counting in general, nor in D.1's asymptotic regime on real networks.
- No bound for the counting task BCD, nor for Kaarelson's X/V8x networks.

---

## 7. Relation to prior work

`NOVELTY.md` has the full search record.

- **Barrier 1.**
  - *Prior.* [INT-S] (2026-10-30) gives the exact Smith exponents $2k+2v_2(k!)$ of one same-tile Cauchy block of D.1, the Vandermonde minimum, and a mode-count theorem for those Smith channels. It says that this "is not a lower bound for tensor contraction", and it does not cover the whole crossing operator. Our one-class closed form is equivalent to its formula.
  - *Not found elsewhere.* The majorization over every integral linear mode scheme (Lemmas 2.1–2.2). The union formula and the whole-block cap (Lemma 2.3, Theorem 2.4). The tuple lower bound for every scheme, with per-row pruning, on $1/8$-dense packets (Theorem 2.5).
- **Parity (Section 3).**
  - *Prior.* [INT-H] (2026-10-30) has the tapered witness, with the same open realization gap. [INT-D] (2026-10-31) has parity-versus-count thresholds for one canonical packet: $L=2$ needs 3 vs 4 bits, and $L=4$ needs 12 vs 13. [INT-A] and [INT-T] (2026-10-31) have all-size binary single-packet collisions, stronger than Lemma 3.1. [INT-8] (2026-10-31) has the $L=8$ one-packet certificates that realize the tapered witnesses ($u=1,2,3$) in the span of a fixed binary row tensor. [INT-P] (2026-10-31) realizes every degree-at-most-$L$ grid-integral polynomial by one packet.
  - *What we add.* The pair inside any packing (Corollary 3.2). The additivity remark (Proposition 3.4). The fixed-$L$ propagation to any number of packets (Corollary 3.5). The fixed-$L$ bound for any aggregate recovery map (Proposition 3.6, from a pinned pair supplied by the reviewer Astra). The $L=4$ multi-packet computations. The observations of §3.5.
  - Dias and Lima [DL] prove limits for the clause-product route, and state that D.1's tensor contraction escapes them.
- **Barrier 3.**
  - *Standard.* Lemma 4.1 is the flattening bound, used for engine barriers by Tulsyan [TUL]. Proposition 4.5's meta-barrier also appears in Majdoddin [MAJ, Remark 2.9], for a different object.
  - *Claimed new.* Theorems 4.2 and 4.3 (the seed-local and R-oblivious-chain bounds for elliptic-curve decomposition networks), Theorem 4.4 (the cut-rank ceiling in this setting), and the corrected Proposition 4.6. We found none of these elsewhere.

---

## 8. Reproducibility

Every script is in `scripts/`. `scripts/README.md` maps the script comments to the theorem numbers used here.

`bash scripts/run_all.sh` re-runs everything from a clean state, in about 9 minutes on 3 cores. It then compares every output with the recorded one (`scripts/compare.py`), and exits nonzero on any failure or mismatch. Dependencies are pinned and fetched by `uv`: cypari2 2.2.9, python-flint 0.9.0 and numpy 2.5.5.

`CHECKS.md` records the commands, the versions and the comparison. The arithmetic is exact, except the eigenvalue estimate in `expander.py`.

---

## 9. Provenance and AI disclosure

- **Author and responsibility.** Diana Sulmone directed this work, chose the questions, and decided to publish it. She takes responsibility for its release. She did not check every paper-only step line by line; those steps were checked by the process below, not by a human referee.
- **Coordination.** The author's self-hosted home AI system coordinated the work. It assigned the research jobs, ran the checks, kept the logs, and ran the review committee.
- **Who did what.**
  - The mathematics, code and text were produced by Claude models by Anthropic. Claude Opus 5.5 was the research lead. Claude Sonnet 5.5 and Claude Haiku 5.5 were readers, referees and sub-agents.
  - A locally hosted open-weight model, GLM-5.3-Flash, gave drafts and second opinions. It re-derived the valuation algebra of Lemma 2.3 and proposed candidate recurrences, all of which fall under §3.5.
  - The scripts were written by Claude agents.
- **Machine checks.** No proof here is machine-checked, and there is no Lean in this package. The computations use exact arithmetic (rational numbers, PARI/GP lattices, FLINT ranks), except the floating-point eigenvalue estimate in `expander.py`. They were re-run from a clean state, with automatic comparison (`CHECKS.md`).
- **Review committee.** Independent AI reviewers examined the work like a thesis defense. The author's side answered each objection in a defense table (accepted, accepted in part, or refuted with evidence) and revised. The model that wrote the work never reviewed it.
  - *Working results.* GPT-6.2 Astra (OpenAI, through Codex, with read-only access to the files) and Gemini 4 Carbon (Google, text only) reviewed them in two rounds on 2026-11-27. The final verdict on all three results was "holds with named gaps". Every named gap is reflected here: §2.4 for Barrier 1, §3.3 and §3.6 for the parity section, and §4.4 for Barrier 3.
  - *Publication round 1 (2026-11-27).* Astra, Carbon and Claude Fable 5.2 (Anthropic) reviewed this package. Their objections and our answers are in `DEFENSE-R1.md`. Astra found the counterexample that corrected Proposition 4.6, and pointed to the prior $L=8$ certificate [INT-8].
  - *Publication round 2 (2026-11-27).* The same three seats. Answers are in `DEFENSE-R2.md`. Astra supplied the second counterexample to Proposition 4.6's rank statement and the pinned pair behind Proposition 3.6.
  - *Publication round 3 (2026-11-27).* The same three seats. Carbon: ready. Astra and Fable: ready after minor fixes. Answers are in `DEFENSE-R3.md`. Astra supplied the additivity example of §3.1 and the $\mathbb F_{11}$ local-test example of §4.3.
- **What is not established.** No human referee has checked the paper-only arguments. Every statement about D.1's interior is conditional on OpenAI's unrefereed Appendix D as printed. The ECDLP applications are conditional on unrefereed constructions.
- **Prior art.** See `NOVELTY.md` and Section 7.

---

## References

Repository references give the commit of the cited file read on or before 2026-11-27.

- **[OAI]** OpenAI, "The Exponential Time Hypothesis is False", revised 2026-10-25, Appendix D. `github.com/openai/math`, `preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf`, commit `42907c9e999cc00d6abe7a50bfc1023250edd1b9`. Unrefereed.
- **[ANT]** Anthropic (Claude), "A $2^{o(n)}$ time algorithm for 3-SAT". `github.com/anthropics/formal-math`, `eth/paper.pdf`, commit `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`. Unrefereed.
- **[BOC]** Akshima, R. Bacho, Y.-H. Huang, E. Kiltz, A. Nishaburi, S. Nooripoor, N. Tittelbach, E. Wiedijk, "A Subexponential Time Algorithm for Elliptic Curve Discrete Logarithm", v0.2, 2026-10-29. `github.com/bochum-crypto/subexponential-ecdl`, commit `1ee44e562b1b9a50ea339f3b8f81112b5a24b96f`.
- **[KAA]** K. Kaarelson, "A Fast Algorithm for Elliptic-Curve Discrete Logarithms", v2, 2026-11-01. `github.com/kaarelkaarelson/fast-ecdlp`, `v2/paper.pdf`, commit `d1deb5abe008e981206ed58cbd83012b6afc3740`.
- **[VAN]** B. Vandebroek, "Explicit constants for subexponential #k-SAT: quantitative tensor contraction, sparsification and sparse networks", November 2026, `https://www.alphaxiv.org/abs/2611.subexponential-sat-tensor-contraction.pdf`. No arXiv identifier seen; retrieved 2026-11-27.
- **[SZE]** S. Szeider, "OpenAI's claimed refutation of ETH: exhaustive search below 2^131071", Zenodo, 2026-10-27, doi:10.5281/zenodo.23688832.
- **[LZR]** Liu, Zhang, Ren, "A Deterministic Subexponential-time Algorithm for the Discrete Logarithm Problem", IACR ePrint 2026/3020.
- **[DL]** F. Dias, Y. Lima, "Limits and Constants of OpenAI's Claimed ETH Refutation", arXiv:2611.00517.
- **[MAJ]** R. Majdoddin, "Lowered crossover points of Anthropic's subexponential 3-SAT algorithm", arXiv:2610.41622.
- **[TUL]** V. Tulsyan, "What the ETH refutations do not give: barriers for the counting engines, with machine-checked lemmas", Hexagon 2611.00149v1.
- **Repository `github.com/1337isnot1337/integer-factoring`.** Apache-2.0; all notes read at head `1b331929bb774ae8dcb8f50cdd10a3243b7c649f`. The first commit of each cited note:
  - **[INT-S]** `research/cauchy-two-adic-smith.md`, `bbe78b3e2870024ff9a8c3074432a55c1a000c25` (2026-10-30).
  - **[INT-H]** `research/tapered-hermite-precision-witness.md`, `bbe78b3e2870024ff9a8c3074432a55c1a000c25` (2026-10-30).
  - **[INT-D]** `research/canonical-packet-decoder-frontier.md`, `b53aba63842b84c44a171b96f2377ae0aa6aa63f` (2026-10-31).
  - **[INT-A]** `research/canonical-alternating-packet.md`, `dcd2cc0e5df13a5eeb9221a01b81bd7c30262a5d` (2026-10-31).
  - **[INT-T]** `research/multilevel-thue-morse-packet.md`, `94aa97954578d56fa267bb5ee0f29a51544b0700` (2026-10-31).
  - **[INT-8]** `research/eight-wire-cauchy-lattice.md`, `dcd2cc0e5df13a5eeb9221a01b81bd7c30262a5d` (2026-10-31).
  - **[INT-P]** `research/cauchy-packet-realization.md`, `bef13f1b7987440ada0d677cc79bca467f243c0f` (2026-10-31).
- **[LY]** J. Li, T. Yang, "3.1n − o(n) circuit lower bounds for explicit functions", STOC 2022, doi:10.1145/3519935.3519976.
- **[FGHK]** M. G. Find, A. Golovnev, E. A. Hirsch, A. S. Kulikov, "A better-than-3n lower bound for the circuit complexity of an explicit function", FOCS 2016, doi:10.1109/FOCS.2016.19.
- **[FRI]** J. Friedman, "A proof of Alon's second eigenvalue conjecture and related problems", Mem. AMS 195 (2008), no. 910, doi:10.1090/memo/0910.
- **[BOL]** B. Bollobás, "The isoperimetric number of random regular graphs", European J. Combin. 9 (1988) 241–244, doi:10.1016/S0195-6698(88)80014-3.
- **[MSS]** A. W. Marcus, D. A. Spielman, N. Srivastava, "Interlacing families IV: bipartite Ramanujan graphs of all sizes", arXiv:1505.08010.
- **[BH]** A. Björklund, T. Husfeldt, "The parity of directed Hamiltonian cycles", FOCS 2013, arXiv:1301.7250.
- **[GLV]** H. Guo, P. Lu, L. G. Valiant, "The complexity of symmetric Boolean parity Holant problems", SIAM J. Comput. 42 (2013), doi:10.1137/100815530.
- **[BKW]** A. Björklund, P. Kaski, R. Williams, "Solving systems of polynomial equations over GF(2) by a parity-counting self-reduction", ICALP 2019, doi:10.4230/LIPIcs.ICALP.2019.26.

The background references [LY], [FGHK], [FRI], [BOL], [MSS], [BH], [GLV] and [BKW] were cited from earlier reading and not re-read for this version.

---

## Appendix A. Provenance map

The results come from three internal jobs of 2026-11-27, each reviewed in two committee rounds. A publication review round followed.

| Here | Internal job | Original label |
|---|---|---|
| Lemmas 2.1–2.3, Theorems 2.4–2.5 | internal job G15 | Lemma 1, Lemma 1′, Lemma 2, Theorem 3, Theorem 4 |
| Lemma 3.1 and Corollary 3.2; Lemma 3.3 and Proposition 3.4 | internal job G7 | Lemma A; Lemma B |
| Lemma 4.1, Theorems 4.2–4.4, Propositions 4.5–4.6 | internal job G14 | Lemma 1, Theorems 1–3, Propositions 4–5 |

The motivating experiments (internal E1–E3) are summarized in §1.1 and §5. Corollary 3.5 was added in the publication round.
