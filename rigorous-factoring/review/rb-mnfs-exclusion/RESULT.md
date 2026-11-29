# CERTIFICATE VALID

The reviewer rules out every cost at or below **1.923** in the current private-row model. The private screen limits the number of columns. With that limit, one rational-request tier already costs too much. The reviewer's exact checker reproduced the supplied log byte for byte.

The builder's **1.94637** also survives a global check. Keeping the rational cutoff gives a sharper tier bound. Adding the old-field charge then traps the modeled infimum in an interval of width $10^{-12}$.

| Builder model | Cost excluded, including equality | Cost attained by a witness |
|---|---:|---:|
| c5, private screen and rational tier, old near free | 1.945374170869 | 1.945374170870 |
| c2, same charges plus single-field old near | 1.946366259242 | 1.946366259243 |
| c1, also allowing multiple fields at old near | 1.946366259242 | 1.946366259243 |

The endpoints are exact decimals. Every feasible cost exceeds the left endpoint. The infimum lies in the closed interval shown. The c5 witness shows why the original charges alone cannot prove 1.946. These bounds concern the builder's relaxed cost equations. An upper witness establishes feasibility in those equations.

## Audit of the reviewer certificate

Let $C$ be a proposed cost ceiling, $D$ the column exponent, and $j=C-D$ the budget per row. Write $u=\sqrt{2}T>0$. The private price becomes $p(u)=4/(9u^2)+2u/3$. Its derivative vanishes at $u^3=4/3$, where $p(u)=u$. Its second derivative is positive. Thus $j\ge (4/3)^{1/3}>1.10$. At $C=1.923$ this gives $D<0.823$.

The following checks connect the three inequalities to the code. They are necessary conditions. The model has additional charges.

| Necessary condition | Reason in floor_mnfs.py |
|---|---|
| $X\le j$ | The terminal row in model() pays $D+\max(X,A)$, where $A$ is the number of algebraic tests in exponent units. |
| $e\ge(r+X)/2$ | tier() sets the parent to $r$ and takes the least box, with equality in both branches. |
| $X+\delta\ge R+A$ | The raw charge is $X=R+\max(A-\delta,0)$, where $R=1/(3\kappa r)$ and $A=(1/\kappa+\kappa e)/(3a)$. |

Here $a,r,\kappa>0$, $\delta\ge0$, $r\le D$, and $a+\delta\le D$. term_cost() sets $a=D-\delta$. To check the saturation branch, let $X_0$ solve the untruncated equation at tight area and set $s=\kappa/(6a)<1$. The branch triggers when $A(X_0)<\delta$, equivalently $X_0<R$. After the code resets $X=R$, its recomputed $A(R)-\delta=(1-s)(X_0-R)<0$. The third inequality holds there too. In both branches $X\ge R>0$.

1. **First AM–GM.** Multiply the third inequality by $3a$ and use the area bound. The result is
   $$
   3a(X+\delta)\ge (1+a/r)/\kappa+\kappa(r+X)/2
       \ge \sqrt{2(1+a/r)(r+X)}.
   $$
2. **Second AM–GM.** Expand the product inside the root as $a+X+r+aX/r$. The last two terms sum to at least $2\sqrt{aX}$. Hence the root is at least $\sqrt{2a}+\sqrt{2X}$.
3. **Convexity.** Set $f(x)=3a(x+\delta)-\sqrt{2a}-\sqrt{2x}$. The negative square root is convex, including at zero by continuity. The maximum of $(D-a)\sqrt a$ on $[0,D]$ occurs at $a=D/3$. Therefore $\delta\sqrt a\le2D^{3/2}/(3\sqrt3)<\sqrt2/3$, since $4D^3<6$. This gives $f(0)<0$. Since $0<X\le j$ and $f(X)\ge0$, the chord from $0$ to $j$ forces $f(j)\ge0$. This includes $X=j$.
4. **Final contradiction.** The column constraint gives $j+\delta\le C-a$. Feasibility now requires $3a(C-a)\ge\sqrt{2a}+\sqrt{2j}$. We have $1.558^2(0.823)<2$ and $1.48^2<2(1.10)$. Thus $3a(C-a)-1.558a>1.48$. Completing the square bounds this same expression above by $(3C-1.558)^2/12$. It falls short of $1.48$ by exactly **27479/12000000**.

The replay also checks $1.923^3>64/9$. The exclusion covers the slightly smaller $(64/9)^{1/3}$.

## Sharper lower bounds

All decimal constants below denote rationals. [sharpen.py](sharpen.py) checks the strict signs and witnesses with integer and fraction arithmetic.

**Keep the rational cutoff.** For either proposed lower endpoint $C$, $j>1.10$ and $D<0.847$. Apply the chord argument before the second AM–GM. The function is now $3a(x+\delta)-\sqrt{2(1+a/r)(r+x)}$. It is convex and its value at zero is at most $f(0)<0$. This yields the necessary condition
$$
3a(C-a)\ge\sqrt{2(1+a/r)(r+j)}. \tag{1}
$$

First exclude $a\le0.66$. The reviewer's second AM–GM still requires $3a(C-a)\ge\sqrt{2a}+\sqrt{2j}$. On this range $\sqrt{2a}\ge1.74a$. The quadratic $a[3(1.947-a)-1.74]$ increases up to $0.66$ and its value there is below $1.48<\sqrt{2j}$.

For $a>0.66$ we have $aj>0.66(1.10)>0.847^2>D^2$. The product in (1) equals $a+j+r+aj/r$. Its derivative in $r$ is negative throughout $0<r\le D$. Taking $r=D$ and squaring gives
$$
9[a(C-a)]^2\ge 2C(1+a/D). \tag{2}
$$

To exclude $D\le d$, replace $D$ on the right by $d$. The maximum of $a^2(C-a)^2/(d+a)$ on $[0,C]$ occurs at the unique positive root of
$$
2dC+(C-4d)a-3a^2=0.
$$
The logarithmic derivative on $(0,C)$ has this numerator and a positive denominator. The objective vanishes at both endpoints. The checker brackets the root between $l$ and $h$ by 80 rational bisections. It verifies $h<C/2$ and $9d[h(C-h)]^2<2C(d+l)$. These outward bounds contradict (2) even at the maximum.

| $C$ | Split value $d$ | What excludes $D\ge d$ |
|---:|---:|---|
| 1.945374170869 | 0.84473175457165 | $(C-d)^3<4/3$ contradicts the minimum private price. |
| 1.946366259242 | 0.84256740642644 | The old box restricts $u$ so much that its private price exceeds $j$. |

**Old box for the second split.** In c2, old_near_j() uses $b=D$ and infinite rational cutoff. At budget $j$ it requires
$$
6Dj-3u^2/2\ge2\sqrt{2C}. \tag{3}
$$
In c1 let $y$ be the old field-count exponent, independent of the terminal $\delta$. The code replaces $Dj$ on the left by $(D-y)(j+y)\le Dj$, since $j>D$ and $0\le y<D$. Thus (3) is necessary in both models. To see why the old-box test can use all of $j$, its residual at a budget $z$ is
$$
6(D-y)(z+y)-3u^2/2-2\sqrt{2(D+z)}.
$$
It is convex. Its value at zero is negative since $6(D-y)y\le3D^2/2<2\sqrt{2D}$ for $0<D<0.847$. A feasible $z\le j$ forces a nonnegative residual at $j$ by the same chord argument.

Set $v=1.04375854055980$ and $t=D-d\ge0$. From (3),
$$
u^2\le4D(C-D)-\tfrac43\sqrt{2C}
=4d(C-d)-\tfrac43\sqrt{2C}+4(C-2d)t-4t^2.
$$
The checker verifies that the constant is below $v^2$ and that $4(C-2d)<2v$. Hence $u\le v+t$. The convex private price lies above its tangent at $v$. We have $-1<p'(v)<0$ and $p(v)>C-d$. Consequently
$$
p(u)\ge p(v)+p'(v)(u-v)\ge p(v)+p'(v)t>C-d-t=j.
$$
This excludes all $D\ge d$. Each half of the proof covers a continuous range of parameters.

## Upper witnesses and scope

Use $r=D$, $\delta=D-a$, and $e=C/2$, where $C$ is the corresponding upper endpoint. At old near use one field and $b=D$. The same old-field choice is available in c1 and c2.

| Model | $D$ | $a$ | $\kappa$ | $u=\sqrt{2}T$ |
|---|---:|---:|---:|---:|
| c5 | 0.84473175457165 | 0.83468134677456 | 1.42966005638006 | 1.10064241629821 |
| c1, c2 | 0.84256740642644 | 0.83488423680854 | 1.43029424542251 | 1.04375854055979 |

Direct substitution checks the raw draws, algebraic tests, area, dependence, products and roots, and private screen. The second witness also satisfies (3). That inequality suffices for the old box because old_near_j() already minimizes over the positive old degree by AM–GM. The checker also verifies the four terminal guards at the least-area box used by tier().

The builder's search supplied numerical targets. The new enclosures use exact rational signs and do not assume that its numerical search found a global optimum. The private-price reduction threshold of 11.4% remains a numerical estimate. A top-level discount (c4), a public-row design, and factoring in general have different hypotheses. Full ledger feasibility and the shared-field probability lemma remain outside this audit.

## Sources and replay

- The reviewer's certificate and rational checks are the inputs to the 1.923 audit. [Certificate](../reviewer-mnfs-exclusion/RESULT.md) · [Checker](../reviewer-mnfs-exclusion/check.py) · [Supplied log](../reviewer-mnfs-exclusion/check.log)
- The builder supplied the charge definitions and numerical estimates for c1, c2 and c5. The audited script has SHA-256 `75e9c6916a11536e5730ebceea017af47a6e6298532d5977dc24ea8a4d02ddcf`. [Model](../../barriers/mnfs-track/RESULT.md) · [Source](../../barriers/mnfs-track/floor_mnfs.py) · [Numerical output](../../barriers/mnfs-track/floor_output.txt)
- Carbon's earlier discussion proposed testing a sub-1.923 estimate. The builder's explicit equations and the reviewer's exclusion settle that question for the current rows. The other index hits and their disposition appear in the search log. [Committee note](unpublished:carbon.md) · [Search log](unpublished:SEARCH.md)

From this job folder run `taskset -c 53 bash replay.sh`. The script checks the reviewer's payload manifest, runs its checker inside bwrap in a fresh network namespace, and compares stdout with check.log. It then checks both stronger enclosures. The replay used CPU 53, one thread, and a 2 GiB memory cap with no swap. [Replay script](unpublished:replay.sh) · [Reproduced output](replay.log) · [Exact enclosure checker](sharpen.py)
