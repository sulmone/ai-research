# DEFENSE-R2: answers to publication review round 2 (2026-11-27)

Round-2 verdicts:

- GPT-6.2 Astra: NOT READY.
- Gemini 4 Carbon: READY.
- Claude Fable 5.2: READY AFTER MINOR FIXES.

Each row below gives our ruling and the change made. Section and theorem numbers refer to `note.md` version 3.

## Astra: new findings

| # | Severity | Objection | Ruling | Evidence and change |
|---|---|---|---|---|
| B1 | BLOCKING | Proposition 4.6 claimed that the fixed-target rank equals the number of useful prefix sums. This is false. Four-block counterexample: cut after block two, prefixes $(A,B),(B,A)$, suffixes $(C,D),(D,C)$, and a point-only predicate accepting the two matching orderings. There is one useful sum, but the rank is 2. | **Accepted** | The equality is gone. Proposition 4.6 now says that the fixed-target unfolding of any support-exact network has exactly $\lvert\mathrm{Sol}\rvert$ nonzero entries, so its rank is at most $\lvert\mathrm{Sol}\rvert$. Equality with the useful-sum count holds only for plain sums. Astra's example is included as the case where it fails. We also note that the generic-prefix-sum chain relies on Kaarelson's *local* conditions, and that for an arbitrary point-only predicate one should use the trie. The universal bound and the diagonal sharpness example (round 1) stay. |
| B2 | MAJOR | The fixed-length bound extends to *arbitrary* recovery maps. Apply Corollary 3.2's pins in each of $P$ full packets: the polynomial becomes $W_{xx}^P$ with count 1, and flipping one pin gives 0. The aggregates agree mod $2^{P(a+1-i)}\ge2^{MD_t/(16u')}$ for $L\in\{4,8\}$. State this stronger result, and keep the membership question and growing $L$ separate. | **Accepted** | New **Proposition 3.6**, credited to Astra, with proof. We checked the inequality $16u'(a+1-i)2^i\ge L^2$ for $L=4$ ($a=2$) and $L=8$ ($a=3$) at every $i<u'\le a$; the minimum is 48 against 16 and 64 against 64. The §3.6 scope table now separates three rows: (i) any aggregate map at fixed $L\in\{4,8\}$, proved; (ii) witness membership at fixed $L$, proved from certificates; (iii) both questions for growing $L$, open. The note shows why the pinned pair does not settle growing $L$: $M(a+1-i)/L\ll ML/(2^iu')$. The abstract, §5, §7, README and NOVELTY are updated. "Non-additive recovery" was removed from the open list for fixed $L$. |
| B3 | MAJOR | `prop5_check.py` counts tuples without testing the $U_j$ states, so its 11/16/9 measure a different test. Enforcing $U_j$ gives 0/0/0. | **Accepted in part** | Astra's 0/0/0 uses states equal to prefix sums of *generic* solutions. The original chain's states are prefix sums of *plain-sum* solutions, and every plain-sum tuple passes them. So the original chain accepts exactly the plain-sum tuples, and the counts 11/16/9 are its false accepts. To settle this we added `prop5_states.py`, which simulates three chains on the same instances (same seed and call sequence): original, generic states, and generic states with local tests. Results: original 27/48/21 accepts, with 11/16/9 false accepts; generic states 0/0/0 false accepts, confirming Astra; with local tests 0/0/0. None of the chains misses a solution. §4.3 now describes exactly what each count measures. |
| B4 | MAJOR | §3.1's reason for additivity is wrong. A $\mathbb Z_{(2)}$-linear combination reduced mod 2 depends only on the coordinates mod 2, and Corollary 3.2 rules that out. D.9 can use rational multipliers with even denominators. Additivity follows because the jet data determine the additive functional $F\mapsto F(0)\bmod2$ on the attainable subgroup. | **Accepted** | §3.1 is rewritten with Astra's reason. Hermite rules apply rational multipliers, which may have even denominators. At a precision where such a rule is correct, the data determine $F(0)\bmod2$ on the attainable subgroup, and the resulting map is a homomorphism. The note adds that the naive reduce-mod-2 rule is the one Corollary 3.2 excludes. |

## Astra: round-1 rows still open

| # | Astra's ruling | Our ruling | Change |
|---|---|---|---|
| A1 | Overruled, with two clarifications | **Accepted** | Step 3 now says the probability is 0 for $2^e>n$. Theorem 2.5 now says D.1's distinct residue lifts may include $\zeta=0$, and that the bound concerns the unit values, which every active centre has. |
| A2 | Overruled, with one clarification | **Accepted** | Lemma 3.3 part 2 now treats $t=0$ separately: each factor $1-\alpha z/s$ of $G_{q'}(\alpha z)$ is integral. |
| A4 | Sustained | **Accepted** | See B1. |
| A8 | Sustained, minor: 13 distinct triples, not 14 | **Accepted** | We re-counted. There are 15 rows, and $(3,3,2)$ and $(3,3,4)$ each appear twice, so there are 13 distinct triples. §3.4 now says so. The range $1.625$–$5.625$ and the ratios ($2.62$–$4.12$ times $M/u'$; D.1 $5.82$–$9.85$ times larger) are unchanged. |
| A9 | Sustained | **Accepted** | We confirmed this in `measure.json` and `s3_robl.json`. In the fixed-target $S_3$ run (curve order 1021), the comparator 48 is the number of distinct $x$-coordinates of nonidentity partial sums. The left ranks there are 24/20, and the full unfolding ranks are 4/0. The open-target run giving 40/35 uses a different curve, of order 1051. §4.3 now names both the measured object and the instance in two separate bullets. |
| A10 | Sustained in part: `compare.py` discarded the fresh $\kappa^*$ column | **Accepted** | `compare.py` now holds the seven expected $\kappa^*$ entries for `latticeA_out1.txt`. These are the first fresh values, and Astra independently recomputed them. The fresh column is compared with them. Test: changing one entry ($5.625\to5.500$) gives MISMATCH and exit 1 (CHECKS.md). |
| F3 | Astra disagrees with closing F3 on a shipped fresh run, since its copy had no `out/` files | **Noted** | The review copy omitted `out/`. The package itself contains `scripts/*/out/` from the latest run (this round's fresh run), and `compare.py` now checks the added column against fixed expected values. So the $\kappa^*$ claim no longer depends on trusting a shipped fresh file. |

Astra overruled A3, A5, A6, A7 and A11 (resolved in round 1). No change is needed.

## Fable

| # | Objection | Ruling | Change |
|---|---|---|---|
| F-r2-1 | Runtime says 8 minutes in one place and 9 in another | **Accepted** | README, §8, `scripts/README.md` and the runner header now all say about 9 minutes, which is the measured total. |
| F-r2-2 | Corollary 3.5 should say that each expanded cross term is a disjoint-packet network, hence a generator | **Accepted** | Added: $G_1^P=\sum(\prod_pc_{j_p})\prod_pN^{(p)}_{j_p}$, and each cross term is the polynomial of one $P$-packet network. |
| F-r2-3 | Release hygiene (`.review-brief.md`, `STATUS.md`, sibling links) | **Host** | Left to the host, as instructed. Sibling links stay relative to the monorepo. |

## Carbon

Carbon's verdict is READY, and it sustains all of our round-1 answers. No change is needed.

## What changed in version 3

- **`note.md`:**
  - version line;
  - abstract parity bullet, now stating Proposition 3.6 and the two open questions;
  - §3 opening box;
  - §3.1 additivity reason;
  - Lemma 3.3 at $t=0$;
  - Corollary 3.5 cross terms;
  - new Proposition 3.6 and a rewritten "Open" paragraph;
  - 13 distinct triples in §3.4;
  - the §3.6 scope table;
  - Theorem 2.5's unit-value sentence and the $2^e>n$ case;
  - Proposition 4.6's rank statement and Astra's example;
  - the $S_3$ bullets and the Proposition 4.6 measurement bullet in §4.3;
  - §5 parity row; §7 "what we add"; §8 runtime; §9 round 2.
- **README, NOVELTY, `scripts/README.md`:** Proposition 3.6, the runtime, `DEFENSE-R2.md`, and the new script.
- **Scripts:**
  - new `partial_sums/prop5_states.py`, with `recorded/prop5_states.txt` produced when the script was written;
  - `compare.py` now checks the expected $\kappa^*$ column;
  - `run_all.sh` runs the new script and states the runtime.
- **Checks:** a fresh full run, the scrub, and the CHECKS.md update.
