# R44 arithmetic confirmed

The witness reaches **1.9431417** at 39 raw searches. The minimum headroom is exactly zero at each of the 38 ideal searches and at the rational entry. The second residual timer has the smallest positive headroom, **8.38916236621835784 × 10⁻⁸**. Both exclusion covers rule out **1.9431365** in the stated model. The distance between the two budgets is exactly **13/2500000**. [Exact row ledger](independent.out) · [Comparison with all three recorded outputs](comparison.out)

## Witness

I used the frozen supplement’s equations (28), (110), and (116)–(119). The rectangle shares are 0.435337 and 0.564663. For each side I subtracted its lower-band allocation using the exact sum of squares. Cubing adjacent dyadics brackets the two residual shares strictly. Their upward cube-root ceilings are 435971433/2³⁰ and 569953169/2³⁰. The timer multiplier is 1.94326. The table gives decimals to 15 places for the closest rows. [Frozen supplement](../../frozen/supplement-r44.tex) · [Independent calculation](recompute.py)

| Row | Coefficient | Headroom |
|---|---:|---:|
| All 38 ideal raw searches and the rational entry | 1.943141700000000 | 0 |
| Second residual timer | 1.943141616108376 | 0.000000083891624 |
| First residual timer | 1.943141538694279 | 0.000000161305721 |
| Old near raw search | 1.943141101392169 | 0.000000598607831 |
| Old near recognition | 1.943140729546238 | 0.000000970453762 |
| First lower harvest, all 198236 rows | 1.943137415720499 | 0.000004284279501 |
| Second lower harvest, all 54056 rows | 1.943137269035200 | 0.000004430964800 |
| Old top recognition | 1.943136923914993 | 0.000004776085007 |

The second timer costs exactly 893139415465061059536399992763884381/459636810853649745130291200000000000. Subtracting it from the ceiling gives 38559678357420640771099155619/459636810853649745130291200000000000. Each lower harvest has constant price on its own support because each increase in the test price equals the rebate just earned. The machine-readable ledger gives every distinct row coefficient and its headroom. For each of the two recognition radicals it gives lower and upper endpoints, using square roots rounded down and up on a 10⁻²⁴ grid. [All witness rows](independent.out)

The auxiliary budget is J = 13657021/12500000. Its degree coefficient is 2500000000000/1742458338327. At every child width the point price is 3J/4 and the rational price is J/4. I floored the smaller allowed parent width on the 10⁻¹² grid, then clipped at 2²⁰. The first parent is 100000160939/10¹¹. The 38th first reaches 2²⁰. I charged one parent at each ideal box and twice 2²⁰ at entry. The least area surplus after both allowances occurs at level 10. Its exact value is 15625018325853291128675731171/1562500000000000000000000000000000000, greater than 10⁻⁸. [Width, debit and surplus at every level](independent.out)

## Exclusion and rounding

At c = a = 3886273/2000000, an unchanged cutoff gives capacity at most 0.255945887190, rounded up. For a positive cutoff increase I covered every base value between zero and c. On each closed interval I maximized b(c−b) at its nearest point to c/2. I called this maximum P. A leaf fails the field area requirement if 9P² ≤ 4c. On the remaining leaves I used c minus the left endpoint for the available room, and 9P minus three times a downward enclosure of √(2c) for A. Both substitutions enlarge the permitted capacity. Every partition has matching edges and both required outer endpoints. [Dyadic leaves](independent.out) · [Ternary leaves](comparison.out)

| Partition and root enclosure | Area leaves | Capacity leaves | Largest capacity, rounded **up** to 10⁻¹² |
|---|---:|---:|---:|
| Supplement, dyadic, 38 bisections | 12 | 16 | 0.999999975187 |
| Audit, dyadic, 72-bit grid | 12 | 16 | 0.999999975174 |
| Audit, ternary, 72-bit grid | 16 | 17 | 0.999999818287 |

For the supplement run I floored √(2c) on the 10⁻¹⁵ grid. I bracketed the peak and last-call roots separately from 0 to 2. In (121) I used the upper endpoint for the positive cube and the lower endpoint for every subtracted power. In (122) I used the upper endpoint of the last-call root. The worst unrounded upper bound was 0.999999975186362274273013 to the digits shown. Thus 999999975187/10¹² is the exclusion’s upward capacity ceiling. The timer headroom comes from a separate witness calculation. [Manuscript calculation](recompute.py)

For the other covers I substituted u = x²/(Aa³). The peak satisfies (9/4)(5u + 7u² + 3u³) = 3/a³, independent of A. The upper root bound satisfies (9/4)a³u(1+u)² < 1, placing the peak on the polynomial branch. I floored the field square root on a 2⁻⁷² grid, rounded the maximizing x up, and used the lower u in the subtracted polynomial. I rounded the last-call root up on the same grid. The first cover ceiling exceeds the second by 13 × 10⁻¹². The second exceeds the third by 156887 × 10⁻¹². Each difference follows from the root enclosure or the base partition. All three published ceilings reproduce exactly. [Root enclosures](recompute.py) · [Ternary partition](unpublished:crosscheck.py)

The model requires total certified size one. Each ceiling is smaller. Larger timer prices can only reduce capacity. A feasible smaller self-priced budget could raise its budget and timer price together to c, since each timer share has cube root at most one. That contradicts these covers. The exact model infimum remains open. The witness retains the supplement’s RH, Dirichlet GRH, corrected KeyBreak and short-probe premises. This job checked the arithmetic and did not establish the inherited asymptotic estimates. [Model and premises](../../frozen/supplement-r44.tex)

## Comparison and provenance

I froze the witness and both root methods before opening the three recorded outputs. The ternary split and the 160-tick fixture settings came from the subsequent comparison. I applied the frozen peak calculation to the ternary intervals. A separate exact enumeration gave 3924251724709/4096000000000 with one timer and 8073561816903/8192000000000 with two at j = 1.09, A = 2.45 and a = 1.94315. The continuous partitions establish the exclusion. [Freeze record](unpublished:STATUS.md) · [Fixture parameters](unpublished:astra.md)

All 39 box widths, parent ceilings and raw charges agree exactly. Both rebates, both timer ceilings and all rational row coefficients agree exactly. The largest difference from a recorded recognition enclosure is below 5.45 × 10⁻¹⁶. The finite fixture at n = 2⁸⁰⁰ + 37 reproduces depths 305, 306, 323, 325, 327, 327 and the audit’s padded moment 53582633. I also checked its rounded width, area and root-modulus guards. [Audit output](../rb-pair-audit-r44/audit.out) · [Pair ledger](../../code/checks-t3/ledger-r44.out) · [Sol output](../../code/checks-t3/check-sol-r44.out)

Sixteen parenthetical decimals in the audit differ from their exact fractions by more than 10⁻¹⁵. The comparison output lists every such display, with its signed difference. For the second timer the printed 1.94314161610838 exceeds the fraction by 3.6621835784 × 10⁻¹⁵. No witness row changes side. The Fable panel identified these margins as its reason for requesting this computation. [All display differences](comparison.out) · [Panel reservation](../committee-r41-r44/r1/fable.md) · [Search log](unpublished:SEARCH.md)

## Reproduction

Run the following in this job folder. The first program reads no reference output. The second reads the three text outputs and uses the first program’s arithmetic. All acceptance tests use integers or fractions. Decimal strings serve only for display.

```sh
set -e
ulimit -v 4194304
export OMP_NUM_THREADS=2 TMPDIR="$PWD"
taskset -c 76-77 uv run --offline --no-cache --no-project --python /usr/bin/python3 -- python -IB recompute.py > independent.out
taskset -c 76-77 uv run --offline --no-cache --no-project --python /usr/bin/python3 -- python -B crosscheck.py > comparison.out
```

Frozen supplement SHA-256 is `20a4fb59da386420f8e10ffce51f60df27ec768cde5c84d4758760974b044d5b`. The independent script and its first-run output hashes are in the status log. Library notes stayed local under the job-folder write limit. [Status](unpublished:STATUS.md)
