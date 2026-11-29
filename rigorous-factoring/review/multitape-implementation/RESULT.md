# Result

The paper can remove the multitape assumption from Theorem 1 for r44. The appendix constructs a fixed machine for the frozen algorithm. Its 39 most expensive searches still have coefficient 1.9431417. The number-theoretic assumptions and supporting results of Theorem 1 still apply.

The exact Lean refinement remains open for the intended implementation. The source takes the stages as parameters. Even the concrete elliptic screen has a branch where the published program budgets for a divisor search and the Lean run records only polynomial control work. This matters because Lean compares the machine with the bill on that very run.

## What is proved

[Appendix B of paper-t3/paper.tex](../../paper-t3/paper.tex) proves the stream simulation and the paper theorem. [INVENTORY.md](INVENTORY.md) maps all 98 tags and the untagged controller operations to data accesses. [EDITS.md](unpublished:EDITS.md) supplies the exact release edits. The proofs here use the existing number-theoretic, per-call quota, occurrence-count, height and success estimates of the fixed witnesses. This job audits the machine implementation.

- The compiler takes \(O(T\operatorname{poly}(n))\) steps for a sorted-stream program charged \(T\ge n\). Its proof counts head motion, buffer resets, merges, multiplication, random reads and stack operations. Sorting a large table once per adaptive lookup would fail this bound. The implementation uses only polynomial local data during adaptive searches.
- The large joins are offline. They register columns and carry vector bits to matrix nonzeros. A sparse matvec costs \((s_A+h)\operatorname{poly}(n)\). The full scalar-projection Wiedemann solve costs \(O(\mathrm{bit}(8h)h(s_A+h)\operatorname{poly}(n))\). Dependency selection never sorts by private root contents.
- The auxiliary bank is a list of at most \(n\) field proposals. Coverage of all numerical requests up to \(B(2^{20})\) is a probability event. The program tries fields with bounded retries for the requests it actually receives. Its old adaptive tree uses a stack, with failed provisional atoms erased at most once per write.
- Integral reconstruction uses streamed power-basis products and two-adic lifts. Its charge with the frozen multiplier is \(35b/17\). The two timers have separate pre-test caps. The proof prices their complete sequence of fixed callees, including the r20 base race, partial last slices, verification and cleanup. The strict timer multipliers absorb the child machines' polynomial overhead in the Markov estimates.
- The resulting cost on every tape is bounded by the sum of the full paper work budgets on that run, times a fixed polynomial. For an epoch the source bounds those budgets by \(\exp((1.9431417+o(1))\Lambda)\). The original fresh-epoch and cofactor-tree argument then bounds the expectation for each fixed input. Persistent trial division gives termination on every tape.

## Exact Lean target and the remaining obligations

For a specified \(S:\mathtt{Stages}\), let \(E=\mathtt{factorR44}\ S\). The required data in Step3.Hyp are a fixed finite-state \(K\)-tape machine \(M\), \(K\ge2\), with alphabet \(\mathrm{Fin}\,4\), a map \(\phi\) preserving the fair product measure, and naturals \(c,k\). These four choices precede *all* of the following quantifiers. For every \(N\ge2,\omega,fs\) with \(\mathtt{output}\ E\ N\ \omega=\mathtt{some}\ fs\), there must exist \(t\in\mathbb N\) such that

\[
 M(N,\phi(\omega))\text{ is halted at }t,\qquad
 t\le c(\mathrm{bitLen}(N)+1)^k(1+\mathtt{totalCost}\ E\ N\ \omega).
\]

Tape 1 must contain exactly the prescribed prefix \(\mathtt{encodeList}(fs)\), followed by blank, in the order returned by the controller. Input is the binary word on tape 0. Each transition sees a fresh coin, which it may ignore. The r09 statement has the same fields and quantifiers. This is the logical type that remains to be inhabited.

**1. The stage parameters.** The stream proof is about a concrete algorithm. H11's upper bounds on submitted bills, its finite-read predicate, and the value types of the stages do not exhibit code or certify that billed work dominates actual work. The paper gives \(s_A\le h\exp(o(\Lambda))\). Step3 H11 asks for \(s_A\le h\operatorname{poly}(n)\). The visit estimate \((n+1)^{O(\log n)}\) alone cannot imply that stronger estimate. This is relevant to a complete instantiation of the Lean bundle even though row 6 fits the paper theorem.

There is a precise obstruction to deriving the refinement for *arbitrary* stages from these contracts. Suppose a bundle instance exists. On a computable family \(a_j=3q_j\) with \(q_j>3\) distinct increasing primes, change only its abstract small batch. Have it return 3 or \(q_j\), independently of its tape, according to membership of \(j\) in a nonrecursive set. Use an empty bill and leave the cursor in place. Elsewhere use the original batch. H12 still succeeds on this family with probability one, and its lower bound elsewhere is preserved (reduce the witness probability to at most one if necessary). H11's finite-read and upper billing bounds are preserved. All other stage laws use the original fields. Eventually the finite grid guards pass: each occupied band's upper endpoint grows unboundedly and its rounded band width is positive. At the first controller step on \(3q_j\), the trial divisor 2 misses and the batch returns a proper divisor. Its two children are prime. Prepending their outputs makes the final list either \([q_j,3]\) or \([3,q_j]\). A finite machine satisfying the refinement would halt with the prescribed order on a measure-one set of coin tapes for each such input. Dovetail its finite runs to the first halting path. A wrong finite halting prefix has positive probability, so this procedure recovers the order and decides the nonrecursive set up to finitely many indices. This contradiction uses the actual ordered output requirement. It shows why the particular stage implementation must be supplied. It makes no assertion that the paper's small batch has this behavior.

**2. A missing per-branch charge.** In Step3/Program.lean, `ecmTree` first charges `controlCharge c`. It then calls `smallFactor c z`. When that succeeds, it recurses on the two factors. The first \(z(\mathrm{bit}(c)+1)^8\) charge occurs only inside the opposite branch, in an elliptic trial. To see the local difference, take \(c=pq\) with different primes \(z/4<p<z/2<q\le z\). Such pairs exist for all sufficiently large dyadic \(z\). The natural least-divisor scan takes \(\Omega(p)\) steps, then both children take the prime branch. The entire subtree's recorded cost is polynomial in \(\log c\). At a fixed positive band scale \(z\) grows faster than every polynomial in the outer bit length. Row 16 or 18 in the paper already allows \(z(1+\#\mathrm{trials})\operatorname{poly}(n)\) per node. In a transcription, precharge the scan on entry to the non-power composite branch, before the match on `smallFactor`, and re-establish the per-tag sum. This example refutes the charge-by-charge proof for the natural scan. It gives neither a lower bound for every possible factoring machine nor a counterexample to the inequality for the entire concrete run. Other full-run charges would need an amortization proof if used here.

**3. One coupling for all inputs.** Step3.CostModel.slice uses \(\omega(\mathrm{Nat.pair}(k,i))\) for bit \(i\) of controller epoch/step \(k\). The lengths consumed from the different slices depend on the input and on earlier random outcomes. For a fixed input, successive fresh reads from newly addressed independent coordinates have the fair sequential law, by induction on the transcript. This suffices for the paper's expectation. Physically seeking through the paired coordinates, or reordering source coordinates in the order requested separately for each input, does not construct the one map chosen *before* \(N\). For example, after one run has used one bit of slice zero it may need slice one, while another run needs a second bit of slice zero. An input-wise concatenation gives two different definitions of the next coordinate. This illustrates the failure of that construction. It does not rule out other maps. A proof for the exact interface must handle unused coins on deterministic machine transitions and preserve the ordered outputs on every halting source tape. A continuous-cursor controller or an input-indexed coupling would constitute a change of interface.

A further detail in matching implementations is the definition of the ECM cutoff. R09 uses the integer square root ceiling (H.5) and a rational multiplier. Step3 computes a ceiling of a real-log expression. Both give the intended leading coefficient. They need an exact schedule-level reconciliation for a replay proof.

## Prior work and source identity

- KeyBreak §1.1, Lemma 7.1, E.5–E.6, F.8 and H.2–H.9 give the bit-operation convention, interleaving, private-root condition, late registration, explicit recursion storage and conditional backend. H.9 charges dense elimination. [Primary manuscript](https://crypto.sjtu.edu.cn/factoring.pdf)
- Schönhage and Strassen give the fixed multitape multiplier used in §fast. Harvey and van der Hoeven also identify the fixed-tape model and the earlier complexity in their introduction. [Schönhage and Strassen](https://doi.org/10.1007/BF02242355) · [Harvey and van der Hoeven](https://www.texmacs.org/joris/nlogn/nlogn.pdf)
- The staged paper §9 already gives the integral lift at two, including false-target costs. The r09 cumulative supplement §13 already gives the sorted matvec and the scalar Euclid proof. The r11, r14, r18 and r19 constructions specify how fields and numerical labels travel. The r22–r44 texts specify the nested timers. The new part here is the combined storage, retry, compiler and timer proof with the explicit boundary to Step3.
- Carbon's outside read, item 5, distinguishes \(h\exp(o(\Lambda))\) from polynomial row sparsity. Fable's outside read, item 7, asks for the full reduction. The independent r44 recomputation gives the same binding rows and timer headroom. The paths are `review/carbon-outside-read-1129/carbon-cont-2.md`, `review/fable-outside-read-1129/fable-factoring-final-max.md`, and `review/rb-r44-recompute/RESULT.md` in the release. [Search log](unpublished:SEARCH.md)

## Verification and reproduction

The release root is the project folder. The SHA-256 prefixes checked here are `c7f08b055506c51a` for paper-t3/paper.tex, `20a4fb59da386420` for frozen/supplement-r44.tex, and `46cb32d3dd4ff1d8` for lean-step3/Step3/Program.lean. The supplied sjtu.txt starts `578d7e89e5861cad`. The in-place reads and searches are recorded in SEARCH.md.

The following check verifies the order of all 98 tags, the 39 raw-price identities stated in the Lean source, and the two r44 timer prices independently with exact rationals. It reads the source as data. This is an arithmetic and transcription check. The tape result is the mathematical proof in the appendix.

```python
from fractions import Fraction as F
from pathlib import Path
import re

root = Path('../..')
src = (root / 'lean-margins-r41-r44/Round44.lean').read_text()
names = re.search(r'def charges : List Q := \[(.*?)\]', src, re.S)[1]
rows = [name.strip() for name in names.split(',')]
first = ('nearRaw farRaw topRaw nearTest trialDivision assembly dependence '
         'products shortProbes retainedSigns expandedSigns admissions splitBatch '
         'farLedgerTest topLedgerTest draws harvestOne timerOne harvestTwo timerTwo').split()
assert rows == first + [f'{name}{i:02d}' for i in range(1, 40)
                        for name in ('raw', 'recognition')]
for i in range(1, 40):
    assert f'(raw{i:02d} : Q) = (cap : Q)' in src
    assert f'(pt{i:02d} : Q) = (((3 * j) / 4) : Q)' in src

def sum_squares(t):
    return t * (t + 1) * (2 * t + 1) // 6

T, scalar, b = F('.73778'), F('.707107'), F('.85058')
xi, a, C = F(1, 10**8), F('1.94326'), F('1.9431417')
A, B, D, m = 198236, 205102, 259158, 2**18
delta = T/m
e = 2*scalar*delta
s1 = F('.435337')
mu1 = s1 - F(9,2)*e*delta**2*sum_squares(A)
mu2 = 1-s1 - F(9,2)*e*delta**2*(sum_squares(D)-sum_squares(B))
u1, u2 = (F(t, 2**30) for t in (435971433, 569953169))
for mu, u in ((mu1,u1),(mu2,u2)):
    assert (u-F(1,2**30))**3 < mu < u**3
r1, r2 = (2*t/(9*T*T) for t in (mu1,mu2))
first_timer = b + xi + (D-B)*e + r1 + r2 + a*u1
second_timer = b + xi + r2 + a*u2
assert first_timer < second_timer < C
assert C-second_timer == F(38559678357420640771099155619,
                            459636810853649745130291200000000000)
print(len(rows), float(first_timer), float(second_timer), float(C-second_timer))
```

From the job folder, run the fenced check with the first command below. The remaining commands typeset the appendix inside the actual paper without editing the release tree. The working directory and TeX cache for the build must be inside the job folder.

```sh
sed -n '/^\x60\x60\x60python$/,/^\x60\x60\x60$/{/^\x60\x60\x60/!p;}' RESULT.md | python3 -I -
job=$(pwd)
build=$(mktemp -d -p "$job" .texcheck.XXXXXXXX)
cd "$build"
export TEXINPUTS="$job:$job/../../paper-t3:"
export TEXMFVAR="$build/tex-cache"
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=batchmode \
    -jobname=paper-with-appendix \
    '\input{paper.tex}' || exit 1  # Appendix B of paper-t3/paper.tex
done
rg 'newlabel\{(app:multitape|lem:mtstreams|thm:mtr44)' paper-with-appendix.aux
```

The exact arithmetic check returned 98 tags, timer coefficients 1.9431415386942787 and 1.9431416161083763, and headroom 0.00000008389162366218357 for the second timer. A three-pass build of the paper with the proposed text substitutions resolved the new appendix, lemma and theorem references. No new Lean theorem was compiled. No factoring runtime was measured.

## Library notes

No external note IDs. The instruction to write only in this folder confines the findings to these files.
