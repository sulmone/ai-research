# Code

Run the original three groups from the package root with `bash code/run_all.sh`. It needs about 9 minutes and 3 cores. Fresh outputs go to `<group>/out/`. The outputs of the original runs are kept in `<group>/recorded/`. At the end the runner calls `compare.py`, which compares every recorded file with its fresh counterpart after a documented normalization (timing lines, installer and PARI messages). The runner exits nonzero if any command fails or any output differs (see [`../CHECKS.md`](../CHECKS.md)). The $L=16$ computations of version 3.2 are in `L16/` and run separately with `bash code/L16/run.sh` (about 4 minutes on 8 cores; PARI/GP 2.15 needed; see `L16/README.md`).

Version 3.3 adds three separate checks. See [endpoint witnesses, endpoint enumeration and localized membership](v33/README.md).

The script comments use the labels of the original working notes. This table maps them to the numbering of the paper ([`../paper/paper.tex`](../paper/paper.tex)).

| Group | Script | What it checks | Label in comments, then in the paper |
|---|---|---|---|
| `modes/` (Barrier 1) | `smith_profile.py [a] [u] [maxblock]` | exact 2-adic elementary divisors of crossing blocks; closed form; merged group block | Theorem 3 → Theorem 2.4 |
| | `padded_check.py` | padded and clustered packets stay linear | Theorem 3 → Theorem 2.4 |
| | `subset_bound_check.py` | mean pairwise valuation of random subsets | Theorem 4 step 3 → Theorem 2.5 step 3 |
| | `tuple_counts.py` | exact tuple counts by weight profile | §2.5 |
| `parity/` (§3, parity) | `hermite_lattice.py a u M ...` | exact 2-adic lattice: what jets determine F(0) mod 2 (needs `cypari2`) | Lemma A, Lemma B → Lemma 3.1, Lemma 3.3 |
| | `net_test.py` | 765 pinned toy decomposition networks; recurrences R0–R2″; the "Lemma A pair" lines are an aggregate test (only the first pair, count 3, separates parity) | Lemma A → Corollary 3.2; §3.4 |
| | `extra_tests.py` | characteristic 2, V-adic, involution candidates (observations only) | Observations C–E → §3.5 |
| | `lemma_check.py` | the witness valuation bound at every grid point | Lemma B → Lemma 3.3 |
| | `net_lattice.py`, `net_index.py`, `net_member.py` | the span of real networks Λ_net; index; witness membership (need `cypari2`) | Lemma B revision → Proposition 3.4, Corollary 3.5 |
| `partial_sums/` (Barrier 3) | `nets.py` | toy Kaarelson §3.1, Bochum-style index and S₃ networks (library) | — |
| | `validate.py .` | network values against brute-force counts | §4.3 |
| | `measure.py . out.json` | cut ranks over Q and F₂ (needs `python-flint`) | Theorems 1, 2 → Theorems 4.2, 4.3 |
| | `s3_robl.py . out.json` | S₃ chain with x_R open | Theorem 2 → Theorem 4.3 |
| | `scaling.py . out.json` | group-law scaling of the requirements | §4.3 |
| | `expander.py out.json` | spectral certificate for random regular graphs (needs `numpy`) | Theorem 3 → Theorem 4.4 |
| | `prop5_check.py .` | fixed-target chains with genericity | Proposition 5 → Proposition 4.6 |
| | `prop5_states.py .` | simulates the original, generic-state and locally tested chains on the same instances; counts accepts and false accepts (added in publication round 2) | Proposition 4.6 |
| | `table.py DIR` | builds `tables.md` from the JSON files | — |

All randomness uses fixed seeds, so the outputs are deterministic. The arithmetic is exact: Python `fractions`, PARI/GP Hermite normal forms, and FLINT ranks. The only floating-point computation is the eigenvalue estimate in `expander.py` (values rounded to three decimals). Pinned versions: cypari2 2.2.9, python-flint 0.9.0, numpy 2.5.5.

**Labels from the working notes.** Some script comments and output headings mention "E2". That is the internal experiment which first proposed the synthetic cut requirement $\min(jk,b)$ (column `E2 synth`). The note discusses it in §4.3. "Astra" in comments refers to the committee reviewer named in the paper, §9. These labels were left unchanged so that the outputs stay byte-identical to the recorded runs.
