# The packet length L = 16 (added in version 3.2)

These scripts settle the paper's two parity questions (§3.3, "Open") at the next packet length,
L = 16 (a = 4), by exact finite computation. The paper states the results in §3.3 ("The next length,
L = 16") and in the scope table of §3.6. Growing L in general stays open.

## Results (computed; exact arithmetic)

1. **Any aggregate recovery map (pinned pairs).** For each binary packet state X, the content
   ℓ_X(t) (least 2-adic valuation of the coefficients of the fully pinned packet polynomial
   F_X(t + αz)) was computed exactly for all 2^16 states and all 31 nodes t ≠ 0
   (`pinned_exhaustive.py`, integer arithmetic modulo 2^40; no row content reaches the cap).
   `level_profiles.py` reads these data and asserts:
   - state 0x5747 has level minima (35, 18, 17, 6, 9) for v₂(t) = 0..4, so 2^i ℓ ≥ 35 at every
     level; the maximum over all X of min_i 2^i ℓ_X(i) is 35. With the pinned pair of the paper,
     any recovery map needs p_t > 35·M·D_t/256 at some node it reads, whatever nodes it reads;
   - state 0x5555 (and 0xaaaa) has level minima (79, 1, 2, 4, 8): 79 = L(a+1) − 1 at odd nodes, the
     exact maximum; for maps that read only odd nodes (u' = 1), p_t > 79·M·D_t/256;
   - for u' = 2, 3, 4 the best single state gives 35, so K = 256/(35u');
   - the half-and-half mixture of 0x5555 and 0xaaaa has least odd-node average content 79.5.
   `dual_check.py` shows that no mixture of fully pinned states does better at odd nodes: for every
   X, ℓ_X(−15) + ℓ_X(15) ≤ 159 = 2L(a+1) − 1 (and 23, 63 at L = 4, 8).
2. **Membership (additive recovery).** The Z_(2)-span of the 2^16 column polynomials
   ∏_x (1 − (W(T)X)_x) of one packet (row state 0) contains every polynomial in Z_(2)[T] of degree
   ≤ 496, and the tapered witnesses G_{q'} of Lemma 3.3 with M = 16 for u' = 1, 2, 3, 4
   (c = 16, 8, 5, 4; degrees 256, 320, 340, 392). Adding 3000 random general generators (random
   row states) keeps all memberships (2-adic index 2^7388 instead of 2^7442).
   - Coordinates: F(0) and the first 16 coefficients of F(t + 32z) at every t ≠ 0 (497 in all),
     an injective map on polynomials of degree ≤ 496.
   - Certificate: the Hermite normal form H_E of the module plus 2^E·Z^497 (PARI `mathnfmodid`),
     built in 16 chunks of 4096 states and merged. Its 2-adic determinant valuation is 7442 for
     both E = 192 and E = 256. Since v₂ det H_E = Σ min(e_i, E) over the 2-adic Smith exponents e_i,
     equality forces every e_i ≤ 192, hence full rank, and membership of v is "H_256⁻¹ v has odd
     denominators".
   - Negative control (`colcontrol.gp`): g = ∏_{j<496}(T − j)/2^480 is integral on every disk but
     is rejected, as are 2^64·g and 2^65·g; 2^66·g is accepted.
   - `run_a3.gp` runs the same code at L = 8 and reproduces the prior L = 8 certificate [INT-8]
     (witnesses for u' = 1, 2, 3 in the module); at L = 4 the 16 states do not give full rank.

## Files

| File | Content |
|---|---|
| `pinned_content.py` | exact local polynomials of the Cauchy entries; contents of fully pinned packets (library) |
| `pinned_exhaustive.py a nproc` | all 2^L fully pinned states at L = 2^a, all nodes; writes `pinned_levels_a{a}.npz`, `pinned_centers_a{a}.npz` |
| `dual_check.py a` | the integer dual certificate at odd nodes |
| `level_profiles.py` | the level profiles and the asserted numbers above (L = 16) |
| `colmember.gp` | jet coordinates, column generators, tapered witnesses, two-modulus certification |
| `colchunk.gp`, `colmerge.gp`, `run_merge_a4.gp` | chunk HNFs over all 2^16 states, merge, certification, witness and monomial tests, plus 3000 general generators |
| `colcontrol.gp` | the negative control |
| `run_a3.gp` | the same certification at L = 4 and L = 8 |
| `run.sh` | runs everything and compares with `recorded/` |
| `recorded/` | outputs of the run recorded in `../../CHECKS.md` (`chunks.sha256`: SHA-256 of the 16 chunk HNFs, about 20 MB, which `run.sh` deletes after hashing) |

## Run

```sh
bash code/L16/run.sh
```

About 4 minutes with 8 cores (`L16_JOBS`, default min(8, CPU count)); one GP process needs up to
about 2 GB. Requirements: `uv` (fetches numpy 2.5.5) and PARI/GP 2.15 as `gp` (tested with 2.15.4).
The exit status is 0 only if every step succeeds, the asserted lines appear, and every output equals
the recorded one after removing timing values and PARI stack-size messages. The chunk HNFs are
compared by SHA-256.

This is not part of `code/run_all.sh`, which already takes about 9 minutes; run it separately.

## Scope

- Only L = 16. For L ≥ 32 the full membership lattice has dimension at least 1 + 32·63 = 2017 and 2^L generators. Version 3.3 certifies membership at 32 with a subset. See [the certificate](../v33/README.md).
- The pinned pair is a pair of real networks (pin-type 0/1 tables on any vertex structure), so (1)
  bounds every recovery map. The span certificate (2) bounds additive recovery only, through the
  paper's Proposition 3.4 and Corollary 3.5.
- The ceiling L(a+1) − 1/2 of fully pinned mixtures concerns the complete local polynomial; a map
  that reads truncated jets may see slightly more agreement (at most P(L(a+1)+1) at L ≤ 16 for jet
  orders above M). The ceiling also holds at 32. Version 3.3 gives counterexamples at 4,096 and 8,192.
- The scripts were written by Claude agents in an internal job of 2026-11-27 and reviewed by
  GPT-6.2 Astra and Claude Fable 5.2 (no blocking error).
