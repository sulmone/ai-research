**Fable seat — v2 review**

**(1) Correctness.**
(a) **MINOR→none.** Theorem 1.1's premise is exactly v1's Anthropic list (Lemma 8, Thms A/B, (26), (34)–(35), App. B (53)–(55)) plus LZR Lemma 2.3 "proved without any unproved premise." That matches the brief and the audit. No new premise. Confirmed.
(b) **No GAP.** Doubling: x<L≤2P≤2x<x+d isolates one hit; count 1≢0 even at p=2; x=0, M=1, and the cap are handled (Lemma 2.3/Prop 2.4). Sound.
(c) **No GAP.** Lemma 3.2 radix s=1+2b+3b⌈log₂(n(p−1))⌉ with coefficient mass M²Cᵏ<R/2 is correct; signed intermediates are confined to the evaluator (Remark 3.3, §6.4) and only the final scalar is decoded. The F₄ "radix-2 fails / mod-p-direct fails" sanity checks are right.
(d) **MINOR, correctly scoped.** §8 pairing: e(Q,Y)=e(P,Y)ˣ, so the least log in F_{pᵏ}^× equals the curve log **provided e(P,Y) has order exactly ℓ** (nondegeneracy). The text assumes this via "given the pairing data" but should say it explicitly. Flagged unaudited, rate 2^{O(B/√log B)}, B=⌈k log₂p⌉, useful only for small k, subgroup-order sharpening left D.1/open. Scoping is right.
(e) **Resolution.** The conservative statement — coordinate-selector route *audited under D.1 only* — is the correct one. The audit's remark that those Boolean graphs "could use the §6 evaluator" is plausible (the §6 evaluator contracts closed integer networks) but unverified. v2 records it and explicitly does not rely on it. So my v1 "D.1-only" reading stands for what is established; the §6 extension is an unchecked remark, properly quarantined. No error.
(f) **Correct.** Remark 7.1 keeps Mazor–Pass for n=1; the n>1 sketch is unrated/unreviewed, so Theorem 1.3 stays prime-field. Faithful.

**(2) Faithfulness.** Text matches proof and audit. Long, Meletiou (GF(p,k)), LZR, Tulsyan, and the randomized small-characteristic work (Adleman–DeMarrais, BGJT, GKZ, KW, Cogentic) are all credited; Wells credited. The deterministic q^{1/2+o(1)} baseline for n>1 is honestly marked unconfirmed (TODO). The stale v1 "did not inspect 28 Nov PDF" is replaced by the metadata-update note. One residual: the **title** says "in every finite field" while the result is every *explicitly presented* field (no construction of f, no presentation transfer). The abstract and §9 state this, so the title is marketing, not an overclaim in substance.

**(3) Abstract.** Accurate; comparison, small-characteristic caveat, and "elliptic curves not covered" are all correct. No AI-attribution sentence (that lives in §11). Good.

**(4) Verdict: READY-WITH-EDITS.**
- §8: add "where e(P,Y) has order ℓ" so the least field log equals the curve log.
- Title or abstract first line: insert "explicitly presented" to match §9 scope.
- §1.6: keep the §6-evaluator remark explicitly as unverified (already done) — no change needed if that wording stays.

**Next steps.**
1. **Lean-formalize doubling isolation + the packing bound** (currently excluded). Payoff: removes the last off-by-one/carry risk at p=2 and M=1. Milestone: `first_prefix_unique_hit` and `‖P_I‖_∞<R` compile with zero `sorry`.
2. **Audit the §8 pairing composition.** Payoff: promotes a real curve corollary. Milestone: a one-page rated note fixing nondegeneracy of e(P,Y) and the F_{pᵏ} entry oracle.
3. **Independent re-derivation of Anthropic's e_j=O(1/√log N) rate (41)–(45).** Payoff: de-risks every bound at once. Milestone: constants reproduced by a second party.