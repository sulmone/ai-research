**Fable seat.**

**G1 — AGREE-OPTIONAL.** Thm 1.1 already names Appendix B / Eqs.(53)–(55); (26),(34),(35) are internal to Lemma 8's machinery, not separate premises, so this is completeness, not a gap. *Fix:* in the premise list append "and the merged-entry, exact-division and pair-load relations (26),(34),(35) used in its proof."

**G2 — AGREE-OPTIONAL.** The space-replay settles it: tuples stored as O(F)-bit index vectors, (26) streamed, single final division; B′≤g³B+poly(s) with ∏g³≤K_j³, and O(F)=poly(b) added per level over O(loglog s) levels stays polynomial. Text §6.4 is terse. *Fix:* add one sentence stating the tuple sum is accumulated outside stored entries, so each level adds only O(F) bits, not multiplicatively.

**G3 — AGREE.** Secondary route, but the weight-magnitude condition is a genuine usage hypothesis. *Fix:* state explicitly "Remark 4 permits integer vertex weights of magnitude <2^{3b²}" as an assumption of Thm 1.2.

**M1 — DISAGREE.** Lemma 2.2 (lem:recover) already reads "At most b+1 counts and one final check a^x=h suffice." Paper is correct; §4 also uses (b+1). No fix.

**M2 — AGREE-OPTIONAL.** *Fix:* add "k=0 is the least-significant bit (LSB-first)."

**Next steps**
1. Obtain [2]'s Appendix B and verify (26)/(34)/(35) interfaces directly — payoff: closes the 60%→high gap on §6; milestone: confirm Definition 7's width cap matches §6.2's 2v truncation.
2. Independently check LZR Lemma 2.3 parsimony and degree O(b^{3/4}) — payoff: removes the one unconditional load-bearing import; milestone: one worked (i,j) with unique witness.
3. Replay §7's Remark 4 weight bound against [6] — payoff: upgrades Thm 1.2 from sketch; milestone: confirm 2^{3b²} weights survive low-degree marking.