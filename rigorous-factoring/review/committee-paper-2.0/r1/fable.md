## (1) Overclaims
Statuses, numbers and the "under study" conditional are faithfully labelled; novelty is correctly scoped ("no comparison claim with GNFS", r03 attributes the skeleton to KeyBreak/Nielsen). Two soft spots:
- The **headline "committee 3/3"** rests on estimate (6), which one seat only accepted *conditionally* and which you call the main risk. Disclosed, but the words "committee 3/3" slightly oversell an unconditional consensus. Keep, but the history-table caption footnote should repeat "(one seat conditions on (6))" as it does in `constants.tex`.
- **Carbon is simultaneously a committee seat (voted r20 established) and the "independent referee … outside the committee."** Describing its ladder review as *independent* overstates independence. FIX.

## (2) Carbon's findings / dispute
Both findings represented accurately: r04 Toom–Cook exposition gap (adopted, SS citation, frozen file unchanged, no coefficient moves) and guard (29) as an open check on r19(right)–r23. The dispute is handled correctly: Carbon "judged sound," but you do **not** upgrade (obeys `constants.tex`'s "never upgrade DISPUTED by audit alone"). Good.

## (3) Conditional vs coverage note
Consistent. Paper says C_σ "very likely fails … pending a column-count lemma; not proved" — matching the note's "rank lower bound still required." The "(38) not refuted" paragraph mirrors the note. Note that this is *more conservative* than Carbon's "provably false" claim; following the note is the right call.

## (4) Math/citation
No hard error. Checked: (64/9)^{1/3}=(8/3)^{2/3}=1.92300; 3(8/15)^{1/3}=2.4328; barrier algebra; monotone ladder r18>r19>r20. The conditional "95527/50000=1.91054" exceeds its largest listed row (382107/200000) by 1/200000 — fine as a stated upper bound, consistent with r23.

## Verdict
**FIX FIRST** (one edit): in §lowerrungs and §risks, state that Carbon is the same system as a committee seat, so its referee run is **not independent of the committee**. Otherwise READY.

## Next steps
1. **Replace the r04 frozen exposition with the SS proof in the supplement** (not just a citation in paper.tex): payoff — removes the only live exposition GAP; milestone — audited diff showing the ledger exponent 2b replacing 35b/17.
2. **Obtain the KeyBreak PDF and check G.4/G.33/G.37 for any Y_max³ dependency**: payoff — closes guard (29), de-disputing r19(right)–r23's floor; milestone — a line-referenced note confirming ≤ two parents / one child per query.
3. **Prove or refute the old-field rank lower bound in the coverage note**: payoff — converts "C_σ very likely fails" into a theorem (or saves the redesign route); milestone — a column-count lemma bounding retained independent o-columns below L[σ].