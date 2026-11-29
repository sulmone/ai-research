# Open proofs and premises

**`sorry`: none.** Every module is closed. All 7,724 axiom reports in [AXIOMS.txt](AXIOMS.txt) list only `propext`, `Classical.choice` and `Quot.sound` (some list fewer). No module uses `native_decide`.

**Premises outside Lean.** The theorems are about finite rational ledgers, exclusion covers and enclosures. The analytic and algorithmic assumptions behind the charges of each round remain paper-level premises ([RESULT.md](RESULT.md)). `Round10.lean` restates the r09 maximum from [../lean-ledger/](../lean-ledger/) and is checked in that package.
