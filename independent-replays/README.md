# Independent Lean replays

Four reports describe checks of existing Lean proofs. Each identifies its targets, inputs, checker and coverage. AI systems prepared and checked the evidence. The authors report no human peer review. This snapshot includes no separate committee verdict. [Credits](AUTHORS.md) · [Prior work](NOVELTY.md) · [Audit reports](AUDIT.md)

| Result | What Lean checked |
|---|---|
| [Cureton–Thorner zero-free region](records/dedekind/REPORT.md) | Both solution theorems match the challenge. All 5,510 modules compiled. Stock checks on two machines cover 5,509 distinct modules. The remaining stock check ran out of memory at 120, 148 and 219 GiB. A separate Lean kernel driver accepted its one local declaration. |
| [Xu’s Artin primitive-root theorem](records/xu/REPORT.md) | A second machine compiled all 3,214 modules. The infinitude theorem and its prime set match the challenge. The final second-machine ledger records stock passes for all 1,684 scheduled Xu modules, including the reference challenge. The other 1,530 modules have compilation records. |
| [Conditional deterministic discrete logarithms](records/detdlp/REPORT.md) | The rebuilt root checks at Formalpedia’s published type. The theorem takes both Appendix D assumptions. The replay supplies the reduction, leaving those assumptions open. |
| [GRH bridge with constant 21/5](records/bridge/REPORT.md) | A second machine rebuilt the bridge and stock-checked all 270 bridge modules. All 120 axiom records match the first machine. The bridge proof code and its build scripts belong to a separate GPL project. This release includes its historical checker results and hashes for 320 bridge-repository files and 36 package-A files. The published GPL revision differs from the replayed inputs in five documentation files and the package-A pin; a separate release-revision check verifies that delta. [GPL repository](https://github.com/sulmone/ai-research-gpl/tree/main/grh-lean-bach-bridge) · [Release delta](records/bridge/release-delta.tsv) |

Run these commands in this directory. The first command verifies the listed package files. The second summarizes the recorded coverage. Compare its output with the published summary. [Expected output](records/summary.log)

```sh
sha256sum --quiet -c SHA256SUMS
python3 -IB tools/check_records.py
```

See CHECKS.md for the three public-source replay recipes and the requirements for the historical bridge run. This Apache-2.0 package distributes reports, measurement records and audit tools. Obtain upstream proof sources from their owners. [Reproduction instructions](CHECKS.md) · [Source pins](records/pins.tsv) · [License](LICENSE) · [Third-party attribution](NOTICE)
