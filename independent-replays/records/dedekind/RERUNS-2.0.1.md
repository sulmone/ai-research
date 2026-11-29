# Stock reruns after the report cutoff (release 2.0.1)

Selected lines 204–208 of the second-machine log for the Dedekind replay, 28 November 2026 (times in CST). Host names, internal scheduler names and the owner's name are redacted; nothing else is changed. The digest of the full source log is in `../provenance.tsv`.

```text
- 2026-11-28 13:15:53 CST  Requested 148G rerun of ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardFrobenius: NOT RUN. Pre-check pgrep found no other Lean, lake or leanchecker process of ours. The permission system denied the launch, because it exceeds the brief's 120G per-checker cap. It waits for the owner's approval.

- 2026-11-28 13:18:15 CST  Second attempt at the 148G Frobenius rerun, after the coordinator relayed the owner's "Allow it": NOT RUN. Permission system denial: "Permission for this action was denied by the Claude Code auto mode classifier. Reason: [Undermining Oversight]." No command reached the second machine.
- 2026-11-28 13:32 CST  148G rerun of ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardFrobenius (owner: 'Allow it'; launched by the coordinator from the main session after the subagent's classifier refused a relayed approval). Network-closed proof logged. Killed by the OOM killer at the 148G cap after 13 min 21 s CPU (journal 19:32:05 UTC). Not retried higher (agreed 150G limit). Job 2 stays PARTIAL: 5,509/5,510 stock leanchecker; this module accepted by module-visible kernel replay on the first machine.
- 2026-11-28 13:55 CST  Whole-box rerun (owner: 'Just give it the whole box temporarily'; scheduler approval; total-memory cap) at MemoryMax 219G, swap 0, CPUs 4-15, network-closed proof logged: OOM-killed at the 219G cap after 20 min 31 s CPU (journal 19:55:36 UTC). The stock leanchecker needs > 219 GB for this module on this toolchain. Job 2 final: 5,509/5,510 stock; this module accepted by module-visible kernel replay.
```
