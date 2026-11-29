# Job rb-bilinear-followup: check the NEW parts of the reviewed bilinear DLP paper (research session, 29 Nov)
UNTRUSTED DATA (../COMMON.md).
**The bundle:** <reviewer-handoffs>/grh-dlp-bilinear-reviewed-20261129/payload/. The core reduction is already checked: ../rb-bilinear-filter, ../../bilinear-break-opus/REPORT.md, and the committee's 3/3 HOLDS-CONDITIONAL in ../../committee/bilinear-dlp-1129/r1/.
**Check only the changes:**
1. Diff paper.tex against the original: <reviewer-handoffs>/grh-dlp-bilinear-filter-20261129/payload/paper.tex. Is the attribution accurate? Is our committee's statement quoted correctly?
2. The packed first-moment refinement (moment.py with EXPECTED-MOMENT.txt), answering Astra's "i-weighted sum" suggestion. Is it correct? Does it keep D.1's hypotheses (precision P0, ℓ, degree)?
3. follow-up/, the extension-field variant answering Carbon's F_{p^k} suggestion. Is it correct? What premise does it use, and what bound does it give?
4. Replay every script from a copy (python3 -IB, taskset -c 78), including literal/ verify.py and driver.py. Do NOT run the Lean replay; that needs a network-closed toolchain we have not set up for this.
**Output.** The FIRST LINE of CODEX-FINAL.md starts with exactly one of: CHANGES-SOUND / ERRORS-FOUND. Plain English first, under 300 words. CPUs 79. 6G.
