**ESTABLISHED, conditional on Dirichlet GRH and corrected KeyBreak.** The fixed-slack coefficient is exactly \(79700976721/32099715000 \approx 2.482918515663\). Raw search at internal level two sets the maximum, leaving \(0.000081484337\) of headroom below 2.483.

I checked the proof against the primary PDF and independently recomputed all 512 private charges and all 14 public and backend charges. The margins remain positive through the final clamped level. The supplement compiled to **9 pages** in network-isolated bwrap.

The result is asymptotic. All three finite test schedules reached the clamp but failed the first private-band guard, which sends those cases to trial division. The effective threshold remains unknown.

[Full page-by-page audit](RESULT.md) · [Independent arithmetic certificate](audit.py) · [Compiled supplement](unpublished:supplement.pdf)