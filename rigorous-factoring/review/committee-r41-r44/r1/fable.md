Note: 'Seat 1/2/3' inside this answer are internal panels of the Fable seat, not the three committee seats.

# Referee panel: rounds r41–r44

Shared framing: the four rounds are re-parameterizations of the accepted r22 construction that offload the residual coordinate(s) into timed recursive calls to an *already‑fixed* subroutine (r41,r42→r22; r43→r42; r44→r43/r42), freeing bit‑budget to retune the dominant auxiliary‑field cost. There is no self‑reference: each subroutine constant is frozen and only runs on residuals of size N^μ, μ<1/2, so its row (a·μ^{1/3}, well below C) is never the binding cost. I take r22, the corrected KeyBreak estimates, r09, GRH/RH, and the prior sub‑audits as given.

---

## Seat 1 (dependency focus)

**(1) No forbidden input.** The open items are quarantined to the *Variant B 382107/200000* track: the coverage/rank obstructions live in (78),(80),(96),(100),(108) and are each stamped GAP and never invoked downstream. r41–r44 obtain their split probability from the H.3 small‑divisor guard plus the r22‑style bank/E.5 argument on hard inputs ((109)–(112),(115)–(119)), which use only the standing premises. (38),(71),(71′),C_σ do not appear. Each file explicitly marks only the 382107/200000 epoch GAP.

**(2) r41 sound.** (110)–(112): every test is charged before it earns its rebate; E[W]≤L[E] holds as a work bound independent of success (the GAP is only split probability), and E[W]/p_N≤L[E]/(ηα_N)=L[C] even at u_N=0. Restart debit δ=C−E=7033/200000 is the gate exponent; proved.

**(3) Sound as far as recomputable.** r42's 5/11<1/2 is the correct worst‑case (removed 5/16 over surviving 11/16); r43's 2X₁X₂<N gives unique scaled recovery (117); r44's (120)–(122) timer integrals telescope under interleaving. All exponential rows (auxiliary ties at C; linear algebra 2b; products 35b/17; node count 39(1+q_sM_c)^{38} poly) sit below C in the ledgers.

**(4) Vote: accept 1.9431417 (r44).** MINOR: r44 p.164 cites (26) wrongly (a §19 contact equation); audit re‑derives via §16/§23 — fix in source. Caveat: acceptance is conditional on the premise tower and on the sub‑audits being exact at the 10⁻⁷–10⁻⁸ margins I cannot independently reproduce.

---

## Seat 2 (accounting/conservatism focus)

**(1) No forbidden input**, concur with Seat 1; the GAP rows are genuinely off the critical path.

**(2) r41 accounting is sound** but load‑bearing. The whole 1.94570 rests on "recovery alone attains C" — Variant B+gate only protect a potential E‑benefit. So r41 is effectively r22 retuned (new m=2²⁸ schedule) with r22 offloaded onto two N^μ residuals; the 53 auxiliary boxes tie at 1.94570 with headroom >2.23×10⁻⁸. Charging: every failed epoch is charged through its last test (pending‑rebate rule in (110),(116)); restart bound proved in (112).

**(3)** r42/r43/r44 steps are internally consistent; I verified the headline arithmetic (49/20000, 1/10000, 83/10⁷, exclusion gap 13/2500000). The r44 exclusion is *model‑bound* (shared base + pending‑factorial charge (116)); it is not a complexity lower bound, as the researcher states. Every exp(Λ) cost is charged.

**(4) Vote: accept 1.94315 (r43); hold r44 as MINOR pending recompute.** My reservation is narrow: r44's margin structure is uniquely fragile — the 38 auxiliary rows tie *exactly* at C₊ while the second residual timer sits only 8.39×10⁻⁸ below, and the exclusion leaves only 13/2500000. At that scale a single non‑uniform o(1) in the inherited moment transfers, or one rounding direction in (121)–(122), flips the ruling. I would certify r44 only after an independent re‑run of the witness ledger and the two covers with disclosed rounding modes. r41–r43 have comparable but less knife‑edge dependence.

---

## Seat 3 (numerics/exclusion focus)

**(1)** Concur: no use of the open Variant B split, (38),(71),(71′),C_σ.

**(2)** r41 recovery accounting sound; (112) is a clean renewal/amortization and the debit is proved.

**(3) Character and lattice/timer steps.** r42: 5/11+o(1) is correct given 3/4 field + 1/16 public‑elliptic deletion and GRH negligible cell sums; shared‑terminal‑band collisions subtracted at o(1/I) — the one genuinely new step over the asymmetric‑shapes proposition, and it holds. r43: scaled lattice determinant NX₁X₂>2(X₁X₂)² with X₁X₂≤N/16 gives unique recovery (matches FLINT unequal‑bound reconstruction); decoder fixtures agree. r44: timer bound min(Ar,x³/a³), single cubic root u enclosed on 2⁻⁷² grid, integer/exact acceptance — a legitimate rigorous‑numerics certificate, cross‑checked by the 160‑tick DP (0.98554<1). All exp(Λ) rows charged below C.

**(4) Vote: accept 1.9431417 (r44).** MINOR: the p.164 (26) misreference (corrected in audit); the exclusion is model‑bound, not hardness. I accept because no FATAL/GAP in the forbidden‑input sense exists and both the witness and the exclusion carry independent exact‑arithmetic certificates. I flag, not block, the fragility: everything hinges on the uniformity of inherited o(1) terms and on r22/r42/KeyBreak being exact.

**Panel outcome:** 2–1 to certify **1.9431417 (r44)**, dissent holding at **1.94315 (r43)** pending an independent witness/exclusion recompute. No FATAL; one shared MINOR (r44 citation). Unanimous that the 382107/200000 Variant B bound stays open and unused.

---

## Next steps
1. **Independent recompute of r44's binding margins** (second‑residual row vs C₊, and both exclusion covers) with explicitly disclosed rounding directions, in a fresh arithmetic stack not importing audit.py. Payoff: converts the 2–1 r44 vote to unanimous or exposes a flipped ruling. Milestone: reproduce 999999975187/10¹² and the 8.39×10⁻⁸ headroom bit‑for‑bit.
2. **Isolate and certify the "η>0 split probability on every hard input" lemma** as a standalone, premise‑only statement reused by r41–r44, decoupled from Variant B. Payoff: removes the main dependency ambiguity in Q1 and lets future rounds cite one audited lemma. Milestone: a self‑contained statement + audit with no reference to (38),(71),(71′),C_σ.
3. **Stress‑test uniformity of the inherited KeyBreak moment o(1) terms** across the 38–53 iterated levels (the D^{6A} propagation), since every rung's survival depends on it. Payoff: identifies whether the thin margins are robust or artifacts of a non‑uniform o(1). Milestone: an explicit effective bound on the propagation loss at fixed depth 38.