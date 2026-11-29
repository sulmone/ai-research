REVIEWER RULES: you are a reviewer only. Your only output is your answer.

The authors made these changes after your final referee report (and after you, in a separate thread, reviewed the alternative proof of (6) and found it sound):
1. Appendix A adds the alternative proof of estimate (6) verbatim (RH only; avoids Younis, bound (7), the finite Euler product; at most X^{1/2+o(1)} exceptional centres). §8.1 cross-references it. An independent AI referee audit rated the original argument and the alternative both correct (SIX-CONFIRMED); the committee recommended adding it as an appendix.
2. Theorems 1–2: the multitape refinement is now in the "Assume" clause; (6) is pointed to as proved twice.
3. §1.1 opens: "Throughout, 'established' (or ESTABLISHED) means that a result passed a frontier multi-model AI audit; no human has verified any step."
4. r41 (§24.1): a sentence explains that recovery calls r22 only on the size-checked residuals, inside the per-attempt work bound E W <= L[E] of (111), so the restart debit 7033/200000 is the only cost above E.
5. S1 quotes Cureton–Thorner Theorem 1.1 verbatim (p. 3 of the preprint) and their abstract's statement that the result was proved and formalized in Lean (AxiomProver); the replay of that formal proof is described.
6. Separately, an AI referee found that a sequential-tape implementation of the r44 square-root back end costs at most 0.85058 (part of the multitape refinement); not in this text.
The complete revised paper follows. At maximum effort, under 500 words:
(1) For each finding in your final report, say RESOLVED / IMPROVED / UNCHANGED, with a reason.
(2) Anything new or wrong introduced by these edits?
(3) Your verdict now, and how you would characterise the result's significance and status in one or two sentences, as you would to an editor.

===== FULL REVISED PAPER TEXT
   Factoring every integer N ≥ 2 in expected randomized bit time
                         LN [1/3, 1.9431417]
    assuming RH, GRH for Dirichlet L-functions and the corrected KeyBreak estimates

                                  Anonymous authors (review copy)

               29 November 2026           (public release 2.0; draft for expert review)


                                                  Abstract
          We give a randomized algorithm that outputs the complete prime factorization of every
      integer N ≥ 2 and, for each fixed N , runs in expected bit time LN [1/3, 1.9431417 + o(1)].
      The bound assumes the Riemann hypothesis, GRH for Dirichlet L-functions and the analytic
      estimates of the KeyBreak manuscript with published errata; it also uses the unconditional
      zero-free strip ℜs > 31/32 for Dedekind zeta functions of Cureton and Thorner. KeyBreak’s
      analysis of a similar descent gives 2.97; the heuristic constant of the number field sieve is
      (64/9)1/3 ≈ 1.923. We close most of that gap with three main ideas: a descent cutoff that
      shrinks the excess above the factor base; elliptic-curve screening of private primes, made rigorous
      by a new estimate for smooth group orders in short intervals; and timed recursive calls on the
      residual coordinates. We also show where this design stops. Certifying a nontrivial split costs
      a private screen on every row; in the certified private-row model this keeps the constant above
      1.923, and whether that model covers rounds r41–r44 is unchecked. A proposed route below
      1.923 fails because its rank hypothesis is false on balanced semiprimes. The result is asymptotic
      and is not a cryptographic break. Every coefficient comes with exact-arithmetic ledgers and
      independent AI audits.


Contents
1 Introduction                                                                                              1
  1.1 Status of this work . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .         1
  1.2 Context . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .         2
  1.3 Results . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .       3
  1.4 What is new in this descent . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .           5
  1.5 Status of the claims . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .          6
  1.6 The lower rungs and the resolved dispute . . . . . . . . . . . . . . . . . . . . . . . .              6
  1.7 Organization . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .          8

2 Model of computation and conventions                                                                       8

3 Premises                                                                                                  9

4 Main results                                                                                              10




                                                      1
5 The algorithm                                                                                         11
  5.1 KeyBreak’s skeleton . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .       11
  5.2 Changes made in this line . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .       12
  5.3 The algorithm on one page . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .         13
  5.4 The cost rows . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .     13

6 Proof, part I: rounds 03–04                                                                           13
  6.1 What the common-cutoff ledger can certify . . . . . . . . . . . . . . . . . . . . . . .           13
  6.2 Finite schedules and the excess-contracting cutoff . . . . . . . . . . . . . . . . . . . .        14
  6.3 Uniform densities on the new levels . . . . . . . . . . . . . . . . . . . . . . . . . . . .       14
  6.4 Admission, Jacobi signs and the 7/3 ledger . . . . . . . . . . . . . . . . . . . . . . .          14
  6.5 Faster arithmetic in probe proposals (round 04) . . . . . . . . . . . . . . . . . . . . .         14
  6.6 The Jacobi-ledger floor . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .     15

7 Proof, part II: rounds 05–07                                                                          15
  7.1 One descent cutoff per private band (round 05) . . . . . . . . . . . . . . . . . . . . .          15
  7.2 Short probes . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .      15
  7.3 Sharp infimum with band-dependent cutoffs . . . . . . . . . . . . . . . . . . . . . . .           16
  7.4 A smaller terminal mean (round 06) . . . . . . . . . . . . . . . . . . . . . . . . . . .          16
  7.5 Infimum with the revised mean condition . . . . . . . . . . . . . . . . . . . . . . . .           16
  7.6 The optimal finite private grid (round 07) . . . . . . . . . . . . . . . . . . . . . . . .        16

8 Proof, part III: the elliptic private screen (round 08)                                               17
  8.1 Estimate (6) . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .    17
  8.2 Elliptic splits . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .   18
  8.3 Price and confidence . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .      18
  8.4 Supply and stopping . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .       18
  8.5 The r08 ledger . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .      19

9 Elliptic screening at the public top and a sparse kernel (round 09)                                   19

10 Round 10: the Gaussian scale at a change of level                                                    20

11 Round 11: cancelling the old ideal and transferring a rational prime                                 20

12 Round 12: a finite chain of rational corrections                                                     21

13 Round 13: the exact infimum of the correction chain                                                  21

14 Round 14: one same-field ideal step                                                                  22

15 Round 15: the floor of the same-field family                                                         23

16 Round 16: five successive bridges and a small-divisor race                                           23

17 Round 17: the exact floor of successive bridges                                                      24

18 Round 18: one rational entry with a same-field ideal descent                                         25

19 Round 19: the exact one-bank floor with local root moduli                                            25


                                                    2
20 Round 20: a 119-level witness at the one-bank floor                                                  26

21 Round 21: a size gate before a recursive residual call                                               27

22 Round 22: the fixed Hybrid R witness                                                                 28

23 Round 23: ordinary records in the original private field                                             28

24 Rounds 41–44: timed residual calls below 1.94571                                                     29
   24.1 Round 41: a priced recovery branch . . . . . . . . . . . . . . . . . . . . . . . . . . .        29
   24.2 Round 42: finish one coordinate before the other . . . . . . . . . . . . . . . . . . . .        30
   24.3 Round 43: a rectangular private lattice search . . . . . . . . . . . . . . . . . . . . . .      30
   24.4 Round 44: a shared base and two residual timers . . . . . . . . . . . . . . . . . . . .         31
   24.5 Review of rounds 41–44 . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .      32

25 Limits and barriers                                                                                  32
   25.1 The terminal-step barrier . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .     32
   25.2 Other model floors . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .    33
   25.3 No comparison claim with GNFS . . . . . . . . . . . . . . . . . . . . . . . . . . . . .         33
   25.4 Crossover and effectivity . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .   33

26 Limits of this design                                                                                33

27 The conditional route below 1.923: hypothesis refuted                                                34

28 Known risks                                                                                          36

29 Verification record                                                                                  38

Acknowledgements and credit                                                                             39

A A second proof of estimate (6)                                                                        40


1     Introduction
1.1   Status of this work
Throughout, “established” (or ESTABLISHED) means that a result passed a frontier multi-model
AI audit; no human has verified any step.
   Theorems 1 and 2 assume a paper-level refinement to the multitape machine model (Section 2),
and their proof rests on estimate (6); Section 28 lists both risks. Estimate (6) has two proofs under
RH: §8 and Appendix A; the second avoids Younis’s short-interval theorem and the finite Euler
product. An independent AI audit confirmed both (SIX-CONFIRMED) [21], and every outside
read now finds the earlier sign objection unfounded. Both proofs and all audits are AI-generated
and AI-reviewed; neither is human-verified or formalized. A human analytic number theorist should
check the explicit-formula step and the cycle bound first.




                                                    3
Review. Every round with a coefficient has an independent AI audit; all review is by AI systems,
as the note on page 1 says. A three-seat AI committee accepted 1.94571 (round r22) three of three
after one seat withdrew its dispute about the rounds below 1.998, and then accepted 1.9431417
(round r44) three of three, both on 29 November 2026. The Fable seat’s internal panels split 2–1;
the dissenting panel’s condition, an independent recompute of the r44 margins in a fresh arithmetic
stack, was then met (rb-r44-recompute: R44-CONFIRMED) [18]. A four-seat red team read the
rounds down to 1.998. Three seats found no fatal error. The fourth seat rated estimate (6) fatal;
other reviews recompute the bound in (6) as written, and the committee accepted (6), one seat
conditionally (Section 8).

Scope. The result is a conditional asymptotic upper bound. Its constant exceeds the heuristic
GNFS constant (64/9)1/3 ≈ 1.92300. It is not a cryptographic break, and no implementation or
timing comparison at cryptographic sizes is reported. We make no claim of beating the heuristic
number field sieve. The three premises are the Riemann hypothesis, GRH for Dirichlet L-functions,
and the analytic estimates of the KeyBreak manuscript as corrected by a published audit (Section 3).
The proof also uses two supporting theorems. One is the unconditional zero-free strip ℜs > 31/32
for Dedekind zeta functions of Cureton and Thorner, an unrefereed preprint with a Lean replay,
used by the short probes of r05–r09; the audits and the committee call its use the r09 short-probe
premise. The other is Younis’s theorem on smooth numbers in short intervals, which holds under
RH. The algorithm modifies KeyBreak’s multilevel descent and our staged-screening variant at
2.495; Section 1.4 lists every new ingredient, from the excess-contracting cutoff, binary Jacobi
signs, polynomial-length probes, the quantified diagonal, the optimal private grid and the elliptic
private screen with its smooth-order estimate in half-Hasse intervals, through auxiliary fields, the
same-field cleanup of up to 119 levels and the size-gated recursive call, to the r41–r44 devices: timed
calls of fixed earlier programs on both residual coordinates, a priced recovery branch, sequential
screening of the two coordinates, a rectangular lattice search and two residual timers on a shared
base. Every coefficient is labelled with its review status.

Limits. Under the terminal-step charges of this accounting the coefficient cannot go below
(64/9)1/3 . For the shared-base two-timer model of r44 an exact certificate excludes 1.9431365;
this is a bound for that model, not a lower bound for factoring. An analytic exclusion by an
independent reviewer system rules out every coefficient at or below 1.923 in the private-row model
that its certificate specifies. A conditional route below 1.923 was studied. Its variant B has ledger
coefficient 382107/200000 = 1.910535 under a rank hypothesis (71′ ). An audit refutes (71′ ) for
variant B’s pools: supply is proved, but on balanced semiprimes the chance of an early factor or
a dependent batch is o(1). A referee report finds a restart route logically open but not supported
(Section 27). No value below 1.923 is claimed.

1.2   Context
Write LN [α, c] = exp (c + o(1))(log N )α (log log N )1−α and Λ = Λ(N ) = (log N )1/3 (log log N )2/3 .
                                                         


Rigorous L[1/2]. Lenstra and Pomerance proved an unconditional expected running time
LN [1/2, 1 + o(1)] for factoring with a class-group algorithm [55]. For three decades this was the
best rigorous exponent for general inputs.

Heuristic L[1/3]. The number field sieve (NFS) has the heuristic running time LN [1/3, C], with
C = (64/9)1/3 = 1.92299942707 . . . [56]; this constant is heuristic, not proved; Coppersmith’s

                                                   4
variant has heuristic constant about 1.902 [57]. Lee and Venkatesan proved that a randomized
NFS finds a square congruence in expected time LN [1/3, (64/9)1/3 ] [58]; their bound for a nontrivial
congruence depends on a conjecture. Le Gluher, Spaenlehauer and Thomé analysed the lower-order
terms of the heuristic estimate [59].

KeyBreak. In November 2026 the KeyBreak Cryptanalysis Agent posted a variant of NFS based
on a multilevel descent [1]. Assuming GRH for Dirichlet L-functions, it factors every N ≥ 2 com-
pletely, with multiplicities and termination on every
                                                  p random tape, in expected bit cost LN [1/3, 2.97]
(the largest charge before rounding is 62/25 + 76313/322500 = 2.96644 . . .). It also proves an
unconditional bound LN [1/3, 1013 ]. KeyBreak states that its descent builds on Kasper Nielsen’s
factoring-connection manuscripts [2], which give the weights for requests between levels, the private-
root construction, square certification and recursion on smaller inputs. The KeyBreak manuscript
has not been refereed. A three-seat AI committee of ours found its conditional bound established
after three errata (Section 3).

Unconditional L[1/3] claims. José Brox posted an unconditional fixed-input expected bound
LN [1/3, 14.1] on 27 November 2026 [63]; an AI audit of ours found the argument complete, and
it has not been peer reviewed. A Cogentic manuscript claims an unconditional expected bound
LN [1/3, 105] [64]. We have not verified that claim.

Our earlier work. The staged-screening paper [4] screens KeyBreak’s two private coordinates
through 128 prescribed prime bands and obtains LN [1/3, 2.510] under the same premises; its two-
width supplement [5] gives 1972088177/790447500 < 2.495. Two further rounds of that design (T1,
T2) reached 2.4829 and 2.4794. A floor argument showed that the staged design with its common
cutoff rule could not go much lower (Section 6.1).

1.3   Results
The main theorem is stated precisely in Section 4.

Theorem (informal). Under RH, Dirichlet GRH, the corrected KeyBreak estimates (premises A1–
A2) and the multitape refinement of Section 2 (the proof also uses the supporting theorems S1 and
S2) there is a randomized algorithm that completely factors every N ≥ 2, halts on every random
tape, and has expected multitape bit cost LN [1/3, 1.9431417 + o(1)] for each fixed N .

   Table 1 lists the full sequence of coefficients. The headline value 1.9431417 = 19431417/107
(round r44) is the latest one that has passed both an independent AI audit and a three-seat AI
committee. The committee reached three of three at 1.94571 on 29 November 2026, after a dispute
that Section 1.6 records, and then three of three at 1.9431417 the same day (Section 24). Earlier
drafts of this paper had the headline 2.169 (r08, committee 3/3, one seat conditional on (6)) and
then 1.94571 (r22). The table labels each round. We regard these labels as part of the result.




                                                  5
Table 1: The coefficient c in LN [1/3, c] for complete factorization, round by round. Decimals are displays of the exact
values in the text. “Committee 3/3” means an independent AI audit and all three seats of an AI committee found
the argument established; no human referee has reviewed any row. For r08 one seat conditions on (6). “Audited”
means researcher, checker and an independent AI audit, without a committee round of its own. One committee seat
disputed r15–r23 from 28 to 29 November 2026; two further audits resolved the dispute and the committee reached
3/3 at r22 (Section 1.6). A later committee round, also on 29 November 2026, accepted r41–r44 three of three
(Section 24). Rounds r24–r40 study the conditional route of Section 27 and give no new unconditional coefficient,
so they have no row. Guard (29) is checked against the KeyBreak text (Section 19). Rows below 2.248 rest on
estimate (6) (Section 8). The headline of this paper is the round named by the macro cBestRound in constants.tex,
currently r44.

Round      c (display)                  Lever                        Review status                  Proof

KB         2.9664                       multilevel     descent,      source manuscript; commit-     [KB], Thm.        1.2
                                        genus-two test               tee: established with errata   and H.9
                                                                     (G.3, G.6, H.2)
[R]        2.510                        staged private screen-       published; AI audit            [R], Thm. 1
                                        ing, 128 bands
[B]        2.4949                       two top widths, 512          published; audited; commit-    [B]
                                        bands                        tee 3/3
r01        2.4829                       revised    slack  and        committee 3/3                  supplement-
                                        widths (T1)                                                 c2.4829.tex
r02        2.4794                       revised joint-density        audited                        supplement-
                                        floor (T2)                                                  c2.4794.tex

r03        2.3333                       excess-contracting           committee 3/3                  supplement-c7 3-
                                        cutoffs; Jacobi signs                                       and-913 400.tex,
                                                                                                    §§1–4
r04        2.2825                       fast arithmetic         in   audited;    committee 2/3      supplement-c7 3-
                                        probe proposals              (GAP on operand reduc-         and-913 400.tex,
                                                                     tion, repaired in r07, not     §5
                                                                     re-reviewed); exposition gap
                                                                     in the frozen multiplication
                                                                     argument (Section 6.5)
r05        2.25318319                   per-band first cutoff;       audited                        supplement-
                                        short probes                                                c2.2532.tex, §7
r06        2.2483550201                 quantified   diagonal,       audited                        supplement-
                                        smaller terminal mean                                       c2.24836.tex,
                                                                                                    §9
r07        2.248355020065373            optimal finite private       audited                        supplement-
                                        grid                                                        c2.248355.tex,
                                                                                                    §11
r08        2.169                        ECM private screen           committee 3/3 (one seat con-   supplement-
                                        via estimate (6)             ditions on estimate (6))       c2.169.tex, §12
r09        2.1546302153                 ECM at the public            audited; ledger arithmetic     supplement-
                                        top; sparse kernel           checked in Lean                c2.15463.tex,
                                                                                                    §13
r10        —                            necessary top width          GAP recorded by the round      supplement-
                                        (no gain)                    itself (ideal transport)       r11.tex, §14
r11        2.144178809                  cancel old ideal; auxil-     audited                        supplement-
                                        iary fields                                                 r11.tex, §15
r12        2.0179                       30 tiers of rational cor-    audited                        supplement-
                                        rections                                                    r12.tex, §16
r13        2.017895735481804            exact chain infimum;         audited                        supplement-
                                        64 tiers                                                    r13.tex, §17




                                                            6
Round      c (display)                  Lever                        Review status                     Proof

r14        1.998                        one same-field    ideal      audited; red team: three of       supplement-
                                        step                         four seats no fatal error, one    r14.tex, §18
                                                                     seat (Carbon) rated (6) fa-
                                                                     tal, Section 8; finding on (25)
                                                                     closed by the F4 audit
r15        1.996390458118006            floor of the r14 family;     audited; dispute resolved 29      supplement-
                                        147 tiers                    Nov 2026                          r15.tex, §19
r16        1.96                         five successive bridges;     audited; dispute resolved 29      supplement-
                                        divisor race                 Nov 2026                          r16.tex, §20
r17        1.955393695276216            exact floor of succes-       audited; dispute resolved 29      supplement-
                                        sive bridges                 Nov 2026                          r17.tex, §§21–22
r18        1.946435                     one entry, same-field        audited; dispute resolved 29      supplement-
                                        ideal cleanup                Nov 2026                          r18.tex, §23
r19        1.946427657089793            one-bank floor; local        audited; dispute resolved 29      supplement-
                                        guard (29)                   Nov 2026; guard (29) checked      r19.tex, §24
                                                                     (audit rb-guard29, SAFE)
r20        1.946427657089792817 . . .   119-level witness       at   audited; committee 2/3 on 28      supplement-
                                        that floor                   Nov 2026, dispute resolved 29     r20.tex, §25
                                                                     Nov 2026; guard (29) checked
                                                                     (audit rb-guard29, SAFE)
r21        1.946                        size gate; recursive         audited; dispute resolved 29      supplement-
                                        residual call                Nov 2026; guard (29) checked      r21.tex, §26
                                                                     (audit rb-guard29, SAFE)
r22        1.94571                      fixed Hybrid R witness       committee      3/3     (dispute   supplement-
                                                                     resolved 29 Nov 2026);            r22.tex, §27
                                                                     guard (29) checked (audit
                                                                     rb-guard29, SAFE)
r23        1.94571                      old-field record count       committee 3/3 (dispute re-        supplement-
                                        (no gain)                    solved 29 Nov 2026), no           r23.tex, §28
                                                                     new coefficient; guard (29)
                                                                     checked (audit rb-guard29,
                                                                     SAFE)

r41        1.94570                      priced        recovery       committee 3/3 (29 Nov 2026;       supplement-
                                        branch; r22 on two           the vote covers r41–r44)          r44.tex, §46
                                        residuals
r42        1.94325                      finish one coordinate        committee 3/3 (29 Nov 2026;       supplement-
                                        before the other             the vote covers r41–r44); au-     r44.tex, §47
                                                                     dit correction on p. 157 (char-
                                                                     acter bound 5/11)
r43        1.94315                      rectangular    private       committee 3/3 (29 Nov 2026;       supplement-
                                        lattice search               the vote covers r41–r44)          r44.tex, §48
r44        1.9431417                    shared base, two resid-      committee 3/3 (29 Nov 2026;       supplement-
                                        ual timers                   Fable panels 2–1, the dissent-    r44.tex, §49
                                                                     ing condition met by rb-r44-
                                                                     recompute, Section 24); erra-
                                                                     tum to p. 164


1.4      What is new in this descent
Each lever below lowered the largest charge in a cost ledger that lists every operation of the
algorithm with its coefficient in units of Λ.

       Excess-contracting cutoffs (r03). The descent sets the next cutoff exponent to eB +⌊r(ei −eB )⌋,


                                                            7
      so the excess above the factor-base exponent eB shrinks geometrically. The previous affine
      rule had a fixed point above the base unless b/κ > 225/178.

    Binary Jacobi signs (r03) replace Euler’s criterion for the quadratic character columns; fast
     arithmetic inside probe proposals (r04).

    Short probes (r05). Cureton and Thorner’s uniform zero-free strip makes the character probes
     polynomial in length, so probe construction costs exp(o(Λ)).

    One first cutoff per private band (r05) and a quantified diagonal in the concentration estimate
     (r06), which permits a smaller terminal search box.

    The optimal finite private grid (r07), from an explicit recurrence.

    An elliptic private screen (r08). Lenstra’s elliptic-curve method replaces the genus-two
     smoothness test on the private coordinates. It is rigorous here because the proof needs only
     a dense set of recognizable primes in each dyadic cell, which a new estimate (6) on smooth
     orders in half-Hasse intervals supplies under RH.

    Elliptic screening at the public top and a sparse kernel computation (r09).

    Auxiliary fields and tiers of rational corrections (r11–r13) and a same-field ideal step (r14),
     which change the terminal step of the descent.

    A small-divisor race and successive bridges with their exact floor (r16–r17); one auxiliary
     bank with a same-field ideal descent and its exact floor (r18–r20); a size-gated recursive call
     on the residual private coordinate (r21–r22).

    Timed residual calls of fixed earlier programs on both residual coordinates, with a priced
     recovery branch after a capped variant-B epoch (r41); sequential screening, which finishes one
     private coordinate before it screens the other (r42); a rectangular private lattice search (r43);
     and two residual timers on a shared base, with an exact exclusion for that model (r44).

1.5   Status of the claims
All proofs are paper proofs written by an AI researcher agent, checked by a second agent, and
then audited independently, page by page against the primary sources, by a third agent with exact
rational ledgers. The T3 line’s coefficients 7/3, 2.169 and 1.94571, and the rungs of r41–r44 down
to 1.9431417, were also confirmed by a three-seat AI committee. The finite ledger arithmetic of
round 09 is checked in Lean. No human has refereed any of this work. We list the known risks
in Section 28. The most important is that every coefficient below 2.248 rests on estimate (6), a
transfer of Younis’s short-interval theorem. Every round from r10 to r23 and from r41 to r44 has
an independent audit. A committee round on r20 split two to one. Two further audits and a
two-round committee then resolved the dispute (Section 1.6). A further committee round accepted
r41–r44 (Section 24). A referee run of Gemini 4 Carbon read the whole ladder; Carbon is also a
committee seat, so that run is not independent of the committee.

1.6   The lower rungs and the resolved dispute
The headline is 1.9431417 (round r44), committee 3/3 since 29 November 2026. The earlier rungs
keep their own status.


                                                  8
    2.169 (r08): audited; committee 3/3, one seat conditional on (6). This was the headline of
     the earlier drafts.

    2.1546302153 to 2.017895735481804 (r09, r11–r13): audited.

    1.998 (r14): audited. Three of four red-team seats found no fatal error. The fourth seat
     (Gemini 4 Carbon) rated estimate (6) fatal; other reviews recompute the bound in (6) as
     written (Section 8). The red-team finding specific to r14, the correlation bound (25), was
     closed by a dedicated audit, and the seat that raised it agrees (Section 14).

    1.996390458118006 (r15) down to 1.946 (r21): audited; the dispute below is resolved.

    1.94571 (r22, repeated in r23): audited; committee 3/3.

    1.94570 (r41) down to 1.9431417 (r44): audited; committee 3/3. The Fable seat’s internal
     panels split 2–1; the dissenting panel’s condition, an independent recompute of the r44 margins
     in a fresh arithmetic stack, was then met (rb-r44-recompute: R44-CONFIRMED) [18].
     (Section 24.5).

The dispute, 28 November 2026. In the r20 committee round two seats (GPT-6.2 Astra,
Gemini 4 Carbon) found 1.946428 established. The third seat (Claude Fable 5.2) stopped at 1.998
[37]. For r15–r17 it asked for a uniformity argument across stacked banks. For r18–r20 it asked for
an audit of the propagation of bad ideal mass through ν correlated levels of one field draw (ν = 22,
40, 112 and 119), that is, of the recurrence δi ≤ DO(1) (δi+1 + D−3A/2 + e−Ω(Λ) ). The moment audit
[32] covered one cleanup only. Rounds r21–r23 call the r20 program and inherited the dispute. A
full-packet referee run of Gemini 4 Carbon judged the recurrence sound [38, (c).3], but Carbon is
the same system as one committee seat, so that run is not independent of the committee. The same
run found that nobody outside our pipeline had checked guard (29) of r19 against KeyBreak’s text.

Two audits, 29 November 2026. The audit rb-recurrence-dispute [25] rates the disputed
steps SOUND under the standing premises. It keeps the parent and its children on the same field
draw. Truncating the incoming count of each parent band before summing keeps the recurrence
linear against the actual bad-child indicator. With A = (jold + ν + 10)3 , the loss over 119 levels
is at most D358 times the local error, so the polynomial error is at most D358−3A/2 ≤ D−A . The
largest stack has 252 banks with n proposals each; the chance of an uncovered request is o(1). An
exact rational replay checks every auxiliary box of the fixed schedules. The audit rb-guard29 [26]
rates guard (29) SAFE. It reads the three places where KeyBreak uses the cube, pp. 109, 123 and
126. An internal pair query charges at most one child prime below Y2 and two parent primes below
Y1 , so Y12 Y2 bounds both the residue modulus and the inverse event probability, also at a repeated
parent. The revised guard has a margin of 0.1557442995 in units of log M , and the r19 ledger
reproduces. Round r18 (1.946435) does not use (29).

The committee, 29 November 2026. A two-round committee read both audits [27]. In round 1
all three seats accepted both audits. Fable withdrew its dissent for r15–r20 and accepted the rung
1.94643 (r20, rounded). It kept a dissent on r22–r23, which it read as dependent on the public-row
sampler and hypothesis (38). Carbon accepted the rungs through r20; it did not vote for r22–r23
because their text was not in its packet. Astra accepted 1.94571. Round 2 gave the seats the frozen
r22 text and the r22 and r23 audits. It asked whether 1.94571 uses (38), the public-row sampler
(33)/(34) or the point-order bound (31)–(32a) as an unproved input. All three seats found that it


                                                 9
does not: those inputs enter only the separate conditional program of Section 27. All three found
the r22 size gate sound, and all three voted 1.94571. Fable withdrew its remaining dissent, finding
that the rung is independent of (38). The seats voted under RH, Dirichlet GRH, the corrected
KeyBreak estimates and the short-probe premise of r09. In this paper the first three are premises
A1–A2; the short-probe premise is the use of the supporting theorem S1, and the supporting result
S2 is a theorem under A1.

What the resolution does not cover. All of this review is by AI systems. The two audits
import KeyBreak’s corrected estimates G.9, G.37 and G.38; they do not derive them again. As a
next step, one seat suggests an explicit input threshold for the monotonicity step that feeds the
capped r20 call; it did not rate this step a gap. Estimate (6) and the Carbon red-team rating are
unchanged (Section 8).
   The Carbon referee run made one more finding that we adopt: the probe multiplication argu-
ment of r04 has an exposition gap as written (Section 6.5).

1.7   Organization
Section 2 fixes the model of computation. Section 3 states the premises. Section 4 states the
theorems. Section 5 describes the algorithm. Sections 6–9 give the proof, in the order of the frozen
round-09 supplement. Sections 10–23 treat later rounds, one section each, and Section 24 treats r41–
r44. Section 25 discusses barriers, Section 26 the limits of this design, Section 27 the conditional
route below 1.923 and the refutation of its hypothesis, Section 28 the risks, and Section 29 the
verification record.


2     Model of computation and conventions
Machine. We use a multitape Turing machine with a finite number of work tapes, a read-only
input tape holding N in binary, and a read-only, one-way random tape of independent fair bits.
The cost of a run is its number of steps. We call this the bit cost. For a fixed input N the cost is a
random variable of the tape; expected cost means its expectation over the tape, with N fixed. No
average over inputs is taken.

Guarantees. An algorithm completely factors N if every output it produces is the list of primes
dividing N , with multiplicities, each verified by a deterministic primality test. We require output
correctness on every tape and termination on every tape. Termination on every tape implies
termination with probability one.

Asymptotic statement. “Expected bit cost LN [1/3, c+o(1)]” means: there is a function ε(N ) →
0 such that for every N ≥ 2 the expected cost is at most exp((c + ε(N ))Λ(N )). Nothing is asserted
about ε beyond its limit; in particular no effective input threshold is known (Section 25.4).

Tape costs of basic operations. On tapes, addition and comparison of s-bit integers cost
O(s); schoolbook multiplication and division cost O(s2 ); sorting k records of ℓ bits by merge sort
costs O(kℓ log k). Integer multiplication by the multitape algorithm of Schönhage and Strassen
costs O(s log s log log s) [45]; Section 6.5 uses it. Every factor that is polynomial in n = bit(N ) is
exp(o(Λ)), and we absorb it.



                                                  10
The ledger. A fixed program has a fixed finite list of operation classes (rows), independent of
N . If row i costs at most exp((ci + o(1))Λ) in expectation, the total is exp((maxi ci + o(1))Λ). The
coefficient of a program is therefore the largest row. Programs with 244 or 254 bands still have a
fixed number of rows; the number is fixed before N → ∞. Each row includes failed attempts.

Notation. Put n = bit(N ) with bit(x) = 1 + ⌊log2 x⌋, mb = bit(n), D = log N/ log log N . The
degree d is an odd integer with d ∼ κD1/3 , M = ⌊N 1/d ⌋, and the factor base bound is B = 2eB
with log B ∼ bΛ. Thus κ and b are the two main parameters. Cutoffs are Yi√= 2ei , search widths
Vi ; exponents of widths in units of log M are written v, H, . . . For tX = log X log log X, the
classical estimate − log ρ(u) ∼ u log u converts smoothness probabilities into Λ-units: a number of
size M h+o(1) is B-smooth with probability exp(−(h/(3κb) + o(1))Λ), and a number of size B dg with
probability exp(−(κg/3 + o(1))Λ).

Equation numbers. Parenthesised equation numbers follow the numbering of the frozen sup-
plements, which agrees across them. Numbers above (12), for example (14), (23)–(28), (30), (111)–
(112), (116) and (120)–(122), refer to the frozen cumulative supplement supplement-r44.tex [12],
not to this paper; only a few of them, such as (29), (38) and (71′ ), are also displayed here. Section
numbers written §n inside a citation of a supplement refer to that supplement.

Review vocabulary. In proof sections, “[proved in source]” means the cited supplement
marks the step PROVED or ROUTINE and the independent audit of that round agreed. “[gap]”
means the supplement, its checker, its audit or a committee seat records an open step. We never
upgrade a [gap].


3    Premises
The main theorem has three premises: RH and GRH for Dirichlet L-functions (premise A1) and
the corrected KeyBreak estimates, including the guard-(29) change (premise A2). The proof also
uses two supporting theorems, which are not premises: the unconditional zero-free strip of Cureton
and Thorner (S1) and Younis’s theorem, which holds under RH (S2).
Premise A1 (RH and Dirichlet GRH). The Riemann hypothesis, and the Riemann hypothesis for
every primitive Dirichlet L-function.
   We assume both statements and cite the pinned Lean project separately [50]. The running-time
deduction from them is a paper proof.
Premise A2 (corrected KeyBreak estimates). The analytic and algorithmic estimates of [1] that
we cite by their numbers (G.2–G.55, H.1–H.32, E.1–E.27), with three errata: in G.3 the conditional
progression estimates refer to admissible root residues; in G.6 the per-point progression mass in-
cludes its spacing, and the last equality of (G.27) is an upper bound; H.2’s half-acceptance claim
requires a nonempty box. From round r19 (right witness) on, H.1 and the affected G-lemmas are
                                                        2
used in a changed form: H.1 with the guard σ ≥ 220A td Y12 Y2 of (29) in place of KeyBreak’s Y13 ,
and ϵ = 1/512 in (G.17).
    This change re-enters KeyBreak’s proofs at pp. 109, 123 and 126; it is not a use of the statements
as published. The audit rb-guard29 [26] re-checks those three places and rates the change SAFE.
[1] is unrefereed. Our committee found its conditional bound established with these errata, three
seats of three, at paper level [3]. The schedule constants were checked for arithmetic but not each
against the manuscript.

                                                 11
Supporting result S1 (Cureton–Thorner zero-free strip). For every number field F , ζF (s) ̸= 0
for ℜs > 31/32, s ̸= 1. The short probes of r05–r09 use it (Section 7.2).

    This is the theorem of Cureton and Thorner [51]. Their Theorem 1.1 reads: “If K is any number
field, then ζK (s) ̸= 0 when ℜs > 31/32 and s ̸= 1” [51, p. 3]. Their abstract states that the result
was proved and formalized in Lean using AxiomProver. It is unconditional. It is an unrefereed
preprint. Our Lean replay of its formal proof ([52]) compiled all 5,510 modules offline; the stock
checker accepted 5,507, including both endpoints, and Lean’s kernel accepted the other three when
they exceeded the checker’s memory guard; both endpoints use only the standard axioms propext,
Classical.choice and Quot.sound, and a planted false variant was rejected [19]. Lean compared
the formal statement with this one: for each number field F , ζF continues and is nonzero for
ℜs > 31/32, s ̸= 1. Our audits found its use sound [47]. The audits and the committee call its use
the r09 short-probe premise. It enters only the short-probe argument.

Supporting result S2 (Younis). Theorem 1.3 of [53] (under RH; uniform for wθ ≤ h ≤ w,
(log w)K ≤ y ≤ 2w at fixed θ > 1/2) and its RH extension in [53, §7.1] of Lemmas 2.3–2.4.

    The supporting result S2 is a theorem under A1. We list it separately because its transfer to
half-Hasse windows, estimate (6), is new in this work and is the main risk.

Inputs from our earlier papers. Every round also uses results of our own two earlier papers:
the staged private arrival counts and divisor covers of [4] (staged private shapes, coefficient 2.510)
and of its supplement [5] (two top search widths, 2.495). Both are AI-audited, not refereed, and
published in this repository (paper/).

Classical inputs. Lenstra’s analysis of the elliptic-curve method and Deuring’s count of curves
with given trace [54]; a lower bound L(1, χ) ≫ 1/ log log |D| under Dirichlet GRH; the effec-
tive Chebotarev theorem of Lagarias and Odlyzko, Theorem 1.3, which is unconditional [60]; the
Canfield–Erdős–Pomerance estimate [61]; Wiedemann’s method [62].


4       Main results
Theorem 1. Assume RH, Dirichlet GRH and the corrected KeyBreak estimates (premises A1–A2)
and the multitape refinement of Section 2. The proof also uses the supporting theorems S1, which
is unconditional, and S2, which follows from A1. (The proof uses estimate (6) of Section 8, proved
twice: Section 8.1 and Appendix A; see Section 1.1.) There is a randomized multitape Turing
machine A with the following properties for every integer N ≥ 2.

    1. On every random tape, A halts, and its output is the complete prime factorization of N with
       multiplicities.

                  bit cost of A on input N , over its random7 tape,
    2. The expected
                                                               1
                                                                     is at most exp (1.9431417 +
       o(1))Λ(N ) as N → ∞, where 1.9431417 = 19431417/10 .
    1
    The Fable seat’s internal panels split 2–1; the dissenting panel’s condition, an independent recompute of the
r44 margins in a fresh arithmetic stack, was then met (rb-r44-recompute: R44-CONFIRMED) [18]. Earlier rounds
give larger coefficients: 2.169 (r08, committee 3/3, one seat conditional on (6)), 2.1546302153 (r09) to 1.998 (r14),
1.996390458118006 (r15) to 1.946 (r21), 1.94571 (r22–r23, committee 3/3), and 1.94570 (r41) to 1.94315 (r43, com-
mittee 3/3). They are stated in Theorem 2 with their status. The conditional value of Section 27 is not part of any
theorem in this paper.



                                                         12
    The proof of Theorem 1 is the proof of round r44. Sections 6–9 give the descent of rounds
03–09, and Sections 11–24.4 give the changes up to r44. The full text is supplement-r44.tex, §49;
the supplement is cumulative. In the r44 program the rational entry and all 38 auxiliary ideal
searches tie at the coefficient, and both residual coordinates are factored by timed calls of the fixed
r42 program, which in turn calls the r22 program. The steps below 1.998 also rest on the audits
[25, 26] of Section 1.6.

Theorem 2 (fixed programs by round; claimed, status per round). For each round r03–r44 in
Table 1 that lists a coefficient, the corresponding section below and its supplement claim that,
under the same premises and the multitape refinement of Section 2 (the proof uses estimate (6) of
Section 8, proved twice: Section 8.1 and Appendix A; see Section 1.1), a fixed program with the
properties of Theorem 1(1) has expected bit cost at most exp((c + o(1))Λ) with the c of that row.
Each claim carries exactly the review status of its row and no more. Theorem 1 is the case r44.
Rounds r19 (right witness) to r44 depend on guard (29), which the audit [26] rates SAFE.

Proposition 3 (model-relative infima). Within the cost accounting specified in each round, the
infimum of the charged coefficients is: in (2.248355020065372, 2.248355020065373) for the r06
accounting; in (2.154630215299, 2.154630215300) for the r09 accounting; an algebraic number of
degree 75 in (2.0178957354818037516397500336, 2.0178957354818037516397500337) for the r12
chain; c⋆ ∈ (1.996390458118005, 1.996390458118006) for the r14 family (r15); the root of (27) in
(1.955393695276215, 1.955393695276216) for successive bridges (r17); and the root c∗ of (30) in
(1.946427657089792, 1.946427657089793) for one auxiliary bank with guard (29) (r19). In each
case one program with timed, verified restarts attains the infimum as an upper coefficient. The last
three carry the status of their rounds.

   These are lower bounds on specified charges inside an upper-bound proof. They are not lower
bounds for factoring.

Proposition 4 (terminal-step barrier). In the terminal-step accounting of Sections 7.4 and 12–15,
every feasible budget satisfies c ≥ (64/9)1/3 .

    The proof is in Section 25.


5     The algorithm
5.1   KeyBreak’s skeleton
We describe the source algorithm in our own words; [1, §2 and App. F.9] is authoritative.
    Preprocessing. Remove factors below B by trial division; test for primes and prime powers. A
continuing input is odd, B-rough and not a prime power.
    Field. Draw a prime Q ∈ (3M/4, M ] and an integer r0 ∈ (M/2, 3M/4], giving the rational form
G(X, Y ) = QX − r0 Y . Draw a homogeneous form F of degree d with F (r0 , Q) = N · (odd) from the
finite Gaussian law H.1. Both forms vanish at the same point modulo N , which links the rational
and algebraic sides.
    Private rows. For each row draw a private root h mod N and release only R = h2 mod N .
Lattice reduction gives a short pair (u, v) with u ≡ Rv (mod N ). The two private coordinates u, v
must factor into prescribed numbers of primes in prescribed bands (the private shape). Each such
prime is a top request.
    Descent. A request is a prime (or a prime ideal of degree one) at some level i. It is eliminated
by a primitive point (a, b) in a box of width Vi on the special-prime lattice, with |G(a, b)| B-smooth

                                                  13
and |F (a, b)|/ℓ smooth at the next cutoff Yi+1 < ℓ. The new prime ideals of odd valuation become
requests at the next level. A tree is complete when all leaves are in the factor base. A row is kept
only if all its trees complete.
    Square. Quadratic characters from probes (degree-one prime ideals of larger norm, chosen before
relation collection) certify that a product of rows is a square in the number field. Linear algebra
over F2 gives a dependency. An integral square root Y is computed and verified. The product X
of the private roots of the chosen rows gives gcd(X − Y, N ), which is proper with probability at
least 1/2 because the public transcript is independent of the choice of each square root (E.5).
    Recursion and termination. Any proper divisor found anywhere is verified and returned at
once; the algorithm recurses on the factors. A persistent trial divisor advances in every failed
epoch, which gives termination on every tape. Epochs that exceed their budget restart with fresh
coins.

5.2   Changes made in this line
    Staged screening [4]: the two private coordinates are screened band by band, from the smallest
     band upward; a coordinate that fails a band is discarded, and only completed shapes launch
     descents.

    Cutoff rule (r03): E = ei − eB > 0, ei+1 = eB + ⌊rE⌋, Vi = 2⌈geB +sE⌉ , until ej = eB .

    Signs (r03): retained character values are binary Jacobi symbols, which agree with Euler’s
     criterion at true prime probes.

    Probes (r05): length S ∗ = 128(T ∗ )3 , polynomial in n.

    Paths (r05): band h carries its own first child cutoff xh = q0 vh and the same internal recur-
     rence down to the common base.

    Terminal mean (r06): a smaller terminal box, justified by the quantified diagonal.

    Private recognizer (r08): Lenstra’s ECM with a capped scalar and a capped trial count; the
     public descent keeps H.3.
                                             √
    Public top (r09): ECM above U = 2⌈ d⌉eB , H.3 below; scalar-projection Wiedemann on a
     sparse matrix.




                                                 14
5.3      The algorithm on one page
Algorithm T3 (fixed program with parameters κ, b, g, r, s, q0 , m, T, (wh ), (Ah ), l, t′ , ξ chosen before N ).
Input N ≥ 2.
      1. Trial division to B (to BR from r11 on); primality and prime-power tests; return if finished. Keep a
         persistent trial divisor above B and advance it once per failed epoch.
      2. Epoch. Draw (Q, r0 ) and F by H.1; run the acceptance guards; exit with any proper gcd.
                                                                  ∗
      3. Draw short probes (degree-one ideals of norm about 2S , S ∗ = 128(T ∗ )3 ) and certify them.
      4. Rows. Repeat up to the attempt cap: draw a private root h, set R = h2 mod N , reduce to (u, v).
         For h = 1, . . . , m screen both coordinates for kh primes in band h with ECM (scalar exponent l, trial
         exponent t′ , in units of tX ); stop the attempt at the first failed band. On a complete shape, descend
         each private prime: at the top use box V (vh ), then the excess-contracting levels to B. Recognize
         public cofactors by ECM above U and by H.3 below. Keep the row if every tree completes.
      5. When C + 1 rows are kept, compute Jacobi sign columns, register columns by sorting, and find a
         dependency by scalar-projection Wiedemann.
      6. Form the product, compute and verify the integral square root Y , multiply the private roots to get
         X, and test gcd(X − Y, N ).
      7. Return verified factors and recurse. On any cap overflow, end the epoch and restart with fresh coins.
From r11 on, step 4 also cancels each incoming old ideal at its first active level and transfers the remaining
rational prime through a bank of independent auxiliary fields (Sections 11–15). From r16 on a bounded
H.3 split races the descent; from r18 on one auxiliary bank with a same-field ideal descent replaces the
rational banks; from r21 on the residual private coordinates are factored by timed calls to the r20 program
(Sections 16–23); from r41 on both residual coordinates are factored by timed calls of the fixed r22 or r42
program (Section 24).


5.4      The cost rows
For the r08 and r09 programs the rows are: trial division and fieldPsetup (b); admission of complete
trees (b+ξ); private screen at stage h (b+ξ+Sh /3+τ wh with Sh = j≥h Aj , τ = l+t′ ); private shape
draws; raw draws and recognition at near, far and top public requests; short-probe construction
(0); retained signs (b, with an allowance of 2b for expanded operands); one sparse registration or
sort (b); matrix assembly (2b); dependence (5b/2 dense, 2b sparse in r09); products and the verified
integral root ((1 + log2 3)b ≤ 2.59b, and 35b/17 in r09). The ledgers in the supplements list every
row with exact rationals and outward enclosures of radicals.


6      Proof, part I: rounds 03–04
This part follows §§1–6 of the frozen supplements supplement-c7 3-and-913 400.tex and
supplement-c2.15463.tex [6, 11].

6.1      What the common-cutoff ledger can certify
[proved in source] Consider the accounting of T1/T2: a last active internal step with child
cutoff B, both Dickman losses charged, G.38 certified by the G.13 separate-period estimate with
εG = 1/32, and the schoolbook H.27 evaluation row b + 2κ. The period estimate needs a value
endpoint of at least M 11/5−o(1) ; the two smoothness losses then charge 16/(15κb). Hence
                                                  p
           c ≥ b + max{2κ, 16/(15κb)} ≥ b + 2 8/(15b) ≥ 3(8/15)1/3 = 2.4328 . . . ,


                                                        15
by AM–GM. The infimum is attained in the limit by a family of fixed programs. Any fixed
0 < εG < 1/4 still gives the weaker floor 3(1/2)1/3 = 2.3811 . . .. The coefficient 7/3 beats both
because r03 removes the schoolbook evaluation row. Global optimality for the Jacobi variant is a
[gap]; the 7/3 bound does not use it.

6.2   Finite schedules and the excess-contracting cutoff
[proved in source] Take the least odd d ≥ 3 with d3 mb ≥ κ3 n, t = dmb , eB = ⌈bt/κ⌉. At
every active level put E = ei − eB > 0, ei+1 = eB + ⌊rE⌋, Vi = 2⌈geB +sE⌉ . Every positive excess
decreases, a step with excess one is allowed, and after h steps the excess lies within 1/(1 − r) of
rh (e1 − eB ), so the depth is Θ(log D). The guards 2 log2 Vi − ei ≥ (2g − 1)eB + (2s − 1)E and
log2 Vi − ei+1 ≥ (g − 1)eB + (s − r)E show that boxes exceed twice the base, exceed the child cutoff
by a factor 33, and cover their own parent. The r03 witness uses (κ, b) = (.875, .865), g = 1.36,
r = .17, s = .51 and 512 private bands at three top widths.

6.3   Uniform densities on the new levels
[proved in source] With Xi = 16(n + 2)12 σM Vid the G.25 reference, the ratio log2 (2Xi )/(dei+1 )
               + o(t))/(eB + rE + O(1)) with Hb = g + (1 + 2vH )/(bκ2 ). It is bounded uniformly,
is (Hb eB + sE √
and on E√> ⌊ d⌋eB it is at most s/r + o(1). A depth-dependent split into near and far ranges
at E = ⌊ d⌋eB then gives smoothness and density bounds with uniform o(1) remainders at every
depth, including the last step.

6.4   Admission, Jacobi signs and the 7/3 ledger
                                               P
[proved in source] Private masses α    Ph with    αh zh = 1 and the staged harvest of [4] give stage-h
arrival coefficient at most b + ε + κ l≥h αl /3, failed attempts included. The same good-prime
product set lower-bounds the supply for both coordinates, and a larger set (the full bands) bounds
the arrivals.
                                                                            ′    ′u 
    The only change in H.6–H.27 is the sign: return the Jacobi symbol a −b    p′      , rejecting on zero.
At a true prime probe it is the Legendre symbol, so the matrix on every successful probe table is
unchanged; a composite table entry is already a first-error event of H.25. The binary algorithm
(shifts, swaps by reciprocity, subtractions) uses O(S) steps of cost O(S) on tapes, for S = bit(p′ ).
With the original probe length log S ∗ = (2κ/3 + o(1))Λ the retained-sign row is b + 4κ/3.
    The r03 witness then has probe construction 8κ/3 = 7/3 as its largest row. The largest private
row is 364796287830651971/156372524010000000 = 2.33287 . . .. The verified square, E.5 and the
persistent trial divisor give the expectation and termination.
Round r03. Coefficient 7/3 (display 2.3333). Review status: committee 3/3. Full proof: supplement-
c7 3-and-913 400.tex, §§1–4.


6.5   Faster arithmetic in probe proposals (round 04)
[proved in source] Keep the probe proposal law; change only the arithmetic. Multiply integers
by the multitape algorithm of Schönhage and Strassen, in O(s log s log log s) ≤ O(s18/17 ) steps
on tapes [45]. Reduction modulo a proposal p uses one precomputed reciprocal ⌊22s /p⌋ and one
conditional subtraction. This gives 913/400, with the retained Jacobi signs as the largest row.
   [gap] (exposition, frozen text). The frozen r04 supplement [6, §5] proves the multiplication
bound with a Toom–Cook product at Q0 = 217 limbs, evaluated at 0, . . . , 2Q0 − 2. As written,


                                                   16
that argument does not bound the denominators of the inverse Vandermonde matrix, and it speaks
of one-bit division remainders. (For nodes 0, . . . , m each Lagrange denominator divides m!.) The
Carbon referee run found this [38]. The denominator is a constant of the fixed machine, so the
bound is not in doubt, but the text does not prove it. We replace that argument by the citation
above. The frozen file is unchanged. Schönhage–Strassen multiplication also gives the products-
and-root row of r09 and later an exponent of 2b in place of 35b/17, which is no worse. We keep the
frozen charges, so no coefficient in this paper changes.
    [gap] (committee, one seat of three). The committee seat Fable found that with schoolbook
reduction of an expanded sign operand the sign row becomes 2b + 2κ/3 ≈ 2.327 > 913/400. The
round-07 supplement adds a block reduction for expanded operands; that repair was audited with
r07 but has not been re-reviewed by the committee. From r05 on the short probes make this row
irrelevant.
Round r04. Coefficient 913/400 (display 2.2825). Review status: audited; committee 2/3 (GAP on
operand reduction, repaired in r07, not re-reviewed); exposition gap in the frozen multiplication argument
(Section 6.5). Full proof: supplement-c7 3-and-913 400.tex, §5.


6.6   The Jacobi-ledger floor
[proved in source] For the r04 accounting, with any finite private grid and all top widths free,
the infimum of the charged coefficient lies in [4563/2000, 913/400], an interval of length 1/1000 [11,
§6].


7     Proof, part II: rounds 05–07
This part follows §§7–11 of [11]; the original texts are [7, 8, 9].

7.1   One descent cutoff per private band (round 05)
[proved in source] Use m equally spaced private grid points wh = ht0 /m, zh = 3κwh2 /2, top width
exponent vh = (1/2+1/(100m))zh , and first child cutoff exponent xh = q0 vh with q0 = 31/50. Every
path keeps its band index down to the common base, with the same g, r, s, eB ; the index selects a
search and never enters a parity column. The field guards max(vh , xh , zh−1 ) < f zh < zh < 2vh hold
with f = 1 − 1/(2m), and each private parent exceeds its own top denominator and child cutoff,
so the distinguished primes are recovered uniquely in every cell. With
                             2    4                              T   T
                  ϕ(T ) =      2
                                 + T,      Im (T, ξ) = ϕ(T ) +     −   + ξ(1 + T ),
                            9T    3                              m 3m2
the short-probe witness has m = 228 , κ = 1.317082313337, t0 = .580058414489, g = 1.3911149621,
ξ = 10−13 and b = c − Im (t0 , ξ). The last private screen sets c = 225318319/108 .

7.2   Short probes
                                                                   √
[proved in source] For a nontrivial class [γ] of HDf put L′ = K( γ), of degree 2d with discrim-
                                                       ∗
inant bounded by E.2. Set S ∗ = 128(T ∗ )3 and X = 2S , with T ∗ the integer bound of H.22. Then,
at z = X/2, X,
                                           log z
                                                       → ∞.
                                     nL′ (log |∆L′ |)2



                                                   17
The displayed ratio tends to infinity, so the Lagarias–Odlyzko threshold holds for sufficiently large
N . Lagarias–Odlyzko Theorem 1.3, with any exceptional zero bounded by 31/32 by S1, gives
(1/4 + o(1))X/ log X inert primes in (X/2, X]. At least X/(10 log X) degree-one ideals detect
the class. H.22–H.25’s caps and union bounds go through with S ∗ polynomial in n, so probe
construction has coefficient 0 and retained signs b. The short-probe argument adds no Dedekind
GRH hypothesis; the Dirichlet hypothesis is used elsewhere in the descent [47].

7.3   Sharp infimum with band-dependent cutoffs
[proved in source] For the r05 private-stage and terminal-mean accounting the infimum is
2.2531831856 . . . [11, §8].

7.4   A smaller terminal mean (round 06)
[proved in source] In the concentration step (G.6 and Proposition G.10) it suffices that the
mean count satisfies µ ≥ D6A , A = (j + 10)3 . The key inequality is a quantified diagonal. For the
evaluated tests 0 ≤ fP ≤ 1 with means aP , and retained proxies dP ≥ 0 with ∥dP ∥2 ≤ 2aP ,
                    X                  X                                X
                       E(fP − dP )2 ≤      (aP + 4a2P ) ≤ 5µ,       µ=     aP ,
                     P                    P                               P

so the diagonal costs at most 5/µ in the normalized second moment. The hypothesis dP ≥ 0 holds
in the application, where dP is a density proxy. For signed dP , Cauchy–Schwarz gives 9aP in place
of aP + 4a2P , which does not affect µ ≥ D6A . The distinct pairs are handled as in G.37 and G.9. A
smaller terminal box therefore suffices all the way to extraction. The program with 235 bands has
c = 22483550201/1010 ; a 1024-band program gives 1877803133208461/834977280000000 < 2.249.
Round r06. Coefficient 22483550201/1010 (display 2.2483550201). Review status: audited. Full proof:
supplement-c2.24836.tex, §9.


7.5   Infimum with the revised mean condition
[proved in source] For the r06 charges the infimum lies strictly between 2.248355020065372 and
2.248355020065373, and one program with timed, verified restarts attains it as an upper coefficient
[11, §10].

7.6   The optimal finite private grid (round 07)
[proved in source] Fix m and a grid P 0 = w0 2< · · · < wm = T with masses Ai and suffix sums
Si . Summation by parts gives 1 = 23 i (wi2 − wi−1 )Si and the stage charges give Si ≤ 3(u − 2wi )
with u = c − b. Hence
                                     2       2 X
                               u ≥       +          wi (wi2 − wi−1
                                                               2
                                                                   ).
                                    9T 2 T 2
                                                  i

With Vm the minimum of the sum at T = 1, V1 = 1 and Vm = 1 − 4/(27Vm−1      2  ), decreasing to 2/3.
In the r06 cost model, 160 bands are necessary and sufficient to go below 2.250 and 409 to go below
2.249. The program with 254 bands has c = 2248355020065373/1015 . Section 5 of [9] also repairs
the reduction cost of an expanded sign operand.
Round r07. Coefficient 2248355020065373/1015 (display 2.248355020065373). Review status: audited.
Full proof: supplement-c2.248355.tex, §11.


                                                 18
8     Proof, part III: the elliptic private screen (round 08)
This section summarizes §12 of supplement-c2.169.tex [10], which is reproduced unchanged in
[11]. It completes the proof of the r08 coefficient, the headline of earlier drafts.

8.1    Estimate (6)
           √
Let tX =       log X log log X and y = exp(l tX ) for a fixed rational l > 0; r08 uses l = 3/4.

Proposition 5 (estimate (6)). Assume RH. There is a set S of primes with O(X 5/6 ) elements in
each interval (X, 2X] such that every prime p ∈ (X, 2X] \ S has at least
                                   √                          
                                     p exp −(1/(2l) + o(1))tX
                            √
integers h ∈ (p + 2, p +        p/2) with h ≡ 2 (mod 4) and all prime factors at most y. The o(1) is
uniform over p ∈/ S.

   Outline [proved in source] ([10, §12]; audit [46]). Fix a smooth bump ψ on (1, 2) with
0 ≤ ψ ≤ 1, bounded below on [4/3, 5/3], and let Aa (x) be the ψ-weighted density of y-smooth
h ≡ 2 mod 4 in a logarithmic window of width a at x, normalised as

                                                   1 X  log(h/x) 
                                       Aa (x) =       ψ             ,
                                                  ax         a
                                                      h

the sum running over those h. Take ∆ = X −1/4 (long) and δ = X −1/2 /64 (half-Hasse).

    1. Long window. Count smooth multiples of 2 and subtract multiples of 4 on intervals of
       length ≍ X 3/4 . Younis’s Theorem 1.3 with θ = 7/10 applies to both, and gives Ψ(2w, y) =
       (2 + o(1))Ψ(w, y) at comparable w. With the Canfield–Erdős–Pomerance estimate this gives
       A∆ (x) ≥ rX = exp(−(1/(2l) + o(1))tX ) uniformly on [X, 3X].

    2. High frequencies. Let F (s) = 2−s (1 − 2−s )ζ(s, y) with ζ(s, y) the Euler product over p ≤ y.
       On 3/5 ≤ ℜs ≤ β = 1 + 1/ log X and X 1/20 ≤ |ℑs| ≤ X, Younis’s Lemma 2.3 under RH (with
       η = 1/2) bounds the logarithmic derivative of ζ(s, y) by ε log X; integrating from β gives

                                    |F (v + it)| ≪ (log X)X ε(β−v) ≤ X 1/50 .                     (7)

    3. Mean square. Write Aδ − A∆ by Mellin inversion on ℜs = β, keep |t| ≤ X 1/20 there (error
       O(X −3/20 log X)), and move the two outer segments to ℜs = 3/5. Plancherel in log x and

         |Kδ |2 + |K∆ |2 ≪ X 1/2 give
       R

                                     Z 3X
                                                                 dx
                                            |Aδ (x) − A∆ (x)|2      ≪ X −13/50 .
                                      X                          x

      The horizontal joins and tails are smaller.
                                                                                  −2
    4. To primes. By Chebyshev the set where Aδ < rX /2 has length O(X 37/50 rX      ) = O(X 5/6 ). A
       prime whose unit interval [p, p + 1) contains no good center uses one unit of that length; for
                                                                                         √
       every other prime a good center x ∈ [p, p + 1) has its window inside (p + 2, p + p/2), and
       the count is at least δxrX /2.



                                                       19
Status of estimate (6). The supplement marks it PROVED. The r08 audit, the r08 committee
and a dedicated audit [46] agree, the last with every constant tracked uniformly in X and across
dyadic cells. It is a paper proof; no Lean or numerical replay of the density exists. One committee
seat accepted r08 conditional on (6). One red-team seat, in an interim report, classified the uniform
bound (7) as a [gap] pending an explicit check; after reading the dedicated audit, the same seat
considers that finding resolved [37], and r17 writes (7) out as an explicit lemma.
    A third red-team seat, Gemini 4 Carbon, rated (6) FATAL [34]. ItR argued that the exponent
+1/2 in the vertical mean-square bound has the wrong sign, because |Ka (σ + it)|2 dt = Θ(a−1 )
and not O(a). Other reviews recompute that bound as written, with total O(X −13/50 ): the r08
audit [35], the dedicated audit of (6) [46], the r17 audit [13] and the Opus red-team seat [33]. In
the r20 committee round the Carbon seat cited the dedicated audit and stated the same bound
O(X −13/50 ) [37]. The Carbon red-team report has not been withdrawn. A later outside read by
Gemini 4 Carbon, given only the anonymised paper, recomputed (6) and bound (7) from first
principles and found them sound [22]; it is the same model as the red-team seat and a committee
seat, so it is not independent of either. The r08 committee accepted (6) three of three, one seat
(Fable) conditionally [36]. We still list (6) as the first item for expert review. Appendix A gives a
second proof of (6) under RH that avoids Younis’s short-interval theorem, bound (7) and the finite
Euler product, with at most X 1/2+o(1) exceptional integer centres.

8.2   Elliptic splits
[proved in source] Let a be an odd composite cofactor with two distinct prime factors after
trial division to z = 2⌈lkY ⌉ , where kY is the H.3 integer for the private cutoff Y . Draw A, x0 , y0
modulo a and put B = y02 − x30 − Ax0 . For a useful prime p of the current cell (one outside S),
Deuring’s theorem and Dirichlet GRH give ≫ p3/2 / log2 p models of trace p + 1 − h and order h for
each selected h from (6). Each such model contributes h − 1 ≍ p affine points, hence h − 1 triples
(A, x0 , y0 ). Multiplying the model count by h − 1, summing over the selected orders and dividing
by p3 shows that a useful curve occurs with probability at least exp(−(1/(2l) + o(1))tX ). Apply
the odd part of the H.13 scalar. On a useful curve h/2 divides the scalar, so the image of the group
under the scalar has order two: h/2 − 1 affine points go to the identity and h/2 do not. Fixing the
triple at any other prime q | a first (CRT independence), the identity statuses at p and q differ with
probability at least 1/3, and the explicit addition branches turn a difference into a verified proper
gcd. This holds with repeated prime factors.

8.3   Price and confidence
                                                                ′
[proved in source] Each unresolved node gets at most 2⌈t kY ⌉ Lc fresh trials. For a node con-
taining a required useful prime the exhaustion probability is at most e−64Lc when t′ > 1/(2l). The
                                                                      ′
compressed factor tree has fewer than 2n nodes. Every node costs z 2⌈t kY ⌉ poly(n)Lc on every tape.
So a private screen has price                   ′
                         √ τ wh with τ = l + t ; r08 uses τ = 3/4 + 17/25 = 1.43. As l varies, the
infimum of l + 1/(2l) is 2.

8.4   Supply and stopping
[proved in source] For the lower count, intersect the good top primes of a favourable field (three
quarters of each cell) with the complement of S. At least half of each cell remains, also after
deleting divisors of N and earlier choices, since |S ∩ (X, 2X]| = O(X 5/6 ) out of ≍ X/ log X. Both
coordinates are counted from the same product set. For the upper count of arrivals, use the full
bands. A missed prime matters only on counted shapes, and those primes all lie outside S. Coupling

                                                 20
along the common history bounds the probability of any discrepancy by 2mRs · 2ne−64Lc = o(1),
with Lc = bit(2048Q(n + 2)) for the explicit call count Q ≥ 2mRs .

8.5   The r08 ledger
[proved in source] Take m = 128, T = 103/200, κ = 34/25, τ = 1.43 and masses
chosen so that all screens tie: Sh /3 + τ wh = Am /3 + τ T for every h. The base is b =
261965039136407/312872140800000 ≈ 0.83729. The largest rows are

                           private screens, stages 1–128     2.169000000000
                           products and verified root        2.168583785148
                           near-base raw draws               2.168116204844
                           initial shape draws               2.163246484375
                           top public recognition            2.159885890886

(decimals rounded; exact values in [10]). All public rows, short probes and signs, assembly, depen-
dence and verified recovery fit. The verified public square precedes the first private gcd, so E.5 gives
a split with probability at least 1/2 on a favourable transcript. A fresh epoch succeeds with abso-
lute positive probability, which gives the expectation; persistent trial division and verified recursion
give termination and correctness on every tape. This proves the r08 coefficient 2169/1000.
Round r08. Coefficient 2169/1000 (display 2.169). Review status: committee 3/3 (one seat conditions
on estimate (6)). Full proof: supplement-c2.169.tex, §12.


9     Elliptic screening at the public top and a sparse kernel (round
      09)
This section summarizes §13 of supplement-c2.15463.tex [11].

Exceptional primes at the public top. [proved in source] Let Sl be the union of the
exceptional sets of (6) over all dyadic cells. Then
                                          X         1
                                                      ≪l U −1/6 .                                   (8)
                                                    q
                                       q∈Sl , q>U
             √
Take U = 2⌈ d⌉eB , so log U/Λ → ∞ and log U/ log M → 0. Mark each raw top point divisible
by some q ∈ Sl with U < q ≤ Y , q ∤ N . Conditional on the rational environment, the original
coefficient law (G.20) makes each divisibility have probability O(1/q), so the expected marked count
is O(|R|U −1/6 ), negligible against the top mean |R| exp(−O(Λ)). On an unmarked smooth input
every prime factor above U is useful; after those are recovered the cofactor is U -smooth and H.3 at
cutoff U costs exp(o(Λ)). Internal public tests keep H.3.

Sparse dependence. [proved in source] The matrix has sA ≤ h exp(o(Λ)) nonzeros. A
matrix–vector product costs (sA + h) poly(n) on tapes by sorting and merging. A scalar-projection
Wiedemann method, with a random right vector and bit(8h) random row observers, finds a kernel
vector of a singular matrix of any rank with constant probability. Dependence costs 2b. Reducing
expanded coefficients modulo N by bit scans gives the products-and-root row 35b/17 (at most 2b
with Schönhage–Strassen multiplication; Section 6.5).


                                                     21
Fixed programs.       [proved in source] Use s = 51/100, r = 13/50, xh = 3vh /5 and
                                2         2   1   1 
                          I=        + τ T    +   −     ,         b = c − ξ − I.
                               9T 2        3 2m 6m2
The small grid (m = 512, κ = 109/80, T = 111/200, l = .7071, t′ = .7072, ξ = 10−6 ) gives
431/200 = 2.155. The fine grid (m = 244 , κ = 1.36252231180569, T = .554974245334589, l = t′ =
.707106781186548, ξ = 10−16 ) gives c = 21546302153/1010 ; shape draws are second, 4.46137×10−14
below. The infimum of the r09 charges lies in (2.154630215299, 2.154630215300).

Lean. The finite ledger of the fine grid is checked in Lean: every one of the 244 private screens
attains 21546302153/1010 exactly, every other leading row is strictly smaller, and all positivity
guards hold [48]. The analytic estimates that justify the charges are outside that theorem.
Round r09. Coefficient 21546302153/1010 (display 2.1546302153). Review status: audited; ledger arith-
metic checked in Lean. Full proof: supplement-c2.15463.tex, §13.


10     Round 10: the Gaussian scale at a change of level
Round r10. Coefficient none (display —). Review status: GAP recorded by the round itself (ideal
transport). Full proof: supplement-r11.tex, §14.


What the round shows. [proved in source] Fix an r09 path program with largest top width
exponent H. For independent centered discrete Gaussian coefficient laws of widths si ≥ 1, the
two-point value comparison G.19 at the top forces the geometric mean of the widths to be at least
M 2H−o(1) . On the r09 field draw, neither a field-dependent choice of near point nor a unimodular
change of the binary form removes a fixed power of M from the value or coefficient height. A fresh
small field satisfies the local Gaussian estimates.

What remains open. [gap] Transporting an old prime ideal into a fresh field at the listed
price is not proved. A subtotal of 56275187/28520000 for the listed operations omits the valuation
transfer of the old ideal and is not a factoring bound. The factoring coefficient after r10 remains
21546302153/1010 . Round 11 avoids the open transfer by cancelling the ideal in the old field.


11     Round 11: cancelling the old ideal and transferring a rational
       prime
Round r11. Coefficient 40878769/19065000 (display 2.144178809). Review status: audited. Full proof:
supplement-r11.tex, §15.


Idea. The old field keeps each incoming good ideal (q, u) through its first active level and cancels
it there, by a point with a ≡ ubP mod q and valuation exactly one at q. What remains is a rational
correction: the old rational numerator w = −G(P ) may now be smooth only at BR = 2⌈θeB ⌉ with
θ = 8/5. Each prime B < p ≤ BR of w is represented modulo N by a relation in an auxiliary field
(Qj , rj , Fj ): a primitive point P ′ with −Gj (P ′ ) = pu′ , u′ B-smooth, and |Fj (P ′ )| B-smooth. This
gives the identity
                                      p ≡ (−Qj /u′ ) ψj (ξP ′ ) (mod N ),

                                                   22
and multiplying over the old tree proves the square relation E.3 for the same rows. No slope from
the old draw is imposed on an auxiliary draw.

Proof points. [proved in source] Trial division to BR first costs θb and makes the input BR -
rough. The old rational counts at the enlarged cutoff follow from B.26–B.29 and the G.3 cell bounds,
with two local changes at query primes and in the product convolution. A bank of independently
sampled auxiliary fields covers all required primes on one event, and the budget covers a failed
search in every field visited. Only completed old trees need this work.

Ledger. The 128-band program has largest row the old near search, 40878769/19065000 ≈
2.144178809336. The auxiliary searches are second at 8164847/3813000 ≈ 2.141318384474.


12    Round 12: a finite chain of rational corrections
Round r12. Coefficient 20179/10000 (display 2.0179). Review status: audited. Full proof: supplement-
r12.tex, §16.


Idea. The rational cofactor of an auxiliary relation may itself contain large primes, including the
requested prime again. Thirty tiers handle this: tier j represents a requested prime by an atom
with B-smooth norm, and its rational cofactor may use primes up to the ceiling of tier j − 1; tier
one ends at B. Each substitution consumes a tier, so the recursion is finite.

Parameters. κ = 1.2023, b = .82889, T = .59472, q0 = .64, r = .32, s = .51, ξ = 10−8 ,
m = 65536, and elliptic screens with l = .70710678, t′ = .70710679. With J = c − b − 2ξ and u0 = 1
the tiers are
                   2(1 + 1/uj−1 )           3J                 j          J + 3ξ k
              kj =                ,   gj =      ,   uj = 10−10 1010 2gj −             .
                        3bJ                 2kj                               b

Proof points. [proved in source] The number of occurrences grows by at most a fixed power
of n. The individual-prime supply estimate survives overlapping prime ranges, at a cost polynomial
in n.

Ledger and exclusion. All auxiliary tiers tie at 20179/10000; the private screens follow at
2.0178970798969 and the old near search at 2.0178959654. For the stated chain of estimates, every
finite depth fails at budget 201789/100000, even with free auxiliary degrees.


13    Round 13: the exact infimum of the correction chain
Round r13. Coefficient 504473933870451/(25·1013 ) (display 2.017895735481804). Review status: audited.
Full proof: supplement-r13.tex, §17.




                                                 23
Result. [proved in source] With j = 4/(9x2 ) + 2x/3, b = c − j, D = 2bj − x2 /2, A0 = 9bj 2 /2,
d0 = j/b, Y = 9D2 /(8c) and G(c, x) = (Y − 1)(d0 Y − A0 ) + Y , the infimum of the r12 charges
is the c-coordinate of the unique solution of G = Gx = 0 with .84105578 < x < .84105579. It is
algebraic of degree 75 and lies in the interval of Proposition 3. The proof eliminates the variables,
localizes the solution with outward radicals over 572 closed leaves, and uses the increasing majorant
F (u) = A0 u/(1 + u) − d0 for the largest reverse step from cutoff u.

Fixed program.        A 64-tier program with l = t′ = .70710678118654752441 has

                                    c = 504473933870451/(25 · 1013 ).

All 64 auxiliary raw-search budgets tie; private screens are second. A single program with timed,
verified restarts attains the infimum as an upper coefficient.


14     Round 14: one same-field ideal step
Round r14. Coefficient 999/500 (display 1.998). Review status: audited; red team: three of four seats no
fatal error, one seat (Carbon) rated (6) fatal, Section 8; finding on (25) closed by the F4 audit. Full proof:
supplement-r14.tex, §18.


Idea. A new auxiliary field accepts a rational prime p up to B(v), v = 2.58, where B(z) = 2⌈zeB ⌉ .
Its entry point may have prime ideals up to B(h), h = 1.50, in its norm. A second point in the
same field clears each such ideal. Both points send their rational cofactors to twelve lower tiers
with top ceiling B(u), u = 1.604370.

Parameters and predicates. (κ, b, T, ξ, m) = (1.18, .774, .569, .0001, 1024), (q0 , r, s) =
(.64, .32, .51), l = t′ = .70711; auxiliary degree coefficient k = 1.05, entry box B(2.90), cleanup box
B(1.55). An entry point satisfies −G(P ) = pdP with dP B(u)-smooth and |F (P )| B(h)-smooth; a
cleanup point for an ideal (q, sq ) has −G(P ′ ) B(u)-smooth and |F (P ′ )|/q B-smooth.

Proof points.     [proved in source] (per supplement and audit). The decisive area checks are

                  (2gc − h)b − jc − 2ξ > .029,         (2ge − v − h)b − je − 2ξ > .125,

where the second charges both the prescribed rational prime and the possible ideal prime, so that
entry points cannot favour ideals whose second search fails. The population estimate at a fixed
parent p and a child root has failure probability εp,q ≪ K 4 poly(n)ρ−1 (pq/V 2 + q/Ma ).

Ledger. All twelve lower rational tiers attain 999/500; the 1024 private screens are second at
1.997330939851.

Review finding, now closed. An interim red-team seat (Fable) argued that the fixed-parent
correlation bound (25) was a new use of the KeyBreak concentration lemmas, verified only on paper,
and that the gain rests on the margin 0.125 above. A dedicated audit then derived (23)–(25) from
KeyBreak’s G. estimates for a rational prime fixed before the field draw, with entry margin 0.12533
and cleanup margin 0.02990 [32]. In the r20 committee round the same seat agreed that this closes
its finding for the r14 step [37]. A second red-team seat (Claude Opus 5.5) found no fatal error and

                                                     24
no gap through r14 [33]; a third (GPT-6.2 Astra) also put the lowest established value at 1.998.
The fourth seat (Gemini 4 Carbon) rated estimate (6), on which r14 depends, FATAL [34]. Other
reviews recompute the bound in (6) as written (Section 8).

Status. Audited. Three of four red-team seats found no fatal error; the fourth rated estimate
(6) fatal (Section 8). The dissenting committee seat stopped here from 28 to 29 November 2026
(Section 1.6). No committee has voted on r14 alone.


15    Round 15: the floor of the same-field family

Round r15. Coefficient 998195229059003/(5 · 1014 ) (display 1.996390458118006). Review status: audited;
dispute resolved 29 Nov 2026. Full proof: supplement-r15.tex, §19.


Result. [proved in source] Keep the shared base, the old height, the private screen charges
and the sweep to B(v) of round 14, and allow any finite chain of lower tiers below one same-field
bridge, with 1 < h < u < v. With
                 p       √                                                            √
              c − c2 − 8 c/3                          2
                                                        p                      2     2 2
      β(c) =                 , Q(c, b) = 2b(c − b) − 3 2(c + b), P (T ) =          +     T,
                     2                                                        9T 2    3
the infimum ofpthese charges is the unique c⋆ ∈ (1.996390458118005, 1.996390458118006) with
c⋆ −β(c⋆ ) = P   Q(c⋆ , β(c⋆ )) . A fixed 147-tier program has coefficient 998195229059003/(5·1014 ),
and timed verified restarts have upper coefficient c⋆ .

Necessary inequalities. With j = c − b, a chain that reaches a ceiling above one needs bj >
 √
2 c/3, hence b > β(c); the sweep needs v ≤ c/b; and the terminal height and private tail give
T 2 ≤ Q(c, b) and P (T ) ≤ j. The first inequality is the barrier of Section 25.

Ledger. All 147 lower rational searches tie at 998195229059003/(5 · 1014 ); the private screens
come second.

Status. The independent audit finds the fixed coefficient and the floor of this charged family
established [13]. One committee seat (Fable) disputed every rung from here down and asked for a
uniformity argument across stacked banks. The audit [25] supplies it, and the seat withdrew its
dissent on 29 November 2026 (Section 1.6).


16    Round 16: five successive bridges and a small-divisor race
Round r16. Coefficient 49/25 (display 1.96). Review status: audited; dispute resolved 29 Nov 2026. Full
proof: supplement-r16.tex, §20.


Idea. Two changes lower the old near search. First, a bounded first-node H.3 split runs in parallel
with the descent and the persistent trial divisor. If N has a prime divisor at most B(5.10), a batch
costs exp(o(Λ)) and splits N with constant probability. On a B(5.10)-rough input the old analysis
applies from the first draw. This removes a trial-division sweep that would cost 4.182 at these
parameters. Second, five independent banks of auxiliary fields carry the rational cutoff from 5.10


                                                  25
down through 4.65, 3.65, 2.40, 1.65 to u0 = 1.42230357. Each bank clears its own large ideals in the
field that created them and passes only signed rational prime demands to the earlier banks. Thirty
ordinary tiers finish the expansion.

Parameters. Old near cutoff v = 5.10; (κ, b, T, m) = (1.105, .82, .651, 4096), ξ = .0001, l = t′ =
.70711, (q0 , r, s0 ) = (.64, .32, .51), J = 49/25 − b − 2ξ; 30 lower rational tiers by (14) on the grid
10−8 .

Proof points. [proved in source] The fixed-input case split, the local proof for each bank,
the count of failed cleanups, the bound (Uold + 1)(n + 1)44 on all requests and the use of 1 + 35n
fields for probes and columns [12, §20]. [proved in source] A lower exclusion: at budget 391/200
every ordinary tier and every admissible bridge preserves the ceiling 117/20, and at that ceiling the
private requirement exceeds the old terminal budget. [gap] (source) The exact floor of this family
lies in [391/200, 49/25]; r17 settles it.

Ledger. All 28 cost groups fit 49/25. The thirty ordinary raw rows tie; the runner-up is
the original field’s raw search near the base. The tightest of the ten bridge mean margins is
25836947/3825607500. The audit notes that the literal charge is b + J + ξ = 1.9599 and that the
supplement adds one fixed allowance.

Status. Independent AI audit: ESTABLISHED [13]. One committee seat (Fable) disputed the
uniformity of the estimates across stacked banks; the audit [25] resolved this (Section 1.6). The
small-divisor race is load-bearing for every round from r16 on; the Carbon review judged it rigorous
[38].


17     Round 17: the exact floor of successive bridges
Round r17. Coefficient 244424211909527/125000000000000 (display 1.955393695276216). Review status:
audited; dispute resolved 29 Nov 2026. Full proof: supplement-r17.tex, §§21–22.


Idea. Keep the bridges of r16 and let their number and the number of ordinary tiers grow. Find
the exact infimum of these charges and a fixed rational program just above it. The round also
writes out three red-team requests: the high-frequency bound (7) as an explicit lemma, the cost of
the public H.3 calls, and the moments (23)–(25) for the wider boxes.

Parameters. The close witness has m = 265 , ξ = 10−23 , l = t′ = .707106781186547524401,
κ = 1.0945627376 . . ., b = .8238944520 . . ., T = .6615168280 . . . and v = 5.8361136650 . . . (exact
decimals in the source), 215 ordinary tiers and 37 bridges. A smaller program with 100 tiers and
11 bridges gives 9777/5000.

Proof points. [proved in source] Bound (7) under ordinary RH from Younis’s Lemma 2.3
up to height X, with error terms uniform for l in a compact set [12, §12]. [proved in source]
The moments (23)–(25) hold for the wider r17 boxes with C ′ = 28. [proved in source] Lower
bound for any finite depth: the bridge parent bound reduces to a map with a unique fixed point
V ∈ [5, 5.84], an invariant ceiling for every admissible base. [proved in source] Matching
upper construction with six starting banks. The exact infimum is the unique root c⋆ of (27),


                                                  26
with 1.955393695276215 < c⋆ < 244424211909527/125000000000000 [12, §§21–22]. [gap] (source)
Shared work across fields and other predicates need new estimates.

Ledger. All 215 ordinary tiers tie at 244424211909527/125000000000000. The entry search of
bridge 37 is second, about 1.395 × 10−24 below. The program uses 1 + 252n fields and the prefix
cap (Uold + 1)(n + 1)297 .

Status. Independent AI audit: ESTABLISHED, for the fixed coefficient and the exact infimum,
with one wording correction on the shape-draw row [13]. One committee seat (Fable) disputed the
uniformity across stacked banks; the audit [25] resolved this (Section 1.6).


18     Round 18: one rational entry with a same-field ideal descent
Round r18. Coefficient 389287/200000 (display 1.946435). Review status: audited; dispute resolved 29
Nov 2026. Full proof: supplement-r18.tex, §23.


Idea. Replace the successive rational banks of r17 by one auxiliary bank. The old near search
now accepts rational primes up to B(220 ). For each such prime one auxiliary field supplies an entry
point and up to ν = 40 levels of ideal cleanup in the same field. Each step has a base-smooth
rational side after the prescribed rational prime is removed at entry. A private row still pays its
full screening bill; the saving is in the old near search.

Parameters. C = 389287/200000, b = .84262530, κ = .9982, T = .73802, v = 220 , m = 225 ,
q0 = .66, l = t′ = .707106782, ξ = 10−11 ; grid spacing 10−12 in the ceiling recurrence (28); the first
ceiling is 1.000000078526 and the fortieth is v.

Proof points. [proved in source] The ceiling recurrence (28) starts at one and reaches any
fixed ceiling in finite depth. [proved in source] Propagation in the entry field: G.46–G.49 sum
the numerical parents over a complete dyadic band, and G.44 bounds the bad mass across all levels
(“propagating bad ideal mass from the base”). [proved in source] The entry pays both primes
p and q in area and diagonal; for q = p the incidence is zero because F (r0 , Q) = N . [proved in
source] Caps: a full try has at most 41(1 + qs Mc )40 nodes, abandoned prefixes included [12, §23].
[proved in source] Lower exclusion at 38928553/20000000, within 147/20000000 of the witness.
[gap] (source) No matching optimum and no cheaper private screen.

Ledger. All 41 auxiliary raw rows cost 389287/200000. The private screen is second and the
initial shape draw third, ahead of the old near search (the audit corrected the order printed in the
source; the coefficient is unchanged).

Status. Independent AI audit: ESTABLISHED [13]. One committee seat (Fable) disputed the
propagation of bad mass through correlated levels of one field draw. The audit [25] rates the
recurrence SOUND, and the seat withdrew its dissent (Section 1.6). This round does not use guard
(29); the Carbon review notes this [38].




                                                  27
19    Round 19: the exact one-bank floor with local root moduli
Round r19. Coefficient 1946427657089793/1015 (display 1.946427657089793). Review status: audited;
dispute resolved 29 Nov 2026; guard (29) checked (audit rb-guard29, SAFE). Full proof: supplement-
r19.tex, §24.


Idea. Two changes to the old field. The cubic root-modulus check of H.1 is replaced by a local
check, and a smaller ϵ = 1/512 is used in (G.17). Together they let the old top child ratio rise from
.66 to .70. The round then computes the exact infimum of the one-bank charges.

The local root-modulus guard. On a tagged old path let Y1 , Y2 be the maxima of the first
                                                                           2
two ideal ceilings. In the old field the source replaces the check σ ≥ 220A td Y13 of (H.1) by
                                         2
                               σ ≥ 220A td Y12 Y2 ,    td = d bit(n).                           (29)
The argument is that a single query conditions on at most one child below Y2 and two parents
below Y1 [12, §24].

Parameters. Two witnesses. With the original guards: C = 1.94643271, b = .84263054603,
κ = .99834919867, T = .73802843194, q0 = .659973337, m = v = 234 , ξ = 10−12 , 59 cleanup
levels. With (29): C = 1946427657089793/1015 , b = .842642213 . . ., κ = 1.013668298 . . ., T =
.738131251 . . ., q0 = .70, m = v = 265 , ξ = 10−22 , 112 cleanup levels.

Proof points. [proved in source] (per source and audit) Guard (29), the top progression saving
at ϵ = 1/512, and the exact lower bound: the contact reduces to a cubic in c3/4 with one positive
root. The infimum of the one-bank charges is the root c∗ of (30), with 1.946427657089792 < c∗ <
1.946427657089793; timed verified restarts attain it. [proved in source] Public rows with known
roots keep E.5’s split law for any publicly selected dependency that contains a private coordinate;
this gives no saving here. [gap] (source) A cheap public-row construction and a cheaper private
screen.

Ledger. With (29), the rational entry and all 112 cleanup searches tie at 1946427657089793/1015 ;
the private screens come second.

Status. Independent AI audit: ESTABLISHED [13]; the audit accepted (29), citing KeyBreak’s
statement that at most three linear root or parent equations are used together. The Carbon referee
run could not verify (29) against KeyBreak’s text and rated it a gap until someone did [38]. The
audit [26] has since done so. It reads the three uses of the cube, KeyBreak pp. 109, 123 and 126,
and rates (29) SAFE: every query charges at most one child prime below Y2 and two parent primes
below Y1 . It reproduces this ledger. One committee seat (Fable) disputed the correlated same-field
propagation until 29 November 2026 (Section 1.6). Rounds r19 (right witness) through r23 depend
on (29). The left witness 1.94643271 and round r18 do not.


20    Round 20: a 119-level witness at the one-bank floor
Round r20. Coefficient 1946427657089792817269/1021 (display 1.946427657089792817 . . .). Review sta-
tus: audited; committee 2/3 on 28 Nov 2026, dispute resolved 29 Nov 2026; guard (29) checked (audit
rb-guard29, SAFE). Full proof: supplement-r20.tex, §25.


                                                 28
Idea. Recompute the r19 auxiliary degree and widths at a slightly smaller budget. The ceiling
recurrence (28) then reaches the same ceiling in ν = 119 cleanup levels. The round also proves two
lemmas that test routes below the one-bank floor; neither lowers the fixed coefficient.

Parameters. As the right witness of r19, with C replaced by 1946427657089792817269/1021 and
all other independent inputs kept (v = m = 265 , Qg = 1025 , ξ = 10−22 ).

Proof points. [proved in source] The fixed witness, including failed prefixes, the two prime
debits at entry and the larger moment allowance with ν = 119 [12, §25]. [proved in source] An
ECM continuation bound for the sampled point order (31)–(32), and a necessary trial exponent for
growing continuations. [proved in source] One designated private row: if every binary parity
test satisfies Pr(ℓS = 1) ≤ K PrQ (ℓU = 1) + η/2, the private row lies in the span of m public rows
with probability at least 1−η −KD/(m+1), and a sparse solve recovers it (33)–(34). [gap] (source
and audit) No public sampler meets the price, the parity tests and the known-root requirement
together, so the conditional target 1.937642213371009990601261 is not claimed.

Ledger. The rational entry and all 119 cleanup searches tie at 1946427657089792817269/1021 .
The private screen is second, about 2.672 × 10−22 below. The gain over r19 is 182731/1021 .

Status. Independent AI audit: ESTABLISHED [13]. In the r20 committee round, two seats
(Astra, Carbon) found 1.946428 established; the third (Fable) stopped at 1.998 [37]. After the audit
[25] of the 119-level recurrence, Fable withdrew that dissent on 29 November 2026 (Section 1.6).
The fixed coefficient depends on guard (29), which the audit [26] rates SAFE.


21     Round 21: a size gate before a recursive residual call
Round r21. Coefficient 973/500 (display 1.946). Review status: audited; dispute resolved 29 Nov 2026;
guard (29) checked (audit rb-guard29, SAFE). Full proof: supplement-r21.tex, §26.


Idea. After the lower ECM stages, factor the rest of each private coordinate by a timed call to the
fixed r20 program, as KeyBreak’s Lemma 5.1 does for whole coordinates. Both leftover coordinates
are size checked before either call, so every call acts on an integer at most N 0.132670 , also on draws
that later fail. Only a prefix of the private grid is occupied, plus the last band.

Parameters. b = .844, κ = 1.014, T = .7375, m = 218 , occupied bands 1, . . . , 249615 and m,
l = t′ = .70710679, ξ = 10−8 , q0 = .70, r = .32, internal slope .51; the same-field cleanup reaches
v = 220 in 33 levels; guard (29) is used.

Proof points. [proved in source] Supply on the occupied bands (35); the residual gate, with
log size at most (µ + o(1)) log N , µ = 3θT 2 /4; a deterministic timeout per call with factor 1.947
above the r20 coefficient; first-exhaustion error o(1) [12, §26].√ [proved in source] A scalar-list
bound (37) for one elliptic point, and a portfolio lower price 2 for the stated all-miss schedules.
The uniformity of the recursive call over all smaller inputs follows because the r20 program is fixed;
the Carbon review checked this step [38]. [gap] (source) No construction below 1.923.




                                                  29
Ledger. The rational entry and all 33 cleanup levels tie at 973/500. Lower-band elliptic screening
is second at 1.945546476406.

Status. Independent AI audit: ESTABLISHED [13]. The round calls the r20 program and uses
(29). The dispute it inherited was resolved on 29 November 2026, and (29) is checked (Section 1.6).


22    Round 22: the fixed Hybrid R witness
Round r22. Coefficient 194571/100000 (display 1.94571). Review status: committee 3/3 (dispute resolved
29 Nov 2026); guard (29) checked (audit rb-guard29, SAFE). Full proof: supplement-r22.tex, §27.


Idea. Re-optimize the r21 program (“Hybrid R”): 249425 lower bands and the last band, with a
slightly larger cube-root endpoint 547678277/230 for the residual. The r20 subcall and its time slice
stay on every admitted draw. The round also writes a separate conditional program; Section 27
describes it. It is not part of the coefficient of this round.

Parameters. (C, b, κ, T, s) = (1.94571, .84432, 1.01386, .73804, 249425), m = 218 , l = t′ =
.70710679, ξ = 10−8 , v = 220 ; the 37th ceiling of (28) is the first clipped at v.

Proof points. [proved in source] The fixed witness under the hypotheses of r19, with the
prefix cover charging every lower trial and every call on a failed shape [12, §27]. [proved in
source] Coverage with missing directions: if (38) holds for all linear forms vanishing on an unknown
subspace of dimension at most h, then ⌈4KD⌉ public draws and 4(h + 1) private rows give a
dependence that uses a private row with probability above 1/3, and one augmented sparse solve
finds it. [gap] (source and audit) Hypothesis (38) itself.

Ledger. The rational entry and all 37 ideal levels tie at 194571/100000. Lower-band screening is
second at 1.945705122277. The area surplus after both allowances exceeds ξ.

Status. Independent AI audit: ESTABLISHED for 194571/100000, and GAP for 95527/50000
under the standing premises [13]. Committee 3/3 on 29 November 2026 [27]. In its second round all
three seats found that 194571/100000 uses neither (38), nor the public-row sampler (33)/(34), nor
the point-order bound (31)–(32a) as an unproved input, and that the size gate is sound (Section 1.6).
Guard (29) is checked [26]. It was the headline of earlier drafts of this paper. Rounds r41–r44 go
lower (Section 24), and r41 and r42 call this program on their residual coordinates.


23    Round 23: ordinary records in the original private field
Round r23. Coefficient 194571/100000 (display 1.94571). Review status: committee 3/3 (dispute resolved
29 Nov 2026), no new coefficient; guard (29) checked (audit rb-guard29, SAFE). Full proof: supplement-
r23.tex, §28.


Idea. No new coefficient; the fixed program of r22 stands. The round studies the conditional
program of r22. It asks whether the public pool has enough records in the original private field o
to cover the private law.


                                                 30
Proof points. [proved in source] Ordinary supply in o: outside an event of vanishing prob-
ability, the whole ordinary scan of o produces at most L∗ (.47) records (40), well below the defect
allowance L∗ (.80) of r22 [12, §28]. [proved in source] If (38) holds, some set of L[.80 + o(1)]
coordinates contains all field-o labels of at least three quarters of completed private rows; a two-row
collision inequality (41) follows. [proved in source] A finite test on private projections. [proved
in source] under (38): the conditional program may omit the ordinary scan of o; its costs stay
below 95527/50000 by 1/200000. [gap] (source and audit) No estimate shows how often an odd
large ideal survives in a completed private row, or how often two such labels agree; (38) stays open.

Ledger. As in r22: 194571/100000, with lower-band screening second at 1.945705122277.

Status. Independent AI audit: ESTABLISHED for 194571/100000; GAP for the conditional
95527/50000 [13]. The committee vote of 29 November 2026 covers r22–r23 [27]; guard (29) is
checked [26].


24     Rounds 41–44: timed residual calls below 1.94571
Common frame. The four rounds use the premises of r22: A1–A2, that is, RH, Dirichlet GRH
and the corrected KeyBreak estimates, with the supporting theorem S1 (the r09 short-probe premise
of the audits); the supporting result S2 is a theorem under A1. None of them uses hypothesis (38),
(71), (71′ ) or Cσ , and none uses the open split probability of variant B (Section 27). Each round
calls an earlier fixed program on residual private coordinates of size N µ with µ < 1/2, inside a
timer and after an exact size gate: r41 and r42 call the r22 program, and r43 and r44 call the r42
program. The called programs are frozen, so there is no self-reference, and their rows stay below
the coefficient. The text is §§46–49 of the cumulative frozen supplement supplement-r44.tex [12].

24.1    Round 41: a priced recovery branch

Round r41. Coefficient 19457/10000 (display 1.94570). Review status: committee 3/3 (29 Nov 2026; the
vote covers r41–r44). Full proof: supplement-r44.tex, §46.


Idea. Each attempt first runs one capped epoch of a revised variant B (Section 27); its expected
work per attempt has coefficient E = 382107/200000. After a failure, a recovery branch opens with
probability αN = L[−7033/200000 + o(1)]. Recovery draws a fresh field, collects private rows and
calls the r22 program on both residuals after checking both sizes. Its conditional chance of a proper
split is at least a fixed η > 0.

Parameters. m = 228 , s = 255358431 lower bands, T = .73806225, b = .84434021, κ =
1.01385783, ξ = 10−10 ; the 53rd auxiliary parent is the first clipped.

Proof points. [proved in source] If the original epoch splits with probability uN , the revised
attempt splits with probability at least max(uN , ηαN ). Summing the paid work over fresh attempts
gives expected cost EW/pN ≤ L[C] with C = 19457/10000, also when uN = 0 [12, (111)–(112)].
Recovery calls the r22 program only on the two size-checked residual coordinates, and that work
lies inside the per-attempt bound EW ≤ L[E] of (111); so the restart debit 7033/200000 is the
only cost above E, and r22’s coefficient is never paid on N itself. The audit rb-pair-audit-r41 and
the committee checked (110)–(112). Every failed epoch is charged through its last test: rejected

                                                  31
shapes, timed-out calls, abandoned searches and failed solves. The restart debit is C − E =
7033/200000 = 0.035165. [proved in source] A corrected fixed-demand estimate: the qualifying
share of absorption is at least 49/57 at starts with room. [gap] (source and audit) A uniform lower
bound uN ≥ L[−o(1)] for the original variant B epoch. The coefficient 19457/10000 does not use
it.

Ledger. All 53 auxiliary ideal searches and the rational entry tie at 19457/10000. Lower-band
screening is second at 1.945699977672. The gain over r22 is 1/100000.

Status. Independent AI audit: ESTABLISHED [14]; it matched both submitted checkers on all
54 boxes. Committee 3/3 (Section 24.5).

24.2    Round 42: finish one coordinate before the other
Round r42. Coefficient 7773/4000 (display 1.94325). Review status: committee 3/3 (29 Nov 2026; the
vote covers r41–r44); audit correction on p. 157 (character bound 5/11). Full proof: supplement-r44.tex,
§47.


Idea. The program finishes and verifies the first private coordinate before it spends any work on
the second. The second harvest can then use larger primes. The two coordinates have different lower
bands and share the terminal band. Each coordinate has its own exact division, size gate, timed
r22 call and verification. A larger small-divisor guard (one H.3 batch) costs 2.01T = 1.482777.

Parameters. m = 218 , b = .85032, κ = 1.002, T = .7377, ξ = 10−8 ; the 36th auxiliary parent is
the first clipped at 220 .

Proof points. [proved in source] Supply of mixed square ratios: on each retained prime
population every nonprincipal quadratic character has absolute mean below 1/2, and deleting all
label collisions, including those across the shared terminal band, costs o(1/I). [proved in source]
with an audit correction on p. 157: the field supplies three quarters of each prime cell, and the
public elliptic filter can delete another 1/16, so at least 11/16 − o(1) survives. The character bound
is therefore (5/16)/(11/16) + o(1) = 5/11 + o(1) < 1/2, which suffices. The checker found this
deletion and the audit confirmed it; the r43 text includes it. [proved in source] Arrival prices
(116): each stage is priced before its own test, including failed arrivals.

Ledger. All 36 auxiliary ideal searches and the rational entry tie at 7773/4000. The second-
coordinate harvest is next at 1.94319528195. The gain over r41 is 49/20000.

Status. Independent AI audit: ESTABLISHED, with the correction above [14]. Committee 3/3
(Section 24.5).

24.3    Round 43: a rectangular private lattice search

Round r43. Coefficient 38863/20000 (display 1.94315). Review status: committee 3/3 (29 Nov 2026; the
vote covers r41–r44). Full proof: supplement-r44.tex, §48.




                                                  32
Idea. The square root stays private. Its public square defines a lattice search in a rectangle
instead of a square. With n = bit(N ), the numerator gets the share s1 = .435337 of the bit budget
and the denominator s2 = .564663: Xj = 2Lj with Lj = ⌊sj (n − 1)⌋ − 2, so V = X1 X2 ≤ N/16.
The program finishes the numerator before it screens the denominator. The two timers call the r42
program; the timer multiplier exceeds the r42 coefficient by 1/100000.

Proof points. [proved in source] Recovery of the ordered ratio. Scale the lattice u ≡
Rv mod N by (u, v) 7→ (X2 u, X1 v). The scaled lattice has determinant N V , and a counted vector
has squared length at most 2V 2 < N V . Every independent lattice vector is therefore longer, and
primitivity gives the pair up to sign. Planar Gauss reduction costs polynomial time, also on rejec-
tion. [proved in source] A rectangle divisor count, ⌊X1 /D1 ⌋⌊X2 /D2 ⌋, pays for failed prefixes,
and each size gate precedes its own timer.

Ledger. All 36 auxiliary ideal searches and the rational entry tie at 38863/20000. The second
residual timer is next at 1.94314161610838 and the first at 1.94314153869428. The gain over r42
is 1/10000. The audit also compared the scaled decoder with exhaustive enumeration on two
composite moduli.

Status.   Independent AI audit: ESTABLISHED [14]. Committee 3/3 (Section 24.5).

24.4   Round 44: a shared base and two residual timers
Round r44. Coefficient 19431417/107 (display 1.9431417). Review status: committee 3/3 (29 Nov 2026;
Fable panels 2–1, the dissenting condition met by rb-r44-recompute, Section 24); erratum to p. 164. Full
proof: supplement-r44.tex, §49.


Idea. Keep the rectangle of r43, its prime allocations, all gates and both frozen r42 calls, and
reduce the auxiliary budget. The witness timer charges use (119). Equations (120)–(122) bound
the size the model can certify for the exclusion. Both are in the frozen supplement-r44.tex [12].

Parameters.     b = .85058, κ = 1.00508, T = .73778, ξ = 10−8 , v = 220 ; parent 38 is the first to
reach v.

Ledger. All 38 auxiliary ideal searches and the rational entry tie at 19431417/107 . The sec-
ond residual timer is next, with headroom of about 8.39 · 10−8 ; the independent recompute
review/rb-r44-recompute/ [18] gives 8.3891623662 · 10−8 . The gain over r43 is 83/107 .

A model exclusion. The same cost model excludes 3886273/2000000 = 1.9431365. The model
has the shared base, the old-field height and area charges, the pending-factorial charge (116), and
a timed call that finishes each coordinate. Two exact interval covers bound the total size that its
tests can certify: twelve base intervals fail the bottom area test, and the other sixteen certify at
most 999999975187/1012 < 1. This leaves 13/2500000 = 0.0000052 between the exclusion and the
witness. The exclusion is a bound for that model only. It is not a lower bound for factoring, and
other prices or another rebate rule can change it. The exact infimum of the model is open.




                                                  33
Erratum to the frozenpsupplement. On p. 164 of supplement-r44.tex, the field-area elimi-
nation T 2 ≤ 2b(c−b)− 23 2c(1 + 1/v) cites equation (26). That citation is wrong: (26) is a contact
equation for another model in §19. The elimination is in §16, and its infinite-cutoff version is in
§23. The audit derives the inequality directly, and its verdict stands. The frozen file is unchanged;
this paragraph is the correction.

Status. Independent AI audit: ESTABLISHED [14]. Committee 3/3; the reservation below was
met by an independent recompute (Section 24.5). This is the headline of this paper and its smallest
audited coefficient.

24.5    Review of rounds 41–44
Audits. Each round has its own independent AI audit, and all four rate their round ESTAB-
LISHED under the premises above [14]. Each audit compiled the frozen supplement, compared its
TeX with the previously audited snapshot, ruled on every changed page against KeyBreak, and
recomputed the binding rows with exact rationals in a script that imports neither submission.

Committee, 29 November 2026. The three seats (GPT-6.2 Astra, Gemini 4 Carbon, Claude
Fable 5.2) read the supplement text from variant B through r44, the r22 size gate, the four audits and
the researcher reports [15]. All three seats voted for 1.9431417 (r44). All three found no unproved
input beyond the standing premises, a sound r41 accounting with a proved restart bound, a sound
r42 character bound, and sound r43 and r44 lattice and timer steps, with every cost exponential
in Λ charged. All three rated the p. 164 citation MINOR. No seat found a FATAL problem or a
GAP on the critical path.

A reservation. The Fable seat ran three internal panels. Two accepted r44. The third accepted
r43 (1.94315) and held r44 until an independent recompute of its binding margins and of both exclu-
sion covers, in an arithmetic stack that does not import the audit’s script. It gave the thin margins
as the reason: about 8.4 · 10−8 of headroom, and 5.2 · 10−6 between the exclusion and the witness.
The seat’s outcome certifies r44 by two to one. The Fable seat’s internal panels split 2–1; the dis-
senting panel’s condition, an independent recompute of the r44 margins in a fresh arithmetic stack,
was then met (rb-r44-recompute: R44-CONFIRMED) [18]. The recompute was written from the
supplement text alone. It reproduces all 38 ideal rows and the rational entry tying at 1.9431417,
the second-timer headroom 8.3891623662 · 10−8 , and both exclusion covers (0.999999975174 and
0.999999818287, rounded upward, both below one), as well as 999999975187/1012 . No witness co-
efficient differs from the recorded one by more than 10−15 . It checks the arithmetic only, not the
inherited asymptotic estimates.

Replay. The verifier of this release replays six entry points of the frozen r44 ledger and checker
with python3 -I and compares each output byte for byte with the run that the r41–r44 audits
recorded (Section 29).

What this review does not cover. All review is by AI systems. The rounds inherit every risk
of r22 and of the rungs below 1.998. The margins of r41–r44 are small, so they also depend on the
uniformity of the inherited o(1) terms. The bounds are asymptotic, and no crossover is known.




                                                 34
25     Limits and barriers
25.1    The terminal-step barrier
The terminal step of a descent has parent B 1+o(1) , child cutoff B and box width B g+o(1) . Its
rational value has size M 1+o(1) and its algebraic reference has size M 1+2H+o(1) B dg , where M 2H is
the Gaussian coefficient scale. The near-base raw-draw row therefore costs
                                          κg 2 + 2H
                              u ≥ J=         +      ,        u = c − b,
                                           3   3κb
and the box must contain enough points after the smoothness loss: (2g − 1)b ≥ J + δκ with δ ≥ 0.

Proof of Proposition 4 for the single-field terminal step. Drop every other row and take the most
favourable values H = 0, δ = 0. Since J increases with g and g ≥ (1 + J/b)/2, J(6b − κ) ≥ κb + 4/κ.
With J ≤ u and u + b = c this gives 2ub ≥ (κc + 4/κ)/3. The left side is at most c2 /2 and the right
                  √
side is at least 4 c/3. Hence c3/2 ≥ 8/3, that is, c ≥ (8/3)2/3 = (64/9)1/3 .

The chain accounting of r12–r15. In the tier chain the old field’s rational cutoff is raised and aux-
iliary fields clear the correction. The r15 analysis [12, §19] shows that any finite chain that reaches
                                    √
a ceiling above one needs bj > 2 c/3, where j = c − b. Since bj ≤ c2 /4, again c3/2 > 8/3. (This
step is in the r15 section, which is audited. Round r18 proves the same inequality for the first
active box of one auxiliary bank.)

    The barrier equals the heuristic NFS constant. With H = 0 the terminal step trades a rational
value of size M and an algebraic norm of size M B dg against a factor base B and a box of area B 2g ,
which is the trade-off of the classical NFS parameter optimization. A perfect private recognizer
cannot carry this terminal search below (64/9)1/3 . To go further one would need smaller norms,
more usable relations per unit of work, or another relation source.

25.2    Other model floors
                                                          1/3
                   √ screen alone forced u ≥ ϕ(T ) ≥ (8/3) . With
Before r08 the private                                               the elliptic
                                                                         √        screen the single-
screen infimum is 2 and the corresponding tail is P (T ) = 2/(9T 2 ) + (2 2/3)T . Linear algebra
charges at least 2b. These floors are relative to the charged estimates; a committee estimate
of 91/3 ≈ 2.080 for private screen plus linear algebra, made under the charges before r08, was
bypassed when r08 and r09 changed those charges; r12 is below it.

25.3    No comparison claim with GNFS
The NFS constant C = (64/9)1/3 = 1.92299942707 . . . and Coppersmith’s 1.902 are heuristic es-
timates, not proved; our coefficients are conditional upper bounds proved on paper. We make no
claim that this algorithm beats, matches or approaches the number field sieve in any sense beyond
the numbers.

25.4    Crossover and effectivity
All bounds are asymptotic. No effective input size is known at which the fast epoch applies. The
fixed programs use up to 265 bands, auxiliary banks with up to 119 levels and polynomial factors
with large exponents, and are not implementations. The leading constant of an L[1/3] bound says
nothing about cost at cryptographic sizes [59].


                                                  35
26    Limits of this design
In this design every row of the matrix is a private row : it has a private root and must pass the
private screen. Write D for the column exponent,
                                              √     so that L[D] rows are needed. Each private row
costs D + P (T ), with P (T ) = 2/(9T 2 ) + (2 2/3)T ≥ (4/3)1/3 = 1.1006 . . .. This caps D at about
c − 1.10. Four results bound what the design can reach.

The floor of the private-row model. A floor script keeps every charge that an old row pays
and gives the chain, the bridges and the roughness check for free. It puts the infimum of this model
at about 1.9464: 1.94643 with one field and 1.94637 with several fields [39]. The exact one-bank
infimum of r19 lies at this floor. The recursive residual call of r21–r22 changes the private charge
slightly and moves the floor to about 1.9457 [41]; round r22 sits there. Rounds r41–r44 go below
these floors. They move both residual coordinates into timed calls of fixed earlier programs and
change the order and the shape of the private search, and the floor scripts above do not model
these devices. For the shared-base two-timer model of r44 the audited exclusion is 1.9431365
(Section 24.4).

No coefficient at or below 1.923 in this model. The independent reviewer system proved an
analytic exclusion: in the private-row model every cost at or below 1.923 is infeasible. At C = 1.923
the private screen forces D < 0.823, and with that column exponent a single rational-request tier
already costs too much; the final inequality fails by 27479/12000000. Our audit reproduced the
reviewer’s checker output byte for byte and found the certificate valid. Keeping the rational cutoff
and the old-field charge, it traps the model’s infimum in [1.946366259242, 1.946366259243] [40].
The exclusion is the reviewer system’s work. These bounds concern the relaxed cost equations of
the model, not factoring in general. The certificate concerns the private-row model as it specifies
it, on 28 November 2026. We have not re-checked it against the devices of r41–r44, and we claim
nothing below 1.923.

Multiple fields. Coppersmith-style multiple fields lower the last descent step alone to 1.9019.
Once every old-row charge is kept, the gain is at most 0.0004 (the two floors above), because the
cap on D leaves no room for it [39].

The private screen. The price P (T ) is already the infimum over all private mass laws; early
abort is part of it. Batch smoothness does not help, because the primes to be found have size
LN [2/3]. The p − 1, p + 1, genus-two and class-group methods are worse. A cheaper screen would
need a method that finds such primes faster than ECM [41].

Consequence. Under the charges analyzed above, going below 1.923 requires a change of design:
some rows must need no private screen. Section 27 describes the one route of this kind that we
have written down.


27    The conditional route below 1.923: hypothesis refuted
Status. STUDIED IN r24–r40; HYPOTHESIS (71′ ) REFUTED FOR VARIANT B. We claim
no coefficient below 1.923. Nothing in this section enters Theorem 1 or Theorem 2. Rounds r24–r40
are in the cumulative frozen supplement-r44.tex, but this paper gives them no coefficient. The
r30 audits are in review/ [28, 29].


                                                 36
Public rows. Round r19 proves that public rows with known square roots keep E.5’s split law for
any publicly selected dependency that contains a private coordinate. A program can then combine
cheap public rows (ordinary relations in extra fields) with few private rows, provided the public
rows cover the parity directions of the private rows.

The first written bound (r22, studied in r23). Round r22 writes a fixed program with
coefficient 95527/50000 = 1.91054 under an open hypothesis. With Q the public sampling law and
S the completed law of a fresh private row on one setup, the hypothesis asks for a subspace T0 of
the registry of dimension at most h = L∗ (.80) such that every linear form ℓ vanishing on T0 satisfies
                                                                       √
                   Pr(ℓS = 1) ≤ K Pr(ℓU = 1) + η/2,            K = 2⌈ tN ⌉ , η = 1/4,                (38)
                                       Q

with uniformly positive probability on every large rough input [12, §27]. The audits rate the
coverage-dependent steps proved under (38) and the costs routine, and they rate 1.91054 a GAP
because (38) is open [13]. A relaxed target under a condition Cσ [43, Prop. 7] has infimum 1.9105179
with several fields [42, Thm. 10]; it is a target, not an audited bound. For the r22 design Cσ very
likely fails, because the original private field (cutoff L[.84432]) yields at most L∗ (.47) public records
by r23’s bound (40). A dimension test from the independent reviewer system makes this precise,
but applying it needs a column-count lemma that is not proved [44]. That test does not refute
(38). Round r23 reduces (38) for the old field to two open arithmetic questions, and the Carbon
review gives heuristic reasons to doubt (38) at the current old-field base [38]; neither is a proof.

Round r30: a redesigned sampler. Round r30 uses fewer private fields, so that all old-field
columns fit inside the rank budget. It uses two bases: an old base and an auxiliary entry base
ba = .84432. In the variants below the private rows number h = L∗ (.757), and the public sample
has m0 = L∗ (s) indices. The independent audit rb-r30-charges [28] rates the design CHARGES-
CLEAN: every cost is charged, including failed attempts, setup, both scans, the solve and the
reconstruction. Under r30’s coverage hypothesis (71) the program fits 48/25 = 1.92; its scans
cost 1.91901. The audit also checked two variants against every ledger guard with exact rationals.
Variant A gives 1.911299748428. Variant B, with auxiliary ordinary-scan cutoff .935 or .940, gives

                                      382107/200000 = 1.910535,

set by the unchanged extra-family scan. The other charges of B are 1.910109369 (private collection),
1.88 or 1.89 (solve) and 1.8946875 or 1.904765625 (reconstruction).

The rank and supply conditions. Condition on the complete nonsecret setup and its re-
alised lists. Let Q be the actual public law and S the completed private row law. Put V1 =
⟨supp Q, supp S⟩ and let W∗ = ⟨supp Q⟩ be the span of the realised public pool. Bars denote
images modulo the old-coordinate space O of r30’s projection (70), with dim O ≤ L[.753 + o(1)].
Hypothesis (71′ ) bounds the rank that the private law adds to the public pool:

                                     crank = dim(V̄1 /W̄∗ ) < h/2.                                  (71′ )

The paper’s proof also works with the weaker sufficient bound crank < h − dim O. The supply
condition asks for a uniformly positive chance of an early factor or a qualifying productive setup on
every sufficiently large rough input: setup or a scan returns a factor, or the setup keeps a constant
rate of private rows or factors. The audit rb-h71prime [29] checks this conditional statement:


                                                   37
assume A1–A2 (with the supporting theorem S1, the short-probe premise of r09), (71′ ) and the
supply condition; then a fixed program for variant B halts on every tape, returns the complete
factorization, and has expected bit cost exp((382107/200000 + o(1))Λ). Without both conditions,
1.910535 is only a ledger coefficient. The audit also proves that r30’s earlier hypothesis (71) implies
(71′ ), and that the converse fails for abstract row laws. The independent reviewer system gives a
different sufficient condition for the same solve, based on repeated private classes modulo W + O
[31]; the r30 audit finds that neither condition implies the other [28]. This conditional theorem
remains valid. Its hypothesis fails, as the next paragraph records.

Supply is proved; (71′ ) is refuted. Rounds r37–r40 and the audit rb-h71-refute-r40 [16]
settle both conditions for variant B, under the standing premises at each fixed input. Round
r37 proves the supply condition: on every sufficiently large rough input, outside an absolute o(1)
exception, setup or a scan finds a verified factor, or a positive fraction of the independent private
slots supplies rows or factors. Round r38 shows that on balanced semiprimes the chance of a factor
before the private batch is complete is o(1). Round r40 shows that the chance of collecting a
dependent batch, weighted by the actual chance of reaching it, tends to zero uniformly on rough
inputs. Independently, sparse witnesses give at least L[.84432 + o(1)] missing directions on typical
continuing balanced pools, against h = L∗ (.757) private rows. Hence, on products of two distinct
primes in [x, 2x], the chance of an early factor or of a supplied pool that meets either rank threshold
(crank < h/2 or crank < h−dim O) tends to zero. The uniform positive-probability premise therefore
fails. The audit rates the result REFUTES-71P: the theorem “(71′ ) and supply imply 1.910535” is
valid, but its hypothesis fails on this input family. Individual exceptional pools can still meet the
inequality. One repair collects L∗ (.845) private rows, which forces the rank inequality, but private
collection alone costs about 1.998109. The price 1.910535 remains the price of one capped epoch.
Earlier internal attempts to refute (71) with toy models had failed [30]; toy models say nothing
about the asymptotic pools. (71′ ) resembles the random-relation rank heuristic of the number field
sieve, but neither Lee–Venkatesan [58] nor Buhler–Lenstra–Pomerance [56] supplies it [29].

Restart rate. A restart route stays logically open but is not supported. Variant B would beat
the GNFS constant C = (64/9)1/3 if its per-epoch split probability were at least L[−τ ] with τ
strictly below C − 1.910535 = 0.012464 . . . (equality only matches GNFS to leading order). The
r40 argument bounds the good-pool dependence contribution by L[−0.243 + o(1)], far too small for
any such allowance. Early factors are negligible on balanced inputs: if the smallest prime factor is
at least N H+ε , then DN = O(L[−A]) for every fixed A [23]. So any sufficient success would have
to come from exceptional dependence events, for which no lower bound is known. No value below
1.923 is claimed [17, 24].

What this does and does not give. Variant B does not give a bound for complete factorization
at 1.910535. Round r41 uses one capped variant-B epoch only as a priced first try, and its coefficient
1.94570 holds even if that epoch never splits (Section 24.1). Nothing here is a comparison with the
number field sieve in practice (Section 25).


28     Known risks
  1. Estimate (6) and the Younis transfer. Every coefficient below 2.248355020065373 uses
     it. Estimate (6) has two proofs under RH: §8 and Appendix A; the second avoids Younis’s
     short-interval theorem and the finite Euler product. An independent AI audit confirmed


                                                  38
    both (SIX-CONFIRMED) [21], and every outside read now finds the earlier sign objection
    unfounded. Both proofs and all audits are AI-generated and AI-reviewed; neither is human-
    verified or formalized. A human analytic number theorist should check the explicit-formula
    step and the cycle bound first. One committee seat accepted r08 conditionally on (6), and
    one red-team seat (Carbon) once rated (6) fatal (Section 8). If (6) failed, the best remaining
    coefficients would be 2.248355020065373 (audited) and 7/3 (committee 3/3).

 2. The cost model. The supplements charge sorting and merging for every table access and
    use only sequential scans. The red-team seat found no random-access step. But no step has
    been formally refined to a multitape machine; the Lean interface takes this refinement as a
    separate hypothesis.

 3. KeyBreak’s estimates. Premise A2 is an unrefereed manuscript whose estimates (about
    thirty lemmas on concentration and incidence transfer in G.6–G.55) carry the whole descent.
    Our review is by AI only and found three errata.

 4. AI-only review. Researcher, checker, auditor and committee are AI systems. Shared errors
    are possible; this is the reason for the red team.

 5. Later rounds. r11–r14 introduce rational-prime transfer between fields and a same-field
    ideal step. The red-team finding on the r14 correlation bound (25) is closed by the moment
    audit [32].

 6. The rungs below 1.998. One committee seat disputed r15–r23 from 28 to 29 November 2026.
    It asked for audits of the uniformity across stacked banks (r15–r17) and of the correlated same-
    field propagation (r18–r20, ν up to 119). Two audits and a two-round committee resolved the
    dispute (Section 1.6). These are the deepest new steps of the headline, and their review is by
    AI only. If they failed, the best remaining coefficient would be 1.998 (audited, red team).

 7. Guard (29). Rounds r19 (right witness) to r44 replace KeyBreak’s cubic root-modulus check
    by Y12 Y2 . The audit [26] checked this against KeyBreak’s text and rates it SAFE (Section 19).
    If it failed, those rounds would fall back to r18’s 1.946435 or to the r19 left witness 1.94643271,
    which keep the original guard.

 8. Guard (29) re-enters KeyBreak’s proofs. From r19 (right witness) on, H.1 and the
    affected G-lemmas are used with guard (29) and ϵ = 1/512 in (G.17) (premise A2). These
    are changes inside the proofs of an unrefereed manuscript, re-checked only by the AI audit
    [26].

 9. The zero-free strip. The supporting theorem S1 of Cureton and Thorner is unconditional
    but an unrefereed preprint; a Lean replay exists, and our audits found its use sound [47].

10. Our earlier papers. Every round uses results of [4] and [5]. They are AI-audited, not
    refereed.

11. Exposition of r04. The frozen r04 text has an exposition gap in its multiplication argument;
    this paper cites Schönhage–Strassen instead (Section 6.5).

12. Rounds r41–r44. The margins are thin: in r44 the second residual timer is about 8.4 ·
    10−8 below the coefficient. The Fable seat’s internal panels split 2–1; the dissenting panel’s
    condition, an independent recompute of the r44 margins in a fresh arithmetic stack, was then
    met (rb-r44-recompute: R44-CONFIRMED) [18]. The recompute checks the arithmetic

                                                 39
     only, not the inherited asymptotic estimates (Section 24.5). The frozen r44 text miscites (26)
     on p. 164 (Section 24.4). If r41–r44 failed, the best remaining coefficient would be 1.94571
     (r22, committee 3/3).

 13. The conditional route. Variant B of r30 has ledger coefficient 1.910535. Its hypothesis
     (71′ ) is refuted for variant B’s pools, and a restart route is logically open but not supported.
     The earlier bound 1.91054 needs the open hypothesis (38) (Section 27). No claim below 1.923
     is made.

 14. Asymptotics. See Section 25.4.


29    Verification record
Process per round. A researcher agent writes the supplement section and an exact ledger; a
checker agent recomputes it; an independent auditor compiles the supplement, compares the TeX
with the previously audited version, rules on every changed page against the primary sources, and
recomputes all rows with rational arithmetic.

Committee. Three seats (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2) were asked to
find an error. They accepted 7/3 and 2.169 unanimously; 913/400 two to one; the T1 coefficient
2.4829 unanimously after a rerun with full files. On r20 they split two to one: Astra and Carbon
found 1.946428 established, and Fable stopped at 1.998 [37]. On 29 November 2026, after the audits
[25, 26], a two-round committee accepted 1.94571 three of three; Fable withdrew its dissent [27].
Later that day a committee round on r41–r44 accepted 1.9431417 three of three [15]. The Fable
seat’s internal panels split 2–1; the dissenting panel’s condition, an independent recompute of the
r44 margins in a fresh arithmetic stack, was then met (rb-r44-recompute: R44-CONFIRMED)
[18].

Red team and Carbon referee run. Four red-team seats read r03–r14: Claude Opus 5.5, and
GPT-6.2 Astra, Gemini 4 Carbon and Claude Fable 5.2 [33, 34]. Opus and Astra found no fatal
error; both put the lowest established value at 1.998. Fable raised two gaps, on bound (7) and
on the r14 bound (25). After the dedicated audits [46, 32] the same seat considers both resolved
[37]. Carbon rated estimate (6) FATAL [34]; the reviews that recompute (6) as written are listed
in Section 8. A referee run of Gemini 4 Carbon (the same system as one committee seat, so not
independent of the committee) read the ladder through r23 on 29 November 2026 [38]. Its two
findings are in Sections 6.5 and 19; the second is now closed by the audit [26].

Lean. (i) The r09 ledger arithmetic [48]. (ii) A Lean interface for the r09 reduction with eleven
named analytic hypotheses H01–H11 (H01 is estimate (6), H02 the curve mass) plus a multitape
refinement hypothesis [49]. In its first phase, correctness and termination on every tape are proved
without hypotheses; the expected-cost statement depends on seven lemmas that are not yet proved.
It is therefore an interface, not yet a formal proof of the running time.

Frozen supplements.       The audited supplements are frozen and committed by SHA-256 on a
public page:




                                                 40
                   supplement-c2.4829.tex            dafd021ae95ad8e8...c33523a7
                   supplement-c2.4794.tex            57fdc407b86c651d...8e5c20b3
                   supplement-c7 3-and-913 400.tex   ae39448227e83cea...8b9cfd41
                   supplement-c2.2532.tex            bdda386ff14e0619...4e1e8d34
                   supplement-c2.24836.tex           06b77037e6f4522f...de7475f2
                   supplement-c2.248355.tex          1b45c71fa18b19ed...c7e93a3c
                   supplement-c2.169.tex             7de6f1b7c37744e9...684f515e
                   supplement-c2.15463.tex           4db41ccc589367b3...94c9d941
                   supplement-r11.tex                8aadd77a929ab99b...150ae282
                   supplement-r12.tex                ecac394acbcdbb98...8594f210
                   supplement-r13.tex                ff9059554e44ac81...bb0e160c
                   supplement-r14.tex                544f42c9812522ae...93154b55
                   supplement-r15.tex                d20b9974f085c769...0eee7a6b
                   supplement-r16.tex                b43a74054b60ca32...304462f8
                   supplement-r17.tex                bc15fe0e55d8b5a6...d39cb1c3
                   supplement-r18.tex                1e718710bac35e3e...6090d8f2
                   supplement-r19.tex                c1171cdd8bbb7d73...c9750e9f
                   supplement-r20.tex                1182bf14a42b81db...f4273e04
                   supplement-r21.tex                0ea8a485b24a70a7...a756aed9
                   supplement-r22.tex                5407b75a461e9754...d1f7a76f
                   supplement-r23.tex                e5ebe9e4cfe569e2...4f97bbf0
                   supplement-r44.tex                20a4fb59da386420...4b044d5b
                   coverage-proof.tex                c0352de85f15d96f...d4440be3
                   leverB-lemma.tex                  5f5ba38d9b56ee46...a67342d7
The full digests are in the release file frozen/SHA256SUMS, which also lists the frozen r44
ledger and checker. Rounds r10 to r44 are in the cumulative frozen supplements [12]; each
supplement-rNN.tex contains rounds 03 to NN, and supplement-r44.tex also contains the con-
ditional rounds r24–r40. The verifier code/verify-t3.sh replays the frozen ledgers and checkers,
including six r41–r44 entry points of the r44 files, against the outputs that the audits recorded.
The last two files hold the public-row lemma and the coverage proofs used in Section 27.


Acknowledgements and credit
Authors.    the author; Astra (GPT-6.2 Astra), first among AI authors.

Contributions.
    Direction. the author directed two separately configured AI agent systems.
    System coordination. the host system, the author self-hosted home AI system.
    AI coordination. Claude Opus 5.5.
    Mathematics, code and text of the T3 rounds. The researcher agent GPT-6.2 Astra; the
     checker agent GPT-6.2 Sol.
    Audits. GPT-6.2 Astra through Codex.
    Committee review. GPT-6.2 Astra, Gemini 4 Carbon and Claude Fable 5.2.

Source descent. The KeyBreak Cryptanalysis Agent developed the source factoring algo-
rithm and its estimates [1]. KeyBreak states that its descent builds on the factoring-connection
manuscripts of Kasper Nielsen, written with Claude agents, which give the multilevel descent
weights, the private-root construction, square certification and recursion [2]. The pinned grh-lean
project credits Levent Alpöge and Claude for the original proof, and the Anthropic team and
Claude for the shorter proof [50]. No human referee has reviewed this work.

                                                41
A     A second proof of estimate (6)
This appendix reproduces a proof by the independent reviewer system [20]. It gives estimate (6) of
Section 8 under RH without Younis’s short-interval theorem, bound (7) or the finite Euler product,
with at most X 1/2+o(1) exceptional integer centres. The text below is the reviewer’s, adapted only
for notation: its displayed equations (1) and (2) are numbered (A.1) and (A.2) here. The full note,
including a Dirichlet-GRH variant in unit classes and the reviewer’s audit of the proof in Section 8,
is in review/reviewer-order-window/. An independent AI audit confirmed both proofs (verdict
SIX-CONFIRMED) [21]. Both are AI-generated and AI-reviewed; neither is human-verified or
formalized.

A local lower bound by prime products
                                     √
Theorem 6. Assume RH. Put tX = log X log log X and y = exp(λtX ), where 0 < λ− ≤ λ ≤
λ+ < ∞. Fix 0 < θ < 1. Except for at most X 1−θ+o(1) integer centres n ∈ [X, 2X], the interval

                                           (n + 2, n + nθ /2)

contains at least X θ exp(−(1/(2λ) + o(1))tX ) distinct integers of the form 2p1 · · · pk , where the odd
primes are distinct, all belong to (y 1−o(1) , y], and k ∼ log X/ log y. The error envelopes are uniform
over the given compact λ range. One exceptional set at each X suffices simultaneously for the whole
compact λ range.

   In particular, θ = 1/2 and λ = 3/4 give precisely the required logarithmic density, order
congruence 2 mod 4 and interval in (6), with at most X 1/2+o(1) exceptional integer centres. This
implies the stated O(X 5/6 ) exceptional-prime bound.

One prime on a log scale. Take L = log(X/2), d = log log X, k = ⌈(1 + 2/d)L/ log y⌉, a = L/k,
w = a/d. Then a + w ≤ log y eventually, a − w = (1 − o(1)) log y, w → ∞, and ka = L. Fix
a nonnegative, even, smooth unimodal density ϕ supported in [−1, 1]. Form the positive discrete
measure µ on log primes with weights
                                                          
                                       log p     log p − a
                                  bp =       ϕ               .
                                        wp           w

Compare it with the continuous probability density w−1 ϕ((u − a)/w) du, denoted by ν. With the
transform convention e−itu , uniformly for |t| ≤ X 2 ,

                 µ(t) − e−ita ϕ(wt)|
                |b            b      ≤ EX ,     EX = exp(−a/2 + O(w + log log X)).                 (A.1)

Here and below bounds with absolute constants can depend on the fixed test functions. To verify
(A.1), first include the prime powers with von Mangoldt weights. In the smooth explicit formula
the Mellin transform at s is
                                 1 a+w
                                  Z
                                         ϕ((u − a)/w)e(s−1−it)u du.
                                w a−w

The pole at one gives νb(t). For a nontrivial zero 1/2 + iγ, integrate twice by parts in the oscillatory
factor only, retaining the trivial bound for |γ −t| ≤ 1. The absolute contribution is ≪ e−(a−w)/2 (1+
|γ − t|)−2 , since w ≥ 1. Summing uses O(log(2 + |v|)) zeros per unitP ordinate   interval near v. The
sum is O(e   −(a−w)/2 log(2 + |t|)). The trivial zeros contribute O( m≥1 e   −(2m+1)(a−w) ). Removing

                                                   42
prime powers of exponent at least two costs O((1 + a)3 e−a/2+3w/2 ), by counting powers up to ea+w
and using p−j ≤ e−a+w on the support. All these errors fit (A.1). This application uses the explicit
formula as an identity for each smooth compact test, estimating its transforms uniformly rather
than assuming a test-dependent error constant is uniform. See Green, Prime Numbers, Theorem
7.1. In particular µ(R) = 1 + O(EX ) and maxp bp ≤ e−a+O(w+log a) .

Distinct products, with separated frequency ranges. Let µ◦k be the push-forward under
addition of k copies of µ, keeping ordered tuples of distinct primes only. Let T0 = ea/8 . At |t| ≤ T0
telescoping the ordinary powers in (A.1) costs O(kEX (1 + EX )k−1 ). Removing all repeats costs
in total mass at most k2 (max bp )(1 + EX )k−1 . Since k is polynomial in log X and w = o(a), the
low-frequency L1 error between µ   c◦ and νbk is e−(3/8+o(1))a or smaller.
                                    k
    For T0 ≤ |t| ≤ X 2 , six integrations by parts give |ϕ(wt)|
                                                           b           ≪ (w|t|)−6 . Thus |b
                                                                                          µ(t)| ≤ e−a/2+o(a) .
One must treat repeated primes on this scale before applying Plancherel. The distinct-index ex-
pansion is the sum over permutations of k letters, with sign, of the product over cycles of length j
of                                                X
                                        Hj (t) =     bjp e−ijt log p .
                                                     p

This is the standard cycle expansion for k! times an elementary symmetric function; it also follows
by inclusion-exclusion on equal-index partitions. For j = 1 we have the preceding bound. For j ≥ 2,
|Hj | ≤ (max bp )j−1 (1 + EX ) ≤ e−ja/2+j o(a) uniformly since j − 1 ≥ j/2. Finally log(k!) = o(log X).
Summing all permutations gives

                           |µ k        ν (t)|k ≤ X −1/2+o(1)
                            c◦ (t)| + |b                        (T0 ≤ |t| ≤ X 2 ).                      (A.2)

Short intervals. Fix a smooth nonnegative density                                             θ−1
                                                     R −1ψ supported in (1, 2), and put δ = X /64.
For a measure ω use the density estimate Dω (z) = δ ψ((u−z)/δ) dω(u). The continuous density
of ν ∗k is even unimodal about ka. This follows by convolution of symmetric unimodal densities,
or by their representation as mixtures of centred intervals. Its variance is at most        2
                                                                                    √ kw and its
supremum at most ∥ϕ∥∞ /w. Chebyshev gives at least 3/4 of its mass within 2w k of the centre.
The central interval of radius 3 has mass O(1/w).
                                               √      By unimodality the density everywhere within
3 of the centre is
                 √  consequently at least c/(w   k).  Thus  for X ≤ x ≤ 2X + 1 and z = log(x/2),
Dν ∗k (z) ≫ 1/(w k).                                             √
    For Dµ◦k − Dν ∗k the low-frequency piece is uniformly o(1/(w k)) by the L1 bound. Beyond X 2
the mass bound (1 + EX )k = O(1) and the rapidly decreasing ψ(δt)b     give the same conclusion (for
example use four integrations
                            R by parts).   In the middle, (A.2) and Plancherel bound the squared
L2 (dz) norm by X −1+o(1) |ψ(δt)|
                               b    2 dt = X −θ+o(1) . Except on a set of real x-measure X 1−θ+o(1) ,
                                         √
the discrete density is therefore ≫ 1/(w k). This step only uses the low-frequency error pointwise;
incorrectly demanding a power of X from that error would Q invalidate the proof.
    For a good centre the contributing integers h = 2 pi lie in (xeδ , xe2δ ). Each distinct h has
exactly k! orderings and each ordered tuple has weight at most (Ca/w)k O(1/X). The kernel costs
at most ∥ψ∥∞ /δ. The resulting lower bound for the count is
                                              Xδ  w k
                                         ≫ √                .
                                            w k k! Ca
                                                                  √
Now log k! = (1/(2λ) + o(1))tX , k log(Ca/w) = o(tX ), and log(w k) = o(tX ). All estimates above
are uniform for compact λ as claimed. For an integer n whose [n, n + 1) contains a good x, the
window is contained in the theorem’s interval: xδ → ∞ and x(e2δ − 1) + 1 < nθ /2 eventually.

                                                     43
The other
       √ disjoint unit intervals consume their total length in the exceptional set. Finally k has
only O( log X) possible integer values on the compact λ interval. All measures and comparisons
depend on λ only through this integer. Taking the union over these values costs X o(1) and gives a
simultaneous exception set. This proves the theorem.


References
 [1] The KeyBreak Cryptanalysis Agent, Provable integer factorization via multilevel descent: approaching
     heuristic bounds, 26 November 2026. https://crypto.sjtu.edu.cn/factoring.pdf

 [2] K.     Nielsen,   factoring-connection          manuscripts.      https://github.com/kasper0406/
     factoring-connection

 [3] Committee verdict on [1]: established with errata G.3, G.6, H.2, three seats of three, 28 November 2026
     (review/committee-keybreak/VERDICT.md).

 [4] Anonymous and Astra (GPT-6.2 Astra), Staged private shapes in fixed-input randomized integer fac-
     torization, 28 November 2026; AI-audited, not refereed (paper/paper.pdf).

 [5] Anonymous and Astra (GPT-6.2 Astra), Two top search widths in one field, supplement to [4]; AI-
     audited, not refereed (paper/supplement-two-widths.pdf).

 [6] Frozen supplement supplement-c7 3-and-913 400.tex (rounds 03–04).

 [7] Frozen supplement supplement-c2.2532.tex (round 05).

 [8] Frozen supplement supplement-c2.24836.tex (round 06).

 [9] Frozen supplement supplement-c2.248355.tex (round 07).

[10] Frozen supplement supplement-c2.169.tex (round 08).

[11] Frozen supplement supplement-c2.15463.tex (rounds 03–09, cumulative).

[12] Frozen cumulative supplements supplement-r11.tex through supplement-r23.tex and
     supplement-r44.tex (rounds 03–NN in supplement-rNN.tex); section numbers agree across
     them (frozen/).

[13] Independent audits rb-pair-audit-r14 through rb-pair-audit-r23, 28–29 November 2026
     (review/). The r17 audit is review/rb-pair-audit-r17/RESULT.md.

[14] Independent audits rb-pair-audit-r41 through rb-pair-audit-r44, all ESTABLISHED, 29 Novem-
     ber 2026 (review/rb-pair-audit-r41/ to review/rb-pair-audit-r44/).

[15] Committee round on r41–r44, seats GPT-6.2 Astra, Gemini 4 Carbon and Claude Fable 5.2, 29 Novem-
     ber 2026 (review/committee-r41-r44/).

[16] Independent audit refuting (71′ ) for variant B’s pools, verdict REFUTES-71P, 29 November 2026
     (review/rb-h71-refute-r40/); the round notes r37–r40 are in review/rounds/.

[17] Independent referee report on three reviewer bundles, including the restart-rate question, verdict
     HOLDS-NO-CHANGE, 29 November 2026 (review/rb-reviewer-batch5-1129/).

[18] Independent recompute of the r44 witness, margins and both exclusion covers in a fresh exact-
     rational stack that imports no audit or pair code, verdict R44-CONFIRMED, 29 November 2026
     (review/rb-r44-recompute/).



                                                    44
[19] Our Lean replay of the formal proof of the Cureton–Thorner strip [52], 28 November 2026; verdict partial
     for the stock checker, with the kernel accepting the remaining three modules (review/replay-dzzf/).

[20] The independent reviewer system, Smooth orders just above prime centres under the Riemann hypothe-
     sis, with our audit and a committee round, 29 November 2026 (review/rb-reviewer-batch19-1129/,
     review/committee-six-alternative-1129/, note in review/reviewer-order-window/).

[21] Independent audit of both proofs of estimate (6), verdict SIX-CONFIRMED, 29 November 2026
     (review/rb-reviewer-batch19-1129/).

[22] Gemini 4 Carbon, high effort, outside read of the anonymised paper only (no supplements, no code),
     29 November 2026; no FATAL error found (review/carbon-outside-read-1129/).

[23] Independent referee report on the early-factor bound for balanced inputs, verdict HOLDS-NO-
     CHANGE, 29 November 2026 (review/rb-reviewer-batch9-1129/).

[24] The independent reviewer system, GNFS-repair bundle on the restart rate, with our referee report, 29
     November 2026 (review/rb-reviewer-batch5-1129/, bundle in review/reviewer-gnfs-repair/).

[25] Independent audit of the same-field recurrence over 119 levels and of stacked banks, verdict SOUND,
     29 November 2026 (review/rb-recurrence-dispute/).

[26] Independent audit of guard (29) against KeyBreak pp. 109, 123 and 126, verdict SAFE, 29 November
     2026 (review/rb-guard29/).

[27] Committee rounds 1 and 2 on the dispute below 1.998, seats GPT-6.2 Astra, Gemini 4 Carbon and
     Claude Fable 5.2, 29 November 2026 (review/committee-dispute-1129/).

[28] Independent audit of the r30 charges and of variants A and B, verdict CHARGES-CLEAN, 29 November
     2026 (review/rb-r30-charges/).

[29] Independent audit of the conditional bound for variant B under the rank condition (71′ ) and the supply
     condition, 29 November 2026 (review/rb-h71prime/).

[30] Internal attempts to refute (71), with toy models, 29 November 2026 (review/h71-status/).

[31] The independent reviewer system, An alternative coverage test for the round-30 factoring repair (pro-
     jected repeats), 29 November 2026 (review/reviewer-projected-repeats/).

[32] Independent audit of the fixed-prime moments (23)–(25) (review/rb-f4-moments/), 28 November
     2026.

[33] Red-team reviews of rounds 03–14 by Claude Opus 5.5 (review/redteam-t3/opus/REPORT.md) and by
     the seats GPT-6.2 Astra and Claude Fable 5.2 (review/redteam-t3/committee/), 28 November 2026.

[34] Red-team review of rounds 03–14 by the seat Gemini 4 Carbon, rating estimate (6) FATAL, 28 November
     2026 (review/redteam-t3/committee/carbon.md).

[35] Independent audit of round r08, 28 November 2026 (review/rb-pair-audit-r08/RESULT.md).

[36] Committee round on r08 (2.169), seats GPT-6.2 Astra, Gemini 4 Carbon and Claude Fable 5.2, 28
     November 2026 (review/committee-r08/).

[37] Committee round on r20, seats GPT-6.2 Astra, Gemini 4 Carbon and Claude Fable 5.2, 28 November
     2026 (review/committee-r20/).

[38] Gemini 4 Carbon, referee report on the T3 ladder through r23,                     29 November 2026
     (review/committee-paper-2.0/carbon-review.md).



                                                     45
[39] MNFS track: floor script with all old-field charges, with and without multiple fields, 28 November 2026
     (barriers/mnfs-track/).

[40] The independent reviewer system, analytic exclusion of costs at or below 1.923 in the private-row
     model, with our audit of its certificate, 28 November 2026 (review/rb-mnfs-exclusion/, certificate
     in review/reviewer-mnfs-exclusion/).

[41] Builder   report  on   cheaper   private            screens      (lever     A),   28   November    2026
     (barriers/leverA-cheaper-screen/).

[42] Frozen leverB-lemma.tex: public rows and the conditional floor.

[43] Frozen coverage-proof.tex: coverage barriers and the sufficient condition Cσ .

[44] The independent reviewer system, What the old-field column count tests, 29 November 2026
     (review/reviewer-coverage-projection/).

[45] A. Schönhage and V. Strassen, Schnelle Multiplikation großer Zahlen, Computing 7 (1971), 281–292.

[46] Independent audit of estimate (6), 28 November 2026 (review/rb-younis-6/RESULT.md).

[47] Independent audits of the short probes and of the Cureton–Thorner premise (review/rb-probe/,
     review/rb-ct-premise/).

[48] Lean certificate for the r09 fine-grid ledger (lean-ledger/).

[49] Lean interface for the r09 reduction, phase A, with hypotheses H01–H11 (lean-step2/).

[50] grh-lean, Lean 4 proofs of RH and Dirichlet GRH, commit 72fead10. https://github.com/lsernau/
     grh-lean/tree/72fead102f66

[51] D. Cureton and J. Thorner (investigators), REPORT: A quasi-Riemann hypothesis for Dedekind zeta
     functions, Hexagon preprint hexagon:2610.00200v2, 36 pp., Theorem 1.1; retrieved 29 November 2026.

[52] DedekindZetaZeroFree,    Lean    replay             of        [51].       https://github.com/AxiomMath/
     DedekindZetaZeroFree/tree/15f9d0d31f23

[53] K. Younis, Asymptotics for smooth numbers in short intervals, arXiv:2409.05761v1 (2024).

[54] H. W. Lenstra, Jr., Factoring integers with elliptic curves, Ann. of Math. 126 (1987), 649–673.

[55] H. W. Lenstra, Jr. and C. Pomerance, A rigorous time bound for factoring integers, J. Amer. Math.
     Soc. 5 (1992), 483–516.

[56] J. P. Buhler, H. W. Lenstra, Jr. and C. Pomerance, Factoring integers with the number field sieve, in
     Lecture Notes in Math. 1554, Springer, 1993, 50–94.

[57] D. Coppersmith, Modifications to the number field sieve, J. Cryptology 6 (1993), 169–180.

[58] Jonathan Lee and Ramarathnam Venkatesan, Rigorous analysis of a randomised number field sieve, J.
     Number Theory 187 (2018), 92–159. https://arxiv.org/abs/1805.08873

[59] Aude Le Gluher, Pierre-Jean Spaenlehauer and Emmanuel Thomé, Refined analysis of the asymptotic
     complexity of the number field sieve. https://arxiv.org/abs/2007.02730

[60] J. C. Lagarias and A. M. Odlyzko, Effective versions of the Chebotarev density theorem, in Algebraic
     Number Fields, Academic Press, 1977, 409–464.

[61] E. R. Canfield, P. Erdős and C. Pomerance, On a problem of Oppenheim concerning “factorisatio
     numerorum”, J. Number Theory 17 (1983), 1–28.


                                                    46
[62] D. H. Wiedemann, Solving sparse linear equations over finite fields, IEEE Trans. Inform. Theory 32
     (1986), 54–62.

[63] J. Brox, unconditional LN [1/3, 14.1] argument, 27 November 2026. https://github.com/JoseBrox/
     Factoring_after_Google/commit/c5ab29908929

[64] Cogentic, randomized integer factorization manuscript. https://github.com/google-research/
     google-research/blob/4a7bc8ab0bc7/cogentic_research_papers/integer_factorization/
     paper.pdf




                                                  47
  Input                              Source                      Where used

  RH and Dirichlet GRH               [50] (Lean)                 throughout via [1]; (6); L(1, χ) bound
  Relation counts, concentra-        [1], corrected              every descent level; good-prime supply
  tion, incidence transfer (G.2–
  G.55)
  Genus-two test H.3, field law      [1]                         public recognition; marked-point count (r09)
  H.1, G.20
  Private root fibre E.5; certifi-   [1], [2]                    final gcd; probes; recursion
  cates H.6–H.32
  Uniform zero-free strip 31/32      [51]                        short probes (r05 on)
  Effective         Chebotarev,      [60]                        probe supply
  Thm. 1.3
  Smooth numbers in short in-        [53]                        long-window step of (6)
  tervals
  Estimate (6): smooth orders        new (r08)                   private ECM (r08 on), public top (r09 on)
                √
  in (p + 2, p + p/2) for almost
  all p
  Exceptional reciprocal sum         new (r09)                   public top ECM
  (8)
  Curve count per trace, ECM         [54], Deuring               private and public ECM
  split
  Quantified diagonal 5/µ            new (r06)                   terminal mean
  Staged admissions, divisor         [4, 5]                      arrival counts, all rounds
  cover
  Rational-prime transfer be-        new (r11–r14)               later rounds only
  tween fields
  Small-divisor race (bounded        new (r16), on [1, 4]        r16 on
  H.3 split)
  Same-field bad-mass recur-         new (r18)                   r18 on; audit [25], SOUND
  rence, ν ≤ 119
  Local root-modulus guard           new (r19), changes H.1      r19 (right witness) to r44; audit [26], SAFE
  (29)
  Size-gated recursive residual      new (r21), on [1, §5.1]     r21 on
  call
  Recovery branch, sequential        new (r41–r44)               r41 on; audits [14]
  coordinates, rectangular lat-
  tice, two timers
  Multitape fast multiplication      [45]                        probe arithmetic (r04)

Table 2: Load-bearing inputs. “New” means proved in the supplements of this work and reviewed
by AI only.




                                                            48
