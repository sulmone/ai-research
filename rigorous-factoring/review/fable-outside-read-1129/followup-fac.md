REVIEWER RULES: you are a reviewer only. Your only output is your answer.

Follow-up to your referee report above. The authors revised the paper after your report and two committee rounds. Changes relevant to your findings:
- Finding 2 (S1 strip "implausibly strong"): S1 now states what the Lean replay of the formal proof showed, including that Lean compared the formal statement with the paper's statement (for each number field F, zeta_F continues and is nonzero for Re s > 31/32, s != 1). The replay used only the standard axioms and rejected a planted false variant. S1 is a supporting theorem, not a premise.
- Finding 5 (theorem silently requires (6) and the multitape refinement): Section 1.1 "Status of this work" now opens by saying Theorem 1 also rests on estimate (6), a new paper proof checked only by AI systems, and on a paper-level refinement to the multitape model.
- The abstract's barrier sentence is narrowed: the private-row exclusion is stated within its certified model, and its coverage of rounds r41–r44 is marked unchecked.
- Your report is now included in the release's review folder, with a note that you are also a committee seat and saw only the anonymised paper.
- New title/subtitle: three premises (RH, Dirichlet GRH, the corrected KeyBreak estimates).
The revised pages 1–13 (title, abstract, status, premises) follow.
Questions, under 300 words: (1) Do these changes adequately address your findings 2 and 5, and is the S1 wording accurate? (2) Is there anything in these pages that should still block publication of an openly labelled, AI-produced, unrefereed preprint? (3) Verdict: OK-TO-PUBLISH or BLOCK (with exact reasons).

===== REVISED PAGES 1-13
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
  5.3 The algorithm on one page . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .         12
  5.4 The cost rows . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .     13

6 Proof, part I: rounds 03–04                                                                           13
  6.1 What the common-cutoff ledger can certify . . . . . . . . . . . . . . . . . . . . . . .           13
  6.2 Finite schedules and the excess-contracting cutoff . . . . . . . . . . . . . . . . . . . .        13
  6.3 Uniform densities on the new levels . . . . . . . . . . . . . . . . . . . . . . . . . . . .       13
  6.4 Admission, Jacobi signs and the 7/3 ledger . . . . . . . . . . . . . . . . . . . . . . .          14
  6.5 Faster arithmetic in probe proposals (round 04) . . . . . . . . . . . . . . . . . . . . .         14
  6.6 The Jacobi-ledger floor . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .     14

7 Proof, part II: rounds 05–07                                                                          15
  7.1 One descent cutoff per private band (round 05) . . . . . . . . . . . . . . . . . . . . .          15
  7.2 Short probes . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .      15
  7.3 Sharp infimum with band-dependent cutoffs . . . . . . . . . . . . . . . . . . . . . . .           15
  7.4 A smaller terminal mean (round 06) . . . . . . . . . . . . . . . . . . . . . . . . . . .          15
  7.5 Infimum with the revised mean condition . . . . . . . . . . . . . . . . . . . . . . . .           16
  7.6 The optimal finite private grid (round 07) . . . . . . . . . . . . . . . . . . . . . . . .        16

8 Proof, part III: the elliptic private screen (round 08)                                               16
  8.1 Estimate (6) . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .    16
  8.2 Elliptic splits . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .   17
  8.3 Price and confidence . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .      18
  8.4 Supply and stopping . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .       18
  8.5 The r08 ledger . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .      18

9 Elliptic screening at the public top and a sparse kernel (round 09)                                   19

10 Round 10: the Gaussian scale at a change of level                                                    19

11 Round 11: cancelling the old ideal and transferring a rational prime                                 20

12 Round 12: a finite chain of rational corrections                                                     20

13 Round 13: the exact infimum of the correction chain                                                  21

14 Round 14: one same-field ideal step                                                                  21

15 Round 15: the floor of the same-field family                                                         22

16 Round 16: five successive bridges and a small-divisor race                                           23

17 Round 17: the exact floor of successive bridges                                                      23

18 Round 18: one rational entry with a same-field ideal descent                                         24

19 Round 19: the exact one-bank floor with local root moduli                                            25


                                                    2
20 Round 20: a 119-level witness at the one-bank floor                                                  26

21 Round 21: a size gate before a recursive residual call                                               26

22 Round 22: the fixed Hybrid R witness                                                                 27

23 Round 23: ordinary records in the original private field                                             28

24 Rounds 41–44: timed residual calls below 1.94571                                                     28
   24.1 Round 41: a priced recovery branch . . . . . . . . . . . . . . . . . . . . . . . . . . .        28
   24.2 Round 42: finish one coordinate before the other . . . . . . . . . . . . . . . . . . . .        29
   24.3 Round 43: a rectangular private lattice search . . . . . . . . . . . . . . . . . . . . . .      30
   24.4 Round 44: a shared base and two residual timers . . . . . . . . . . . . . . . . . . . .         30
   24.5 Review of rounds 41–44 . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .      31

25 Limits and barriers                                                                                  32
   25.1 The terminal-step barrier . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .     32
   25.2 Other model floors . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .    32
   25.3 No comparison claim with GNFS . . . . . . . . . . . . . . . . . . . . . . . . . . . . .         32
   25.4 Crossover and effectivity . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .   33

26 Limits of this design                                                                                33

27 The conditional route below 1.923: hypothesis refuted                                                34

28 Known risks                                                                                          36

29 Verification record                                                                                  37

Acknowledgements and credit                                                                             38


1     Introduction
1.1   Status of this work
Theorem 1 also rests on estimate (6), a new paper proof checked only by AI systems, and on a
paper-level refinement to the multitape machine model; Section 28 lists both risks.

Review. Every round with a coefficient has an independent AI audit; all review is by AI systems,
as the note on page 1 says. A three-seat AI committee accepted 1.94571 (round r22) three of three
after one seat withdrew its dispute about the rounds below 1.998, and then accepted 1.9431417
(round r44) three of three, both on 29 November 2026. The Fable seat’s internal panels split 2–1;
the dissenting panel’s condition, an independent recompute of the r44 margins in a fresh arithmetic
stack, was then met (rb-r44-recompute: R44-CONFIRMED) [18]. A four-seat red team read the
rounds down to 1.998. Three seats found no fatal error. The fourth seat rated estimate (6) fatal;
other reviews recompute the bound in (6) as written, and the committee accepted (6), one seat
conditionally (Section 8).




                                                    3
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
LN [1/2, 1 + o(1)] for factoring with a class-group algorithm [53]. For three decades this was the
best rigorous exponent for general inputs.

Heuristic L[1/3]. The number field sieve (NFS) has the heuristic running time LN [1/3, C], with
C = (64/9)1/3 = 1.92299942707 . . . [54]; this constant is heuristic, not proved; Coppersmith’s
variant has heuristic constant about 1.902 [55]. Lee and Venkatesan proved that a randomized
NFS finds a square congruence in expected time LN [1/3, (64/9)1/3 ] [56]; their bound for a nontrivial
congruence depends on a conjecture. Le Gluher, Spaenlehauer and Thomé analysed the lower-order
terms of the heuristic estimate [57].

KeyBreak. In November 2026 the KeyBreak Cryptanalysis Agent posted a variant of NFS based
on a multilevel descent [1]. Assuming GRH for Dirichlet L-functions, it factors every N ≥ 2 com-
pletely, with multiplicities and termination on every
                                                  p random tape, in expected bit cost LN [1/3, 2.97]
(the largest charge before rounding is 62/25 + 76313/322500 = 2.96644 . . .). It also proves an


                                                   4
unconditional bound LN [1/3, 1013 ]. KeyBreak states that its descent builds on Kasper Nielsen’s
factoring-connection manuscripts [2], which give the weights for requests between levels, the private-
root construction, square certification and recursion on smaller inputs. The KeyBreak manuscript
has not been refereed. A three-seat AI committee of ours found its conditional bound established
after three errata (Section 3).

Unconditional L[1/3] claims. José Brox posted an unconditional fixed-input expected bound
LN [1/3, 14.1] on 27 November 2026 [61]; an AI audit of ours found the argument complete, and
it has not been peer reviewed. A Cogentic manuscript claims an unconditional expected bound
LN [1/3, 105] [62]. We have not verified that claim.

Our earlier work. The staged-screening paper [4] screens KeyBreak’s two private coordinates
through 128 prescribed prime bands and obtains LN [1/3, 2.510] under the same premises; its two-
width supplement [5] gives 1972088177/790447500 < 2.495. Two further rounds of that design (T1,
T2) reached 2.4829 and 2.4794. A floor argument showed that the staged design with its common
cutoff rule could not go much lower (Section 6.1).

1.3     Results
The main theorem is stated precisely in Section 4.

Theorem (informal). Under RH, Dirichlet GRH and the corrected KeyBreak estimates (premises
A1–A2; the proof also uses the supporting theorems S1 and S2) there is a randomized algorithm
that completely factors every N ≥ 2, halts on every random tape, and has expected multitape bit
cost LN [1/3, 1.9431417 + o(1)] for each fixed N .

   Table 1 lists the full sequence of coefficients. The headline value 1.9431417 = 19431417/107
(round r44) is the latest one that has passed both an independent AI audit and a three-seat AI
committee. The committee reached three of three at 1.94571 on 29 November 2026, after a dispute
that Section 1.6 records, and then three of three at 1.9431417 the same day (Section 24). Earlier
drafts of this paper had the headline 2.169 (r08, committee 3/3, one seat conditional on (6)) and
then 1.94571 (r22). The table labels each round. We regard these labels as part of the result.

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

Round      c (display)                  Lever                     Review status                     Proof

KB         2.9664                       multilevel     descent,   source manuscript; commit-        [KB], Thm.      1.2
                                        genus-two test            tee: established with errata      and H.9
                                                                  (G.3, G.6, H.2)
[R]        2.510                        staged private screen-    published; AI audit               [R], Thm. 1
                                        ing, 128 bands




                                                           5
Round   c (display)         Lever                        Review status                     Proof

[B]     2.4949              two top widths, 512          published; audited; commit-       [B]
                            bands                        tee 3/3
r01     2.4829              revised    slack and         committee 3/3                     supplement-
                            widths (T1)                                                    c2.4829.tex
r02     2.4794              revised joint-density        audited                           supplement-
                            floor (T2)                                                     c2.4794.tex

r03     2.3333              excess-contracting           committee 3/3                     supplement-c7 3-
                            cutoffs; Jacobi signs                                          and-913 400.tex,
                                                                                           §§1–4
r04     2.2825              fast arithmetic         in   audited;    committee 2/3         supplement-c7 3-
                            probe proposals              (GAP on operand reduc-            and-913 400.tex,
                                                         tion, repaired in r07, not        §5
                                                         re-reviewed); exposition gap
                                                         in the frozen multiplication
                                                         argument (Section 6.5)
r05     2.25318319          per-band first cutoff;       audited                           supplement-
                            short probes                                                   c2.2532.tex, §7
r06     2.2483550201        quantified   diagonal,       audited                           supplement-
                            smaller terminal mean                                          c2.24836.tex,
                                                                                           §9
r07     2.248355020065373   optimal finite private       audited                           supplement-
                            grid                                                           c2.248355.tex,
                                                                                           §11
r08     2.169               ECM private screen           committee 3/3 (one seat con-      supplement-
                            via estimate (6)             ditions on estimate (6))          c2.169.tex, §12
r09     2.1546302153        ECM at the public            audited; ledger arithmetic        supplement-
                            top; sparse kernel           checked in Lean                   c2.15463.tex,
                                                                                           §13
r10     —                   necessary top width          GAP recorded by the round         supplement-
                            (no gain)                    itself (ideal transport)          r11.tex, §14
r11     2.144178809         cancel old ideal; auxil-     audited                           supplement-
                            iary fields                                                    r11.tex, §15
r12     2.0179              30 tiers of rational cor-    audited                           supplement-
                            rections                                                       r12.tex, §16
r13     2.017895735481804   exact chain infimum;         audited                           supplement-
                            64 tiers                                                       r13.tex, §17
r14     1.998               one same-field ideal         audited; red team: three of       supplement-
                            step                         four seats no fatal error, one    r14.tex, §18
                                                         seat (Carbon) rated (6) fa-
                                                         tal, Section 8; finding on (25)
                                                         closed by the F4 audit
r15     1.996390458118006   floor of the r14 family;     audited; dispute resolved 29      supplement-
                            147 tiers                    Nov 2026                          r15.tex, §19
r16     1.96                five successive bridges;     audited; dispute resolved 29      supplement-
                            divisor race                 Nov 2026                          r16.tex, §20
r17     1.955393695276216   exact floor of succes-       audited; dispute resolved 29      supplement-
                            sive bridges                 Nov 2026                          r17.tex, §§21–22
r18     1.946435            one entry, same-field        audited; dispute resolved 29      supplement-
                            ideal cleanup                Nov 2026                          r18.tex, §23
r19     1.946427657089793   one-bank floor; local        audited; dispute resolved 29      supplement-
                            guard (29)                   Nov 2026; guard (29) checked      r19.tex, §24
                                                         (audit rb-guard29, SAFE)




                                                6
Round      c (display)                  Lever                        Review status                     Proof

r20        1.946427657089792817 . . .   119-level witness       at   audited; committee 2/3 on 28      supplement-
                                        that floor                   Nov 2026, dispute resolved 29     r20.tex, §25
                                                                     Nov 2026; guard (29) checked
                                                                     (audit rb-guard29, SAFE)
r21        1.946                        size gate; recursive         audited; dispute resolved 29      supplement-
                                        residual call                Nov 2026; guard (29) checked      r21.tex, §26
                                                                     (audit rb-guard29, SAFE)
r22        1.94571                      fixed Hybrid R witness       committee     3/3    (dispute     supplement-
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

                                                            7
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

    2.169 (r08): audited; committee 3/3, one seat conditional on (6). This was the headline of
     the earlier drafts.

    2.1546302153 to 2.017895735481804 (r09, r11–r13): audited.

    1.998 (r14): audited. Three of four red-team seats found no fatal error. The fourth seat
     (Gemini 4 Carbon) rated estimate (6) fatal; other reviews recompute the bound in (6) as
     written (Section 8). The red-team finding specific to r14, the correlation bound (25), was
     closed by a dedicated audit, and the seat that raised it agrees (Section 14).

    1.996390458118006 (r15) down to 1.946 (r21): audited; the dispute below is resolved.

    1.94571 (r22, repeated in r23): audited; committee 3/3.




                                                  8
    1.94570 (r41) down to 1.9431417 (r44): audited; committee 3/3. The Fable seat’s internal
     panels split 2–1; the dissenting panel’s condition, an independent recompute of the r44 margins
     in a fresh arithmetic stack, was then met (rb-r44-recompute: R44-CONFIRMED) [18].
     (Section 24.5).

The dispute, 28 November 2026. In the r20 committee round two seats (GPT-6.2 Astra,
Gemini 4 Carbon) found 1.946428 established. The third seat (Claude Fable 5.2) stopped at 1.998
[35]. For r15–r17 it asked for a uniformity argument across stacked banks. For r18–r20 it asked for
an audit of the propagation of bad ideal mass through ν correlated levels of one field draw (ν = 22,
40, 112 and 119), that is, of the recurrence δi ≤ DO(1) (δi+1 + D−3A/2 + e−Ω(Λ) ). The moment audit
[30] covered one cleanup only. Rounds r21–r23 call the r20 program and inherited the dispute. A
full-packet referee run of Gemini 4 Carbon judged the recurrence sound [36, (c).3], but Carbon is
the same system as one committee seat, so that run is not independent of the committee. The same
run found that nobody outside our pipeline had checked guard (29) of r19 against KeyBreak’s text.

Two audits, 29 November 2026. The audit rb-recurrence-dispute [23] rates the disputed
steps SOUND under the standing premises. It keeps the parent and its children on the same field
draw. Truncating the incoming count of each parent band before summing keeps the recurrence
linear against the actual bad-child indicator. With A = (jold + ν + 10)3 , the loss over 119 levels
is at most D358 times the local error, so the polynomial error is at most D358−3A/2 ≤ D−A . The
largest stack has 252 banks with n proposals each; the chance of an uncovered request is o(1). An
exact rational replay checks every auxiliary box of the fixed schedules. The audit rb-guard29 [24]
rates guard (29) SAFE. It reads the three places where KeyBreak uses the cube, pp. 109, 123 and
126. An internal pair query charges at most one child prime below Y2 and two parent primes below
Y1 , so Y12 Y2 bounds both the residue modulus and the inverse event probability, also at a repeated
parent. The revised guard has a margin of 0.1557442995 in units of log M , and the r19 ledger
reproduces. Round r18 (1.946435) does not use (29).

The committee, 29 November 2026. A two-round committee read both audits [25]. In round 1
all three seats accepted both audits. Fable withdrew its dissent for r15–r20 and accepted the rung
1.94643 (r20, rounded). It kept a dissent on r22–r23, which it read as dependent on the public-row
sampler and hypothesis (38). Carbon accepted the rungs through r20; it did not vote for r22–r23
because their text was not in its packet. Astra accepted 1.94571. Round 2 gave the seats the frozen
r22 text and the r22 and r23 audits. It asked whether 1.94571 uses (38), the public-row sampler
(33)/(34) or the point-order bound (31)–(32a) as an unproved input. All three seats found that it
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


                                                 9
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
costs O(s log s log log s) [43]; Section 6.5 uses it. Every factor that is polynomial in n = bit(N ) is
exp(o(Λ)), and we absorb it.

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


                                                  10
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

   We assume both statements and cite the pinned Lean project separately [48]. The running-time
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
as published. The audit rb-guard29 [24] re-checks those three places and rates the change SAFE.
[1] is unrefereed. Our committee found its conditional bound established with these errata, three
seats of three, at paper level [3]. The schedule constants were checked for arithmetic but not each
against the manuscript.

Supporting result S1 (Cureton–Thorner zero-free strip). For every number field F , ζF (s) ̸= 0
for ℜs > 31/32, s ̸= 1. The short probes of r05–r09 use it (Section 7.2).

   This is the theorem of Cureton and Thorner [49]. It is unconditional. It is an unrefereed
preprint. Our Lean replay of its formal proof ([50]) compiled all 5,510 modules offline; the stock
checker accepted 5,507, including both endpoints, and Lean’s kernel accepted the other three when
they exceeded the checker’s memory guard; both endpoints use only the standard axioms propext,
Classical.choice and Quot.sound, and a planted false variant was rejected [19]. Lean compared
the formal statement with this one: for each number field F , ζF continues and is nonzero for
ℜs > 31/32, s ̸= 1. Our audits found its use sound [45]. The audits and the committee call its use
the r09 short-probe premise. It enters only the short-probe argument.


                                                 11
Supporting result S2 (Younis). Theorem 1.3 of [51] (under RH; uniform for wθ ≤ h ≤ w,
(log w)K ≤ y ≤ 2w at fixed θ > 1/2) and its RH extension in [51, §7.1] of Lemmas 2.3–2.4.

    The supporting result S2 is a theorem under A1. We list it separately because its transfer to
half-Hasse windows, estimate (6), is new in this work and is the main risk.

Inputs from our earlier papers. Every round also uses results of our own two earlier papers:
the staged private arrival counts and divisor covers of [4] (staged private shapes, coefficient 2.510)
and of its supplement [5] (two top search widths, 2.495). Both are AI-audited, not refereed, and
published in this repository (paper/).

Classical inputs. Lenstra’s analysis of the elliptic-curve method and Deuring’s count of curves
with given trace [52]; a lower bound L(1, χ) ≫ 1/ log log |D| under Dirichlet GRH; the effec-
tive Chebotarev theorem of Lagarias and Odlyzko, Theorem 1.3, which is unconditional [58]; the
Canfield–Erdős–Pomerance estimate [59]; Wiedemann’s method [60].


4       Main results
Theorem 1. Assume RH, Dirichlet GRH and the corrected KeyBreak estimates (premises A1–A2).
The proof also uses the supporting theorems S1, which is unconditional, and S2, which follows from
A1. There is a randomized multitape Turing machine A with the following properties for every
integer N ≥ 2.

    1. On every random tape, A halts, and its output is the complete prime factorization of N with
       multiplicities.

                  bit cost of A on input N , over its random tape, is at most exp (1.9431417 +
    2. The expected
       o(1))Λ(N ) as N → ∞, where 1.9431417 = 19431417/107 .1

    The proof of Theorem 1 is the proof of round r44. Sections 6–9 give the descent of rounds
03–09, and Sections 11–24.4 give the changes up to r44. The full text is supplement-r44.tex, §49;
the supplement is cumulative. In the r44 program the rational entry and all 38 auxiliary ideal
searches tie at the coefficient, and both residual coordinates are factored by timed calls of the fixed
r42 program, which in turn calls the r22 program. The steps below 1.998 also rest on the audits
[23, 24] of Section 1.6.

Theorem 2 (fixed programs by round; claimed, status per round). For each round r03–r44 in
Table 1 that lists a coefficient, the corresponding section below and its supplement claim that, under
the same premises, a fixed program with the properties of Theorem 1(1) has expected bit cost at
most exp((c + o(1))Λ) with the c of that row. Each claim carries exactly the review status of its
row and no more. Theorem 1 is the case r44. Rounds r19 (right witness) to r44 depend on guard
(29), which the audit [24] rates SAFE.
    1
    The Fable seat’s internal panels split 2–1; the dissenting panel’s condition, an independent recompute of the
r44 margins in a fresh arithmetic stack, was then met (rb-r44-recompute: R44-CONFIRMED) [18]. Earlier rounds
give larger coefficients: 2.169 (r08, committee 3/3, one seat conditional on (6)), 2.1546302153 (r09) to 1.998 (r14),
1.996390458118006 (r15) to 1.946 (r21), 1.94571 (r22–r23, committee 3/3), and 1.94570 (r41) to 1.94315 (r43, com-
mittee 3/3). They are stated in Theorem 2 with their status. The conditional value of Section 27 is not part of any
theorem in this paper.




                                                         12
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




                                                 13
