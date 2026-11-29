# Committee round on the T3 paper (release 2.0): edits applied

The committee read the consolidated paper on 29 November 2026. The package also held Carbon's referee report ([carbon-review.md](carbon-review.md)) and the reviewer system's note on the old-field column count ([reviewer-coverage-projection](../reviewer-coverage-projection/RESULT.md)). The question is in [BRIEF.md](BRIEF.md).

All three seats answered FIX FIRST and asked for wording edits only. No seat asked to change a coefficient or a status. [Astra](r1/astra.md) · [Carbon](r1/carbon.md) · [Fable](r1/fable.md)

The package sent to the seats replaced the author's name with "the author". Carbon's verdict asks whether these strings are placeholders. They are an artifact of the package. The released paper carries the real names.

## Edits made in `paper-t3/paper.tex`

| Requested by | Edit |
|---|---|
| Astra | The title now ends "conditional on stated premises". |
| Astra, Fable | The first r08 vote count and the "lower rungs" paragraph now add "(one seat conditions on (6))". |
| Astra | "The new ingredients" now reads "The ingredients new to this descent". The subsection title is "What is new in this descent". |
| Fable | Carbon is a committee seat. Each mention of Carbon's referee run now says that the run is not independent of the committee (Sections 1.4, 1.5, Known risks, Verification record, and the bibliography entry). |
| Astra | r04: the claimed inverse-denominator bit length is deleted. The text now states that each Lagrange denominator for nodes \(0,\dots,m\) divides \(m!\). The Schönhage–Strassen repair stays. |
| Astra | r08, elliptic splits: "models with \(p+1-h\) points" now reads "models of trace \(p+1-h\) and order \(h\)". The probability count now multiplies by the \(h-1\) affine points of each model before it divides by \(p^3\). |
| Astra | Barriers: "some rows must need no private screen" is now scoped to "the charges analyzed above". |
| Astra | Conditional section: "has about \(L[.84432]\) base-ideal columns" now reads "uses cutoff \(L[.84432]\)". The r23 record bound now holds "with probability \(1-o(1)\)". |
| Astra | Citations: Jonathan Lee and Ramarathnam Venkatesan (J. Number Theory 187, 2018), and Aude Le Gluher, Pierre-Jean Spaenlehauer and Emmanuel Thomé. |

Carbon's note on the r19 status line is handled in the r19 section, which states that only the right witness uses guard (29). The status line in `constants.tex` says the same for r19.

This folder holds round 1 and the edits made in response. It holds no second committee round on the edited text.

## Later staging edits (not reviewed by the committee)

After round 1 the release staging made two more kinds of edit.

- **Disclosure.** The paper said "two red-team seats" found no fatal error. It now says that four seats read r03–r14 and that the Carbon seat rated estimate (6) FATAL. It names the reviews that recompute the bound in (6) as written. It also says that the committee accepted (6) in the r08 round, with one seat conditional. The edits are in the abstract, Sections 1.5, 8.1, 14, 27 (item 1) and 28, and in the r14 status of Table 1.
- **Citations.** Each "release review files" entry in the bibliography now names its folder in this release.
