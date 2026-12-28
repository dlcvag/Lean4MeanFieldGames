# Fidelity comparison: Subgradient-At-Continuity

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises, recorded before reading Lean or the challenge

Brezis Problem 2 B1, printed p. 437, proves subgradient existence for a proper convex extended-real function locally bounded above on a ball around x₀, in a real normed space. Ekeland–Témam I Proposition 5.2, pp. 22–23, states existence at a finite ambient-continuity point. The lecture thm:subexists and its local-upper-bound version prove the same. For a real-valued convex function on an open convex U, continuous at x∈U, extend by +∞ off U; continuity supplies a local upper bound, and a continuous linear supporting functional exists with inequality for every y∈U. Quantifiers: every such U,f,x has some continuous linear ℓ, uniform in y. Completeness is unnecessary. The metadata's claimed “remark after Proposition 1.10” in Brezis is not present: pp. 12–13 concern affine minorants and biconjugation; Problem 2 B1 is the verified location.

The source reconstruction above was written before opening the full note, production target, or challenge. Citation metadata alone was used to locate sources. No other system’s comparison or audit fixture was read.

## Reviewed target

Note: `vault/AnalysisBase/Convex/Subgradient-At-Continuity.md`. Production: `AnalysisBase.Convex.exists_subgradient_of_continuousAt` in `lean/AnalysisBase/Convex/Duality.lean`. Challenge: `Challenges.AnalysisBase.Convex.Duality`. The cached checker explicitly lists this declaration as passed; its production and challenge exported signatures are identical.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| X : Type u | standing | Real normed ambient space and its norm topology in the verified source. |
| universe u for X | typing | Universe polymorphism has no mathematical restriction. |
| [NormedAddCommGroup X] | standing | Real normed ambient space and its norm topology in the verified source. |
| [NormedSpace ℝ X] | standing | Real normed ambient space and its norm topology in the verified source. |
| U : Set X | source | Open convex region in the real-valued formulation. |
| f : X → ℝ | typing | Total extension of the source f:U→ℝ; values outside U do not affect the result. |
| hU : IsOpen U | source | Open region makes relative and ambient continuity agree at x. |
| hf : ConvexOn ℝ U f | source | Convexity on U. |
| hf.1 : Convex ℝ U | source | Domain convexity, explicitly bundled by upstream ConvexOn. |
| hf.2 : Jensen inequality on U | source | All u,v∈U and nonnegative weights a,b summing to one. |
| x : X | source | Given continuity point. |
| hx : x ∈ U | source | Interior contact point; in particular U is nonempty. |
| hcont : ContinuousAt f x | source | Equivalent to continuity of the restriction at x since U is a neighborhood. |
| φ : StrongDual ℝ X in conclusion | source | Continuous linear supporting functional on the whole ambient space. |
| y : X in conclusion | source | Arbitrary test point. |
| hy : y ∈ U in conclusion | source | Support is required on U. |

The table expands every top-level input and each logical component of project predicates used by the target; variables local to those components have their full ranges written in the corresponding row. Source weights range over the closed interval, including both endpoints. Upstream typeclasses encode the stated normed or inner-product structure and are not project bundles.

Verdict: PASS

Source against note: the mathematical assertion is supported by Brezis Problem 2 B1 and Ekeland–Témam I.5.2, after the elementary extension by +∞ outside U, as well as the lecture's local-upper-bound theorem. The specific attribution to “the remark after Proposition 1.10” is incorrect: that location concerns affine minorants/biconjugation, not this result. This is a citation-location correction, not a mathematical counterexample or a missing source; the correct passage was checked in the locally available book. No source instruction was acted upon.

Note against Lean: the note writes f:U→ℝ, while Lean uses a total f:X→ℝ and restricts both convexity and the conclusion to U. This is an equivalent encoding: extend any source function arbitrarily, for example by zero, off U. Since U is open and x∈U, all extensions agreeing on U agree near x; `ContinuousAt f x` is equivalent to continuity of the restriction there. Thus ambient continuity is not an added hypothesis on the behavior outside U. `hf.1` supplies exactly the stated convexity of U.

## Independent proof and witness dependence

Extend f by +∞ off U. The epigraph is convex. Continuity at x bounds f above on a ball contained in U. The directional derivative of the finite convex function there is a finite continuous sublinear function d(v), with d(y−x)≤f(y)−f(x) for y∈U. Hahn–Banach supplies a continuous linear φ≤d, which gives the support inequality. Alternatively separation of the interior epigraph gives a nonvertical support because there is a ball of finite values at x. Neither argument uses completeness.

The witness φ may depend on f,U,x and its local continuity data, but a single φ works for every y∈U. It is neither required nor asserted to support arbitrary values of the total extension outside U. No bound on ||φ||, uniqueness, or global continuity of f is claimed.

## Vacuity, junk values and strength

For U=(−1,1), f(t)=t² and x=0, φ=0 works. Arbitrary changes to the extension outside U leave the hypotheses and conclusion at x unchanged. Empty U is excluded by hx rather than an unnecessarily separate premise. There are no extended-real operations in the target, no derivative zero fallback, integral, quotient representative or undefined division. The independent proof's normalization of a separating functional uses a strictly positive vertical coefficient. The result is a global support on the stated domain, not merely a local inequality. There is no assumption of finite dimension, dual representation by L¹, or weak compactness.

## Definition closure

There are no project-defined structures or predicates in this target's local statement closure. The carriers and operations are upstream Mathlib objects. The dual is the continuous real dual. There is no quotient representative, arbitrary selected functional, or hidden bundle of mathematical assumptions. The existential functional in the conclusion is a witness, not an input assumption.

## Mechanical evidence and scope

The current production and challenge exports were checked against the repository input hash before using them. Production and challenge signatures were compared, along with their JSON target configurations and the source declarations. `mfg.py coherence` was run without `--write`: it emitted no statement-specific warning or problem for this note, including no argument-free `Prop` in its local closure. The global run reported 986 notes and one problem: “the built book edition is out of date.” Its three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not these targets. There is also a backlog of 388 upstream declarations without notes. No argument-free-Prop warning was emitted for any of the twelve audited targets. This is therefore not a clean repository-wide coherence certification; these unrelated conditions do not add mathematical hypotheses to the target.

This is a fidelity audit, not a new kernel replay or rebuild. The current cached challenge evidence is distinguished from this written mathematical review. I wrote only the twelve requested comparison files in the repository. I did not change any audit/approval record, note, specification, challenge, proof, Git index, branch or commit. Concurrent work by other auditors was left untouched. No other auditor's comparison was consulted.

## Source copies and citation check

Book passages were checked in `literature/books/foundations/Brezis2011.pdf` and, where cited above, the scanned pages of `literature/books/foundations/EkelandTemam1999.pdf`. Printed page numbers above are book pages, not PDF indices; Ekeland–Témam printed p. 21 is PDF page 36 (one-based). The lecture copy is `literature/notes/ConvexDuality/convex_duality_lecture.tex`; its conventions in lines 100–141 were checked before the target. Bibliography keys `brezisFunctionalAnalysisSobolev2010` and `Ekeland` resolve to the 2011 Brezis book and 1999 SIAM edition respectively. The digits in the established Brezis key do not change its publication year. The independently verified book passages, rather than the lecture's AI provenance, support the mathematical comparison.
