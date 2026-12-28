# Fidelity comparison: Subdifferential-Monotone

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises, recorded before reading Lean or the challenge

Brezis Problem 2 A2, printed pp. 436–437: a real normed space E, proper convex φ:E→(−∞,+∞], x₁,x₂ in the subdifferential domain, and fᵢ∈∂φ(xᵢ) imply (f₁−f₂)(x₁−x₂)≥0. Ekeland–Témam I (5.2), printed p. 21, gives the supporting inequality with finite contact value for arbitrary extended-real functions. The lecture prop:sub-basic explicitly observes that monotonicity uses only the two defining global inequalities and does not require convexity. Quantification is over every pair of points and every pair of their subgradients; no existence at all points is asserted. There is no completeness or reflexivity requirement and no chosen witness.

The source reconstruction above was written before opening the full note, production target, or challenge. Citation metadata alone was used to locate sources. No other system’s comparison or audit fixture was read.

## Reviewed target

Note: `vault/AnalysisBase/Convex/Subdifferential-Monotone.md`. Production: `AnalysisBase.Convex.subdifferential_monotone` in `lean/AnalysisBase/Convex/Conjugate.lean`. Challenge: `Challenges.AnalysisBase.Convex.Conjugate`. The cached checker explicitly lists this declaration as passed; its production and challenge exported signatures are identical.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| E : Type u | standing | Real normed ambient space and its norm topology in the verified source. |
| universe u for E | typing | Universe polymorphism has no mathematical restriction. |
| [NormedAddCommGroup E] | standing | Real normed ambient space and its norm topology in the verified source. |
| [NormedSpace ℝ E] | standing | Real normed ambient space and its norm topology in the verified source. |
| f : E → EReal | source | Arbitrary extended-real function in the global-support formulation. |
| x : E | source | First contact point. |
| y : E | source | Second contact point. |
| p : StrongDual ℝ E | source | First subgradient. |
| q : StrongDual ℝ E | source | Second subgradient. |
| hp : p ∈ subdifferential f x | source | First global support hypothesis. |
| hq : q ∈ subdifferential f y | source | Second global support hypothesis. |
| hp contact value f(x) ≠ ⊥ | source | Finite contact value in Ekeland–Témam I (5.2). |
| hp contact value f(x) ≠ ⊤ | source | Finite contact value in the same definition. |
| hp global inequality, ∀ t | source | For every test point t, f(x) + (p)(t−(x)) ≤ f(t); the slope is the indicated subdifferential member. |
| hq contact value f(y) ≠ ⊥ | source | Finite contact value in Ekeland–Témam I (5.2). |
| hq contact value f(y) ≠ ⊤ | source | Finite contact value in the same definition. |
| hq global inequality, ∀ t | source | For every test point t, f(y) + (q)(t−(y)) ≤ f(t); the slope is the indicated subdifferential member. |

The table expands every top-level input and each logical component of project predicates used by the target; variables local to those components have their full ranges written in the corresponding row. Source weights range over the closed interval, including both endpoints. Upstream typeclasses encode the stated normed or inner-product structure and are not project bundles.

Verdict: PASS

Source against note: Brezis gives the convex case, and the lecture prop:sub-basic expressly observes that convexity is not needed. The note accurately uses that stronger global-support version; Ekeland–Témam's (5.2) defines support for arbitrary extended-real functions. Neither properness nor lower semicontinuity is silently required as a separate hypothesis. In particular no arbitrary derivative selection is being assumed monotone.

Note against Lean: arbitrary x,y and arbitrary p,q satisfying the two support predicates imply `(p−q)(x−y)≥0` with the correct sign. Unfolding hp and hq exposes all six logical components in the table, including both finiteness guards at each point. No hypothesis is hidden in a project bundle. Convexity and completeness truly are absent.

## Independent proof and dependencies

The two finite contact values satisfy f(y)≥f(x)+p(y−x) and f(x)≥f(y)+q(x−y). Add in ℝ and cancel to obtain 0≥p(y−x)+q(x−y)=−(p−q)(x−y). Finiteness at both points legitimizes cancellation. There is no output constant or existential witness; the inequality is universal in the given pair.

## Vacuity, junk values and strength

For f(t)=t² take p(v)=2xv and q(v)=2yv; the conclusion is 2(x−y)²≥0. A nonconvex test is f(t)=t²(t−1)²: zero is a global subgradient at both 0 and 1, and the conclusion holds even though f is not convex. If f takes −∞ anywhere, it cannot admit any finite-contact global subgradient; that legitimate empty relation does not make the theorem globally vacuous, as these examples show. Cancellation never uses EReal values at infinity or their `toReal` defaults. No `fderiv`, integral, inverse, quotient, or selected witness appears. The target is the actual monotonicity statement, not existence or maximal monotonicity (neither is claimed). No compact-support, L∞-dual, vector-target or L¹ weak-compactness trap applies.

## Definition closure

The only project definition in this statement closure is `subdifferential` from `lean/AnalysisBase/Spec/Convex/Basic.lean`; `IsProper` is not an assumption. It is a predicate, not a structure with additional concealed fields. Its logical components are expanded in the table.

Definition-body assessment: PASS. Membership of `subdifferential f x` is exactly “f(x) is finite and f(x)+p(y−x)≤f(y) for every y.” Carrier/type assessment: PASS, functions take values in `EReal` and supporting slopes are continuous real linear functionals, `StrongDual ℝ E`. Representative independence: PASS, these are actual functions and points, with no quotient representatives. Characterization: PASS, this is an iff definition, not merely a necessary condition. Arbitrary-choice assessment: PASS, the definition does not select a slope, use `Classical.choose`, or insert a fallback value.

This target assumes no `ConvexOn` predicate. Its supporting inequalities involve real contact values and real continuous linear evaluations, so extended-real cancellation reduces to ordinary real arithmetic. `StrongDual` is the continuous dual, not an identification of an L∞ dual with L¹.

## Mechanical evidence and scope

The current production and challenge exports were checked against the repository input hash before using them. Production and challenge signatures were compared, along with their JSON target configurations and the source declarations. `mfg.py coherence` was run without `--write`: it emitted no statement-specific warning or problem for this note, including no argument-free `Prop` in its local closure. The global run reported 986 notes and one problem: “the built book edition is out of date.” Its three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not these targets. There is also a backlog of 388 upstream declarations without notes. No argument-free-Prop warning was emitted for any of the twelve audited targets. This is therefore not a clean repository-wide coherence certification; these unrelated conditions do not add mathematical hypotheses to the target.

This is a fidelity audit, not a new kernel replay or rebuild. The current cached challenge evidence is distinguished from this written mathematical review. I wrote only the twelve requested comparison files in the repository. I did not change any audit/approval record, note, specification, challenge, proof, Git index, branch or commit. Concurrent work by other auditors was left untouched. No other auditor's comparison was consulted.

## Source copies and citation check

Book passages were checked in `literature/books/foundations/Brezis2011.pdf` and, where cited above, the scanned pages of `literature/books/foundations/EkelandTemam1999.pdf`. Printed page numbers above are book pages, not PDF indices; Ekeland–Témam printed p. 21 is PDF page 36 (one-based). The lecture copy is `literature/notes/ConvexDuality/convex_duality_lecture.tex`; its conventions in lines 100–141 were checked before the target. Bibliography keys `brezisFunctionalAnalysisSobolev2010` and `Ekeland` resolve to the 2011 Brezis book and 1999 SIAM edition respectively. The digits in the established Brezis key do not change its publication year. The independently verified book passages, rather than the lecture's AI provenance, support the mathematical comparison.
