# Fidelity comparison: Subgradient-Upper-Bound

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises, recorded before reading Lean or the challenge

Brezis Problem 2 B1, printed p. 437: on a real normed space, a proper convex extended-real φ with φ≤M on a positive-radius closed ball about x₀ has ∂φ(x₀) nonempty. Shrinking an open ball gives the same hypothesis. The lecture thm:subexists explicitly gives the more general local-upper-bound version, without lower semicontinuity or completeness (see its preceding remark). Quantifiers: for every proper convex H and x, existence of some r>0 and real M bounding H at every point of B(x,r) gives some continuous linear ℓ supporting H at x for all y. There is no global upper bound and no assumption that the perturbation/value function is closed. The supporting functional may depend on H,x and the local bound.

The source reconstruction above was written before opening the full note, production target, or challenge. Citation metadata alone was used to locate sources. No other system’s comparison or audit fixture was read.

## Reviewed target

Note: `vault/AnalysisBase/Convex/Subgradient-Upper-Bound.md`. Production: `AnalysisBase.Convex.subdifferential_nonempty_of_upper_bound` in `lean/AnalysisBase/Convex/Subgradients.lean`. Challenge: `Challenges.AnalysisBase.Convex.Subgradients`. The cached checker explicitly lists this declaration as passed; its production and challenge exported signatures are identical.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| E : Type u | standing | Real normed ambient space and its norm topology in the verified source. |
| universe u for E | typing | Universe polymorphism has no mathematical restriction. |
| [NormedAddCommGroup E] | standing | Real normed ambient space and its norm topology in the verified source. |
| [NormedSpace ℝ E] | standing | Real normed ambient space and its norm topology in the verified source. |
| f : E → EReal | source | Extended-real function; properness below excludes −∞. |
| hf : IsProper f | source | Proper function in the source. |
| hf.1 : ∀ t, f t ≠ ⊥ | standing | Source convention excludes −∞ at every point t. |
| hf.2 : ∃ t, f t ≠ ⊤ | source | At least one finite value; combined with hf.1 this is genuinely real. |
| hc : ConvexOn ℝ (dom f) (f ·).toReal | source | Convexity on the finite domain, including its convexity. |
| hc.1 : Convex ℝ (dom f) | source | Every convex combination of domain points remains finite. |
| hc.2 : Jensen inequality on dom f | source | For each domain point u, each domain point v, each a≥0 and each b≥0 with a+b=1, the usual convex inequality. Endpoints are included. |
| x : E | source | Center of local boundedness. |
| r : ℝ | source | Specified neighborhood radius. |
| M : ℝ | source | Finite upper bound; no sign condition is required. |
| hr : 0 < r | source | Nonempty neighborhood of the contact point. |
| hb : ∀ y∈Metric.ball x r, f y ≤ ↑M | source | Local upper bound in extended-real order. |
| y : E in hb | source | Every point of the ball is tested. |
| hy : y ∈ Metric.ball x r in hb | source | Open-ball membership; equivalent to the source neighborhood condition by shrinking. |
| p witnessing subdifferential nonemptiness | source | Continuous support at x, not assumed in the data. |
| output p contact value f(x) ≠ ⊥ | source | Finite contact value in Ekeland–Témam I (5.2). |
| output p contact value f(x) ≠ ⊤ | source | Finite contact value in the same definition. |
| output p global inequality, ∀ t | source | For every test point t, f(x) + (p)(t−(x)) ≤ f(t); the slope is the indicated subdifferential member. |

The table expands every top-level input and each logical component of project predicates used by the target; variables local to those components have their full ranges written in the corresponding row. Source weights range over the closed interval, including both endpoints. Upstream typeclasses encode the stated normed or inner-product structure and are not project bundles.

Verdict: PASS

Source against note: the lecture explicitly states this local-upper-bound version without completeness or lower semicontinuity. Brezis Problem 2 B1, p. 437, verifies it independently with a closed ball; an open ball of radius r contains the closed ball of radius r/2, and a closed-ball bound implies the open-ball bound at that radius. Thus no endpoint or substantive restriction is introduced by `Metric.ball`. The book's chapter citation is imprecise but the result is present in the local copy at the location reconstructed above.

Note against Lean: the prose's “bounded above on a neighborhood” is represented by arbitrary real M and positive r with the quantified bound hb. No lower bound, positivity of M, lower semicontinuity or completeness has been added. Properness excludes −∞ and hb excludes +∞ throughout the ball, hence at x. The conclusion is the full nonempty subdifferential on the continuous dual.

## Independent proof and witness dependence

Reflection about x gives f(y)≥2f(x)−M on the ball, since 2x−y is in the ball and convexity applies to their midpoint. Convex secant estimates now give a Lipschitz bound on a smaller ball. Directional difference quotients at x are monotone and bounded, so their limits form a finite continuous sublinear function d(v). Hahn–Banach gives continuous linear p≤d. Along each segment from x to a finite-domain y, d(y−x)≤f(y)−f(x); for other y the right side is +∞. Thus p globally supports f. Neither completeness nor lower semicontinuity is used.

The witness can depend on f,x,r,M; the source imposes no sharper dependence or prescribed norm. The inequality is uniform over all y after the witness is chosen. No minimizer or support witness is supplied in hb.

## Vacuity, junk values and strength

Take f(t)=t², x=0,r=1,M=1 and p=0. A negative bound is also legitimate, e.g. f≡−2 with M=−1, so M is correctly unrestricted. Without hr, an empty radius-zero ball would give a vacuous bound even at a point outside dom f; the actual positive-radius premise excludes that failure. All toReal conversions concern finite values secured by hf and hb. Infinite values elsewhere only make the global support inequality automatic. No integral, derivative default, arbitrary minimizer or quotient representative occurs. This is the complete local-bound support result, and does not presuppose global closedness of a perturbation function. The compact-support, L∞-dual, vector-target and L¹ weak-subsequence traps are absent.

## Definition closure

The only project definitions in the statement closure are `IsProper` and `subdifferential` from `lean/AnalysisBase/Spec/Convex/Basic.lean` (or only `IsProper` where no subdifferential occurs). These are predicates, not structures with additional concealed fields. Their logical components are expanded in the table.

Definition-body assessment: PASS. `IsProper` is exactly “never −∞ and finite somewhere”; membership of `subdifferential f x` is exactly “f(x) is finite and f(x)+p(y−x)≤f(y) for every y.” Carrier/type assessment: PASS, functions take values in `EReal` and supporting slopes are continuous real linear functionals, `StrongDual ℝ E`. Representative independence: PASS, these are actual functions and points, with no quotient representatives. Characterization: PASS, these are iff definitions, not merely necessary conditions. Arbitrary-choice assessment: PASS, neither definition selects a slope, uses `Classical.choose`, or inserts a fallback value.

`ConvexOn` was unfolded: it includes convexity of the domain and the Jensen inequality for nonnegative weights summing to one. With properness, every domain value is a finite real, so `toReal` faithfully represents it. Infinite values outside that domain are never used in its Jensen inequality. A `StrongDual` is the continuous dual, with its operator norm; it is not a claim that an L∞ dual consists of L¹ functions.

## Mechanical evidence and scope

The current production and challenge exports were checked against the repository input hash before using them. Production and challenge signatures were compared, along with their JSON target configurations and the source declarations. `mfg.py coherence` was run without `--write`: it emitted no statement-specific warning or problem for this note, including no argument-free `Prop` in its local closure. The global run reported 986 notes and one problem: “the built book edition is out of date.” Its three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not these targets. There is also a backlog of 388 upstream declarations without notes. No argument-free-Prop warning was emitted for any of the twelve audited targets. This is therefore not a clean repository-wide coherence certification; these unrelated conditions do not add mathematical hypotheses to the target.

This is a fidelity audit, not a new kernel replay or rebuild. The current cached challenge evidence is distinguished from this written mathematical review. I wrote only the twelve requested comparison files in the repository. I did not change any audit/approval record, note, specification, challenge, proof, Git index, branch or commit. Concurrent work by other auditors was left untouched. No other auditor's comparison was consulted.

## Source copies and citation check

Book passages were checked in `literature/books/foundations/Brezis2011.pdf` and, where cited above, the scanned pages of `literature/books/foundations/EkelandTemam1999.pdf`. Printed page numbers above are book pages, not PDF indices; Ekeland–Témam printed p. 21 is PDF page 36 (one-based). The lecture copy is `literature/notes/ConvexDuality/convex_duality_lecture.tex`; its conventions in lines 100–141 were checked before the target. Bibliography keys `brezisFunctionalAnalysisSobolev2010` and `Ekeland` resolve to the 2011 Brezis book and 1999 SIAM edition respectively. The digits in the established Brezis key do not change its publication year. The independently verified book passages, rather than the lecture's AI provenance, support the mathematical comparison.
