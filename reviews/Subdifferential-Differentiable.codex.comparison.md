# Fidelity comparison: Subdifferential-Differentiable

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises, recorded before reading Lean or the challenge

Ekeland–Témam I, Proposition 5.3, printed pp. 23–24: for a convex extended-real function F on a real locally convex space, a Gâteaux derivative at u forces ∂F(u)={F′(u)}. Brezis Problem 2 A4(d), printed p. 437, asks the differentiable convex case. The lecture's “The differentiable case” after thm:subexists states the Fréchet version for a proper convex H at an interior point x of its effective domain. Standing convention: ∂H(x) consists of continuous linear functionals satisfying the global supporting inequality, and is empty outside the finite domain. Every direction is tested with both signs. The derivative is specified by the function and point, not an arbitrary selected subgradient; equality includes existence as well as uniqueness. The lecture Fréchet formulation is the source benchmark for this target.

The source reconstruction above was written before opening the full note, production target, or challenge. Citation metadata alone was used to locate sources. No other system’s comparison or audit fixture was read.

## Reviewed target

Note: `vault/AnalysisBase/Convex/Subdifferential-Differentiable.md`. Production: `AnalysisBase.Convex.subdifferential_eq_singleton_of_hasFDerivAt` in `lean/AnalysisBase/Convex/Subgradients.lean`. Challenge: `Challenges.AnalysisBase.Convex.Subgradients`. The cached checker explicitly lists this declaration as passed; its production and challenge exported signatures are identical.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| E : Type u | ruled | plan.md section 14: reusable functional analysis; independent generalization proof below. |
| universe u for E | typing | Universe polymorphism has no mathematical restriction. |
| [NormedAddCommGroup E] | ruled | plan.md section 14: reusable functional analysis; independent generalization proof below. |
| [NormedSpace ℝ E] | ruled | plan.md section 14: reusable functional analysis; independent generalization proof below. |
| f : E → EReal | source | Extended-real function; properness below excludes −∞. |
| hf : IsProper f | source | Proper function in the source. |
| hf.1 : ∀ t, f t ≠ ⊥ | standing | Source convention excludes −∞ at every point t. |
| hf.2 : ∃ t, f t ≠ ⊤ | source | At least one finite value; combined with hf.1 this is genuinely real. |
| hc : ConvexOn ℝ (dom f) (f ·).toReal | source | Convexity on the finite domain, including its convexity. |
| hc.1 : Convex ℝ (dom f) | source | Every convex combination of domain points remains finite. |
| hc.2 : Jensen inequality on dom f | source | For each domain point u, each domain point v, each a≥0 and each b≥0 with a+b=1, the usual convex inequality. Endpoints are included. |
| x : E | source | Point where differentiability is asserted. |
| hx : x ∈ interior (dom f) | source | Interior-domain assumption in the lecture Fréchet statement. |
| p : StrongDual ℝ E | source | Specified candidate derivative. |
| hd : HasFDerivAt (fun y => (f y).toReal) p x | source | Actual Fréchet differentiability, not equality to a default derivative. |
| y in the real representative | typing | An arbitrary total extension of the finite values, tested locally near x. |
| q ranging over subdifferential f x in the set equality | source | Equality quantifies over all continuous supporting functionals. |
| membership of q contact value f(x) ≠ ⊥ | source | Finite contact value in Ekeland–Témam I (5.2). |
| membership of q contact value f(x) ≠ ⊤ | source | Finite contact value in the same definition. |
| membership of q global inequality, ∀ t | source | For every test point t, f(x) + (q)(t−(x)) ≤ f(t); the slope is the indicated subdifferential member. |

The table expands every top-level input and each logical component of project predicates used by the target; variables local to those components have their full ranges written in the corresponding row. Source weights range over the closed interval, including both endpoints. Upstream typeclasses encode the stated normed or inner-product structure and are not project bundles.

Verdict: PASS

Source against note: the note explicitly states the interior-domain Fréchet version proved in the lecture. Ekeland–Témam I.5.3 is a stronger Gâteaux statement and supplies independent corroboration; this note does not claim a converse from a singleton subdifferential to Fréchet differentiability. The normed-space version, without the lecture's standing completeness, is permitted by plan.md section 14: this is continuous-dual convex functional analysis, and the direct proof below uses no completeness. The wider source in Ekeland–Témam likewise does not require completeness.

Note against Lean: the function being differentiated is explicitly the real representative, with both properness and a neighborhood inside dom f. The output is equality of sets `{p}`, not only inclusion or nonemptiness. The Statement's LaTeX should use `\{p\}` rather than `{p}` to render singleton braces; the title, prose, and formal signature clearly specify the singleton meaning.

## Independent proof and witness dependence

For finite y, convexity along the segment from x to y gives [f(x+t(y−x))−f(x)]/t≤f(y)−f(x) for t>0 small. The derivative limit yields p(y−x)≤f(y)−f(x); at infinite y the support inequality is automatic. Hence p∈∂f(x). For any q∈∂f(x), apply its inequality at x+tv for small positive t and pass to the derivative limit to obtain q(v)≤p(v). Apply the same argument to −v to get equality. Thus q=p. Only local finite values and the specified derivative enter this argument.

There is no chosen output slope: the conclusion identifies every possible subgradient with the already supplied p, which is uniquely determined by f near x. There is no uniform norm estimate or extra constant.

## Vacuity, junk values and strength

Take f(t)=t² on ℝ, x=0, p=0: all assumptions hold. The interior guard is essential to the chosen `toReal` encoding: for the indicator of {0}, f.toReal is identically zero, and has derivative zero at 0, while ∂f(0) is the entire continuous dual. The theorem excludes this counterexample because 0 is not an interior-domain point. Properness rules out bottom, and hx rules out top throughout a neighborhood, so the totalized zero at infinity never controls hd. `HasFDerivAt` asserts the little-o remainder and does not use `fderiv`'s zero fallback. No integral, quotient representative, arbitrary choice, compact-support convention, L∞ representation, or weak L¹ compactness is involved.

## Definition closure

The only project definitions in the statement closure are `IsProper` and `subdifferential` from `lean/AnalysisBase/Spec/Convex/Basic.lean` (or only `IsProper` where no subdifferential occurs). These are predicates, not structures with additional concealed fields. Their logical components are expanded in the table.

Definition-body assessment: PASS. `IsProper` is exactly “never −∞ and finite somewhere”; membership of `subdifferential f x` is exactly “f(x) is finite and f(x)+p(y−x)≤f(y) for every y.” Carrier/type assessment: PASS, functions take values in `EReal` and supporting slopes are continuous real linear functionals, `StrongDual ℝ E`. Representative independence: PASS, these are actual functions and points, with no quotient representatives. Characterization: PASS, these are iff definitions, not merely necessary conditions. Arbitrary-choice assessment: PASS, neither definition selects a slope, uses `Classical.choose`, or inserts a fallback value.

`ConvexOn` was unfolded: it includes convexity of the domain and the Jensen inequality for nonnegative weights summing to one. With properness, every domain value is a finite real, so `toReal` faithfully represents it. Infinite values outside that domain are never used in its Jensen inequality. A `StrongDual` is the continuous dual, with its operator norm; it is not a claim that an L∞ dual consists of L¹ functions.

## Mechanical evidence and scope

The current production and challenge exports were checked against the repository input hash before using them. Production and challenge signatures were compared, along with their JSON target configurations and the source declarations. `mfg.py coherence` was run without `--write`: it emitted no statement-specific warning or problem for this note, including no argument-free `Prop` in its local closure. The global run reported 986 notes and one problem: “the built book edition is out of date.” Its three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not these targets. There is also a backlog of 388 upstream declarations without notes. No argument-free-Prop warning was emitted for any of the twelve audited targets. This is therefore not a clean repository-wide coherence certification; these unrelated conditions do not add mathematical hypotheses to the target.

This is a fidelity audit, not a new kernel replay or rebuild. The current cached challenge evidence is distinguished from this written mathematical review. I wrote only the twelve requested comparison files in the repository. I did not change any audit/approval record, note, specification, challenge, proof, Git index, branch or commit. Concurrent work by other auditors was left untouched. No other auditor's comparison was consulted.

## Source copies and citation check

Book passages were checked in `literature/books/foundations/Brezis2011.pdf` and, where cited above, the scanned pages of `literature/books/foundations/EkelandTemam1999.pdf`. Printed page numbers above are book pages, not PDF indices; Ekeland–Témam printed p. 21 is PDF page 36 (one-based). The lecture copy is `literature/notes/ConvexDuality/convex_duality_lecture.tex`; its conventions in lines 100–141 were checked before the target. Bibliography keys `brezisFunctionalAnalysisSobolev2010` and `Ekeland` resolve to the 2011 Brezis book and 1999 SIAM edition respectively. The digits in the established Brezis key do not change its publication year. The independently verified book passages, rather than the lecture's AI provenance, support the mathematical comparison.
