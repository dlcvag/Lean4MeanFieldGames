# Fidelity comparison: Subdifferential-Zero-Minimizer

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises, recorded before reading Lean or the challenge

Ekeland–Témam I, (5.2) and (5.5), printed p. 21: subgradient membership requires a finite contact value and the global support inequality; zero belongs exactly at a finite global minimizer. The lecture prop:sub-basic explicitly quantifies x∈dom H, and proves 0∈∂H(x) iff H(x)≤H(y) for all y. Convexity is not needed for this equivalence. Standing lecture convention excludes −∞, so contact finiteness means neither infinity. For arbitrary two-sided extended-real functions finiteness must remain explicit. No attainment or existence of a minimizer is asserted and there are no output choices.

The source reconstruction above was written before opening the full note, production target, or challenge. Citation metadata alone was used to locate sources. No other system’s comparison or audit fixture was read.

## Reviewed target

Note: `vault/AnalysisBase/Convex/Subdifferential-Zero-Minimizer.md`. Production: `AnalysisBase.Convex.zero_mem_subdifferential_iff` in `lean/AnalysisBase/Convex/Conjugate.lean`. Challenge: `Challenges.AnalysisBase.Convex.Conjugate`. The cached checker explicitly lists this declaration as passed; its production and challenge exported signatures are identical.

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
| x : E | source | Given contact/minimizing point. |
| hx : f x < ⊤ | source | Finite-domain assumption from the lecture proposition; hf excludes bottom. |
| zero functional in left-hand membership | standing | Zero of the continuous dual; it evaluates to zero on every displacement. |
| y : E in the right-hand universal quantifier | source | Every global competitor. |
| left-hand zero membership contact value f(x) ≠ ⊥ | source | Finite contact value in Ekeland–Témam I (5.2). |
| left-hand zero membership contact value f(x) ≠ ⊤ | source | Finite contact value in the same definition. |
| left-hand zero membership global inequality, ∀ t | source | For every test point t, f(x) + (0)(t−(x)) ≤ f(t); the slope is the indicated subdifferential member. |

The table expands every top-level input and each logical component of project predicates used by the target; variables local to those components have their full ranges written in the corresponding row. Source weights range over the closed interval, including both endpoints. Upstream typeclasses encode the stated normed or inner-product structure and are not project bundles.

Verdict: PASS

Source against note: Ekeland–Témam (5.5) and the lecture prop:sub-basic give exactly finite global minimization iff zero support. The note states a finite point of a proper function and does not assume convexity. The broader introductory summary omits “finite,” but the mathematical Statement and Lean both retain it.

Note against Lean: `hf` excludes bottom everywhere, while hx excludes top at x. Unfolding membership makes the left side f(x) finite and ∀y, f(x)+0≤f(y), which reduces exactly to the right side. The quantifier is over the full ambient space, not just a neighborhood or an already chosen domain minimizer. Properness is a source convention even though much of it is redundant once a finite global minimum exists.

## Independent proof and dependencies

The zero continuous linear map evaluates to zero on y−x, so its supporting inequality is precisely f(x)≤f(y). Finiteness is supplied in both directions by hf and hx. There are no new constants, witnesses, or dependence restrictions: this is a logical equivalence for the given x.

## Vacuity, junk values and strength

For f(t)=t² and x=0, both sides hold. The nonconvex f(t)=t²(t−1)² has the same zero-subgradient characterization at both its minima, testing the absence of convexity. Without a finite-point guard, f≡+∞ would make every x an order-theoretic minimizer but ∂f(x) empty; f≡−∞ gives the analogous failure. Both are excluded by the actual hypotheses. No subtraction of infinities or totalized derivative/integral occurs. The exact iff is proved and no minimizer-existence theorem is being substituted for it. Continuous-dual, vector-valued, compact-support, and weak-compactness traps are absent.

## Definition closure

The only project definitions in the statement closure are `IsProper` and `subdifferential` from `lean/AnalysisBase/Spec/Convex/Basic.lean` (or only `IsProper` where no subdifferential occurs). These are predicates, not structures with additional concealed fields. Their logical components are expanded in the table.

Definition-body assessment: PASS. `IsProper` is exactly “never −∞ and finite somewhere”; membership of `subdifferential f x` is exactly “f(x) is finite and f(x)+p(y−x)≤f(y) for every y.” Carrier/type assessment: PASS, functions take values in `EReal` and supporting slopes are continuous real linear functionals, `StrongDual ℝ E`. Representative independence: PASS, these are actual functions and points, with no quotient representatives. Characterization: PASS, these are iff definitions, not merely necessary conditions. Arbitrary-choice assessment: PASS, neither definition selects a slope, uses `Classical.choose`, or inserts a fallback value.

This target assumes no `ConvexOn` predicate. Its supporting inequalities involve real contact values and real continuous linear evaluations, so extended-real cancellation reduces to ordinary real arithmetic. `StrongDual` is the continuous dual, not an identification of an L∞ dual with L¹.

## Mechanical evidence and scope

The current production and challenge exports were checked against the repository input hash before using them. Production and challenge signatures were compared, along with their JSON target configurations and the source declarations. `mfg.py coherence` was run without `--write`: it emitted no statement-specific warning or problem for this note, including no argument-free `Prop` in its local closure. The global run reported 986 notes and one problem: “the built book edition is out of date.” Its three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not these targets. There is also a backlog of 388 upstream declarations without notes. No argument-free-Prop warning was emitted for any of the twelve audited targets. This is therefore not a clean repository-wide coherence certification; these unrelated conditions do not add mathematical hypotheses to the target.

This is a fidelity audit, not a new kernel replay or rebuild. The current cached challenge evidence is distinguished from this written mathematical review. I wrote only the twelve requested comparison files in the repository. I did not change any audit/approval record, note, specification, challenge, proof, Git index, branch or commit. Concurrent work by other auditors was left untouched. No other auditor's comparison was consulted.

## Source copies and citation check

Book passages were checked in `literature/books/foundations/Brezis2011.pdf` and, where cited above, the scanned pages of `literature/books/foundations/EkelandTemam1999.pdf`. Printed page numbers above are book pages, not PDF indices; Ekeland–Témam printed p. 21 is PDF page 36 (one-based). The lecture copy is `literature/notes/ConvexDuality/convex_duality_lecture.tex`; its conventions in lines 100–141 were checked before the target. Bibliography keys `brezisFunctionalAnalysisSobolev2010` and `Ekeland` resolve to the 2011 Brezis book and 1999 SIAM edition respectively. The digits in the established Brezis key do not change its publication year. The independently verified book passages, rather than the lecture's AI provenance, support the mathematical comparison.
