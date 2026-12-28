# Fidelity comparison: Subgradient-Interior

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises, recorded before reading Lean or the challenge

Brezis Problem 2 B4, printed p. 437: real Banach E and proper lower semicontinuous convex φ have int D(∂φ)=int D(φ); in particular every x∈int dom φ has a continuous subgradient. B1 gives existence from a local upper bound. The lecture thm:interior-cont and thm:subexists give the same pointwise statement: for every H∈Γ₀(X) and every interior-domain x there exists x*∈X* supporting H globally at x. Completeness and lower semicontinuity enter the Baire argument that creates the local bound. A nonempty interior is required only at the supplied point, not globally as a separate assumption. The witness depends on H,x and need not be unique.

The source reconstruction above was written before opening the full note, production target, or challenge. Citation metadata alone was used to locate sources. No other system’s comparison or audit fixture was read.

## Reviewed target

Note: `vault/AnalysisBase/Convex/Subgradient-Interior.md`. Production: `AnalysisBase.Convex.subdifferential_nonempty_interior` in `lean/AnalysisBase/Convex/Subgradients.lean`. Challenge: `Challenges.AnalysisBase.Convex.Subgradients`. The cached checker explicitly lists this declaration as passed; its production and challenge exported signatures are identical.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| E : Type u | standing | Real normed ambient space and its norm topology in the verified source. |
| universe u for E | typing | Universe polymorphism has no mathematical restriction. |
| [NormedAddCommGroup E] | standing | Real normed ambient space and its norm topology in the verified source. |
| [NormedSpace ℝ E] | standing | Real normed ambient space and its norm topology in the verified source. |
| [CompleteSpace E] | standing | Banach-space convention of the lecture; needed for Baire when interior continuity is derived. |
| f : E → EReal | source | Extended-real function; properness below excludes −∞. |
| hf : IsProper f | source | Proper function in the source. |
| hf.1 : ∀ t, f t ≠ ⊥ | standing | Source convention excludes −∞ at every point t. |
| hf.2 : ∃ t, f t ≠ ⊤ | source | At least one finite value; combined with hf.1 this is genuinely real. |
| hc : ConvexOn ℝ (dom f) (f ·).toReal | source | Convexity on the finite domain, including its convexity. |
| hc.1 : Convex ℝ (dom f) | source | Every convex combination of domain points remains finite. |
| hc.2 : Jensen inequality on dom f | source | For each domain point u, each domain point v, each a≥0 and each b≥0 with a+b=1, the usual convex inequality. Endpoints are included. |
| hl : LowerSemicontinuous f | source | Γ₀ hypothesis, needed to apply Baire to closed sublevel sets. |
| x : E | source | Given point. |
| hx : x ∈ interior (dom f) | source | Norm-interior assumption, not just membership in the domain. |
| p witnessing subdifferential nonemptiness | source | Some continuous linear support at x. |
| output p contact value f(x) ≠ ⊥ | source | Finite contact value in Ekeland–Témam I (5.2). |
| output p contact value f(x) ≠ ⊤ | source | Finite contact value in the same definition. |
| output p global inequality, ∀ t | source | For every test point t, f(x) + (p)(t−(x)) ≤ f(t); the slope is the indicated subdifferential member. |

The table expands every top-level input and each logical component of project predicates used by the target; variables local to those components have their full ranges written in the corresponding row. Source weights range over the closed interval, including both endpoints. Upstream typeclasses encode the stated normed or inner-product structure and are not project bundles.

Verdict: PASS

Source against note: the pointwise nonemptiness assertion is precisely the lecture thm:subexists and the direct consequence of Brezis Problem 2 B4. Banach completeness, properness, convexity and lower semicontinuity are all retained. Brezis's verified location is Problem 2, pp. 436–437, rather than the note's broad reference to Chapter 1; the local sources do contain the claimed result. The note does not claim subgradients at all boundary points or assert existence of an interior point.

Note against Lean: Γ₀ is expanded into hf,hc,hl, and hx is the norm interior of {y:f(y)<+∞}. `Set.Nonempty` returns a continuous functional satisfying the full finite-contact and global-support definition. No source hypothesis is replaced by an existential output being assumed as input. The printed `int` should be typeset as an operator; this does not change the assertion.

## Independent proof and witness dependence

For an interior x, choose a small closed ball inside dom f. It is complete. Closed sublevels of f cover that ball; Baire gives a relative open patch on which f is bounded above. The patch contains an ambient ball (interior points of the closed ball are dense). Convexity propagates its bound to a neighborhood of x by expressing x as a strict convex combination of its center and a nearby domain point beyond x. A convex function locally bounded above is locally Lipschitz; its directional derivative is continuous sublinear, and Hahn–Banach produces a continuous linear minorant that supports f at x globally. This explains exactly why completeness and lower semicontinuity enter, rather than treating them as typing conveniences.

The witness p may depend on f,x and the local estimates. No norm bound, uniqueness, or continuous selection of p in x is asserted. The source permits exactly this dependence.

## Vacuity, junk values and strength

Example: f(t)=|t| on ℝ has full domain, and at zero the entire interval [−1,1] gives supporting slopes. If the domain has empty interior the theorem makes no assertion at any point, as the source explicitly allows. A boundary diagnostic is f(t)=−√t for t≥0 and +∞ for t<0: it is proper lower semicontinuous convex, but at zero any putative slope p would satisfy p≤−1/√t for all t>0, impossible. The interior guard correctly excludes that point. Properness and domain restriction make every `toReal` value used by hc finite; no infinite-value zero fallback, integral or derivative default proves existence. There is no reflexivity, compactness, or L¹ subsequence argument; Baire is not a weak-compactness claim. The output is actual continuous global support, not only a directional derivative.

## Definition closure

The only project definitions in the statement closure are `IsProper` and `subdifferential` from `lean/AnalysisBase/Spec/Convex/Basic.lean` (or only `IsProper` where no subdifferential occurs). These are predicates, not structures with additional concealed fields. Their logical components are expanded in the table.

Definition-body assessment: PASS. `IsProper` is exactly “never −∞ and finite somewhere”; membership of `subdifferential f x` is exactly “f(x) is finite and f(x)+p(y−x)≤f(y) for every y.” Carrier/type assessment: PASS, functions take values in `EReal` and supporting slopes are continuous real linear functionals, `StrongDual ℝ E`. Representative independence: PASS, these are actual functions and points, with no quotient representatives. Characterization: PASS, these are iff definitions, not merely necessary conditions. Arbitrary-choice assessment: PASS, neither definition selects a slope, uses `Classical.choose`, or inserts a fallback value.

`ConvexOn` was unfolded: it includes convexity of the domain and the Jensen inequality for nonnegative weights summing to one. With properness, every domain value is a finite real, so `toReal` faithfully represents it. Infinite values outside that domain are never used in its Jensen inequality. A `StrongDual` is the continuous dual, with its operator norm; it is not a claim that an L∞ dual consists of L¹ functions.

## Mechanical evidence and scope

The current production and challenge exports were checked against the repository input hash before using them. Production and challenge signatures were compared, along with their JSON target configurations and the source declarations. `mfg.py coherence` was run without `--write`: it emitted no statement-specific warning or problem for this note, including no argument-free `Prop` in its local closure. The global run reported 986 notes and one problem: “the built book edition is out of date.” Its three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not these targets. There is also a backlog of 388 upstream declarations without notes. No argument-free-Prop warning was emitted for any of the twelve audited targets. This is therefore not a clean repository-wide coherence certification; these unrelated conditions do not add mathematical hypotheses to the target.

This is a fidelity audit, not a new kernel replay or rebuild. The current cached challenge evidence is distinguished from this written mathematical review. I wrote only the twelve requested comparison files in the repository. I did not change any audit/approval record, note, specification, challenge, proof, Git index, branch or commit. Concurrent work by other auditors was left untouched. No other auditor's comparison was consulted.

## Source copies and citation check

Book passages were checked in `literature/books/foundations/Brezis2011.pdf` and, where cited above, the scanned pages of `literature/books/foundations/EkelandTemam1999.pdf`. Printed page numbers above are book pages, not PDF indices; Ekeland–Témam printed p. 21 is PDF page 36 (one-based). The lecture copy is `literature/notes/ConvexDuality/convex_duality_lecture.tex`; its conventions in lines 100–141 were checked before the target. Bibliography keys `brezisFunctionalAnalysisSobolev2010` and `Ekeland` resolve to the 2011 Brezis book and 1999 SIAM edition respectively. The digits in the established Brezis key do not change its publication year. The independently verified book passages, rather than the lecture's AI provenance, support the mathematical comparison.
