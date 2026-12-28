# Fidelity comparison: Primal-Dual-Partner

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises, recorded before reading Lean or the challenge

Ekeland–Témam, Chapter III, Theorem 4.1 and Remark 4.2, printed pp. 59–61, with Proposition 2.4, p. 53: real paired spaces, continuous linear A, proper convex f,g, a feasible continuity point x₀, and a finite primal value. Every finite primal minimizer x̄ has a dual maximizer satisfying the two extremality relations. With the lecture's plus-perturbation sign, these are −A* y* ∈ ∂f(x̄), y* ∈ ∂g(Ax̄). Ekeland–Témam's p* is −y*. The lecture cor:KKT states this explicitly for Banach spaces and f,g in Γ₀, while its scope remark says the proof uses only proper convexity. Quantifiers: for every such problem and every primal minimizer, there exists a continuous dual functional; it is not required to be unique, and can depend on the problem and minimizer. A finite attained value supplies the finite-P assumption.

The source reconstruction above was written before opening the full note, production target, or challenge. Citation metadata alone was used to locate sources. No other system’s comparison or audit fixture was read.

## Reviewed target

Note: `vault/AnalysisBase/Convex/Primal-Dual-Partner.md`. Production: `AnalysisBase.Convex.primal_minimizer_has_dual_partner` in `lean/AnalysisBase/Convex/Optimality.lean`. Challenge: `Challenges.AnalysisBase.Convex.Optimality`. The cached checker explicitly lists this declaration as passed; its production and challenge exported signatures are identical.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| E : Type u | standing | Real normed ambient space and its norm topology in the verified source. |
| universe u for E | typing | Universe polymorphism has no mathematical restriction. |
| [NormedAddCommGroup E] | standing | Real normed ambient space and its norm topology in the verified source. |
| [NormedSpace ℝ E] | standing | Real normed ambient space and its norm topology in the verified source. |
| [CompleteSpace E] | standing | Banach-space convention of the lecture; needed for Baire when interior continuity is derived. |
| F : Type u | standing | Real normed ambient space and its norm topology in the verified source. |
| universe u for F | typing | Universe polymorphism has no mathematical restriction. |
| [NormedAddCommGroup F] | standing | Real normed ambient space and its norm topology in the verified source. |
| [NormedSpace ℝ F] | standing | Real normed ambient space and its norm topology in the verified source. |
| [CompleteSpace F] | standing | Banach-space convention of the lecture; needed for Baire when interior continuity is derived. |
| f : E → EReal | source | Extended-real function; properness below excludes −∞. |
| hf : IsProper f | source | Proper function in the source. |
| hf.1 : ∀ t, f t ≠ ⊥ | standing | Source convention excludes −∞ at every point t. |
| hf.2 : ∃ t, f t ≠ ⊤ | source | At least one finite value; combined with hf.1 this is genuinely real. |
| g : F → EReal | source | Extended-real function; properness below excludes −∞. |
| hg : IsProper g | source | Proper function in the source. |
| hg.1 : ∀ t, g t ≠ ⊥ | standing | Source convention excludes −∞ at every point t. |
| hg.2 : ∃ t, g t ≠ ⊤ | source | At least one finite value; combined with hg.1 this is genuinely real. |
| hfc : ConvexOn ℝ (dom f) (f ·).toReal | source | Convexity on the finite domain, including its convexity. |
| hfc.1 : Convex ℝ (dom f) | source | Every convex combination of domain points remains finite. |
| hfc.2 : Jensen inequality on dom f | source | For each domain point u, each domain point v, each a≥0 and each b≥0 with a+b=1, the usual convex inequality. Endpoints are included. |
| hgc : ConvexOn ℝ (dom g) (g ·).toReal | source | Convexity on the finite domain, including its convexity. |
| hgc.1 : Convex ℝ (dom g) | source | Every convex combination of domain points remains finite. |
| hgc.2 : Jensen inequality on dom g | source | For each domain point u, each domain point v, each a≥0 and each b≥0 with a+b=1, the usual convex inequality. Endpoints are included. |
| hfl : LowerSemicontinuous f | source | f∈Γ₀ in the lecture thm:FR/cor:KKT. |
| hgl : LowerSemicontinuous g | source | g∈Γ₀ in that source. |
| A : E →L[ℝ] F | source | Bounded linear map. |
| hCQ | source | Existence of a feasible ambient continuity point. |
| x₀ quantified inside hCQ | source | One point may supply all qualification clauses. |
| f x₀ < ⊤ | source | Finite f at qualification point. |
| g (A x₀) < ⊤ | source | Finite g at its image. |
| ContinuousAt g (A x₀) | source | Ambient norm continuity, not relative-domain continuity. |
| x : E | source | Arbitrary given primal minimizer. |
| hfx : f x < ⊤ | source | Finite primal f-cost. |
| hgx : g (A x) < ⊤ | source | Finite primal g-cost. |
| hmin : ∀ z, f x + g (A x) ≤ f z + g (A z) | source | Global optimality, not an assumed duality certificate. |
| z : E in hmin | source | All primal competitors. |
| q : StrongDual ℝ F in conclusion | source | Existential dual partner; sign is q=−p* in Ekeland–Témam. |
| output −q.comp A contact value f(x) ≠ ⊥ | source | Finite contact value in Ekeland–Témam I (5.2). |
| output −q.comp A contact value f(x) ≠ ⊤ | source | Finite contact value in the same definition. |
| output −q.comp A global inequality, ∀ t | source | For every test point t, f(x) + (−q.comp A)(t−(x)) ≤ f(t); the slope is the indicated subdifferential member. |
| output q contact value g(A x) ≠ ⊥ | source | Finite contact value in Ekeland–Témam I (5.2). |
| output q contact value g(A x) ≠ ⊤ | source | Finite contact value in the same definition. |
| output q global inequality, ∀ t | source | For every test point t, g(A x) + (q)(t−(A x)) ≤ g(t); the slope is the indicated subdifferential member. |

The table expands every top-level input and each logical component of project predicates used by the target; variables local to those components have their full ranges written in the corresponding row. Source weights range over the closed interval, including both endpoints. Upstream typeclasses encode the stated normed or inner-product structure and are not project bundles.

Verdict: PASS

Source against note: the note explicitly invokes the FR regularity hypotheses and asks for a finite minimizer. In the lecture these mean Banach spaces and proper lower semicontinuous convex functions. The production and challenge retain those assumptions. The stronger normed-space version without lower semicontinuity is true and is visible in the source's scope remark, but the displayed theorem is the stated FR corollary, with no unacknowledged extra assumption relative to that formulation. Completeness and lower semicontinuity are mathematically unnecessary in the production proof, yet are source/standing assumptions rather than invented typing requirements.

Note against Lean: both subgradient conditions are returned with a single q. The two finite-domain premises plus properness ensure a real attained value, and hmin quantifies over every z. Thus no separate finite-lower-bound assumption is missing. Ekeland–Témam's formulas (4.24)–(4.25) use p* with A*p*∈∂f and −p*∈∂g; replacing p* by −q gives exactly `-(q.comp A)` and q. The named “FR regularity hypotheses” and “both subgradient conditions” are terse: spelling them out would improve standalone readability, but their standard meaning agrees with the formal target.

## Independent proof and witness dependence

Put P=f(x)+g(Ax), a real number. Optimality gives that P is the infimum and in particular greater than −∞. The continuity qualification gives a supported perturbation V and a dual maximizer q. Equivalently, the supporting inequality V(z)≥P+q(z), tested with z=y−Aw, yields f(w)+g(y)≥P+q(y−Aw). Taking y=Ax or w=x gives separately f(w)≥f(x)−q(Aw−Ax) and g(y)≥g(Ax)+q(y−Ax). These are precisely the required subgradients. This argument is also an independent proof that no extra compactness or reflexivity is hidden in the certificate.

The existential q can depend on f,g,A and the supplied x; the source permits that. In fact any dual maximizer partners every primal optimum, a stronger fact not needed for this named corollary. The output support inequalities range over all competitors, so it is not merely a local stationary point assertion.

## Vacuity, junk values and strength

For f=g=0 on ℝ with A=id, every x is a finite minimizer and q=0 works. Conversely, f(t)=exp(t), g=0 has no minimizer despite finite infimum and qualification; the theorem correctly makes no primal-attainment claim. Finite contact values are guarded in both subdifferentials. No integral, selected minimizer, `fderiv`, or real-infimum fallback occurs. Properness prevents opposite-infinity sums. The conclusion genuinely supplies a continuous dual witness and does not assume the conclusion in a bundle. No compact-support, L∞-dual, vector-target, or L¹ weak-compactness trap occurs.

## Definition closure

The only project definitions in the statement closure are `IsProper` and `subdifferential` from `lean/AnalysisBase/Spec/Convex/Basic.lean` (or only `IsProper` where no subdifferential occurs). These are predicates, not structures with additional concealed fields. Their logical components are expanded in the table.

Definition-body assessment: PASS. `IsProper` is exactly “never −∞ and finite somewhere”; membership of `subdifferential f x` is exactly “f(x) is finite and f(x)+p(y−x)≤f(y) for every y.” Carrier/type assessment: PASS, functions take values in `EReal` and supporting slopes are continuous real linear functionals, `StrongDual ℝ E`. Representative independence: PASS, these are actual functions and points, with no quotient representatives. Characterization: PASS, these are iff definitions, not merely necessary conditions. Arbitrary-choice assessment: PASS, neither definition selects a slope, uses `Classical.choose`, or inserts a fallback value.

`ConvexOn` was unfolded: it includes convexity of the domain and the Jensen inequality for nonnegative weights summing to one. With properness, every domain value is a finite real, so `toReal` faithfully represents it. Infinite values outside that domain are never used in its Jensen inequality. A `StrongDual` is the continuous dual, with its operator norm; it is not a claim that an L∞ dual consists of L¹ functions.

## Mechanical evidence and scope

The current production and challenge exports were checked against the repository input hash before using them. Production and challenge signatures were compared, along with their JSON target configurations and the source declarations. `mfg.py coherence` was run without `--write`: it emitted no statement-specific warning or problem for this note, including no argument-free `Prop` in its local closure. The global run reported 986 notes and one problem: “the built book edition is out of date.” Its three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not these targets. There is also a backlog of 388 upstream declarations without notes. No argument-free-Prop warning was emitted for any of the twelve audited targets. This is therefore not a clean repository-wide coherence certification; these unrelated conditions do not add mathematical hypotheses to the target.

This is a fidelity audit, not a new kernel replay or rebuild. The current cached challenge evidence is distinguished from this written mathematical review. I wrote only the twelve requested comparison files in the repository. I did not change any audit/approval record, note, specification, challenge, proof, Git index, branch or commit. Concurrent work by other auditors was left untouched. No other auditor's comparison was consulted.

## Source copies and citation check

Book passages were checked in `literature/books/foundations/Brezis2011.pdf` and, where cited above, the scanned pages of `literature/books/foundations/EkelandTemam1999.pdf`. Printed page numbers above are book pages, not PDF indices; Ekeland–Témam printed p. 21 is PDF page 36 (one-based). The lecture copy is `literature/notes/ConvexDuality/convex_duality_lecture.tex`; its conventions in lines 100–141 were checked before the target. Bibliography keys `brezisFunctionalAnalysisSobolev2010` and `Ekeland` resolve to the 2011 Brezis book and 1999 SIAM edition respectively. The digits in the established Brezis key do not change its publication year. The independently verified book passages, rather than the lecture's AI provenance, support the mathematical comparison.
