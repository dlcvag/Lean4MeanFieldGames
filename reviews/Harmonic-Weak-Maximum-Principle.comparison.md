# Fidelity comparison: Harmonic-Weak-Maximum-Principle

Auditor: codex (OpenAI family), 2026-11-21.

## Source premises recorded before reading the note statement or Lean

Source checked: Evans, *Partial Differential Equations*, second edition, §2.2.3, Theorem 4(i), printed pp. 26–27 (local `literature/books/foundations/Evans2010.pdf`, PDF pp. 42–43). Standing setting: a positive finite dimension n, an open bounded domain U in R^n, and ordinary real-valued classical harmonic functions. For every u in C²(U) continuous on the closure, with Δu = 0 in U, the maximum of u on the closure is attained on the boundary and equals the boundary maximum. Nonemptiness is implicit in writing these maxima. Connectedness is required only for the strong assertion (ii), not this weak assertion. No boundary regularity or sign of u is assumed. The maximizing point may depend on U and u.

## Exact cited source and conventions

The initial independent reconstruction above was made from Evans before reading the note or formal statements. After locating the note's precise citation, I also visually inspected Friedman, *Foundations of Modern Analysis* (Dover 1982), printed pp. 155–156, in `literature/books/foundations/Friedman1982.pdf`, PDF spreads 81–82. The citation is accurate: Theorem 4.9.1 is Dirichlet uniqueness and Theorem 4.9.2 is the weak maximum principle. Section 4.9 fixes a bounded domain in Rⁿ; harmonic means C² with zero coordinate Laplacian; the Dirichlet solution is continuous on the closure, with prescribed continuous boundary values. The proof's Δ(ε‖x−y‖²)=2nε>0 confirms positive dimension. The domain convention supplies nonemptiness. The nearby C²-boundary definition is used by the later existence theorem 4.9.3, and is not an assumption of either theorem audited here. The proposed bibliography entry `friedmanFoundationsModernAnalysis1982` names this edition; the note openly explains its empty frontmatter `sources` list. No citation or mathematical-source mismatch was found.

The omission of connectedness is allowed by plan.md section 14's explicit Euclidean setting and strongest-valid-version rule. My proof sketch, independent of the implementation: on compact closure choose a maximum of u+ε‖x‖². An interior maximum would have nonpositive Laplacian, whereas its Laplacian is 2nε>0. Hence the maximum lies on the boundary; let ε decrease to zero to obtain the boundary bound for u, and use compactness of the nonempty boundary for attainment. This argument never uses connectedness. Apply it to ±(u₁−u₂) for uniqueness. A bounded nonempty open set in positive-dimensional Euclidean space has nonempty boundary: a ray from an interior point must exit its bounded closure. Thus this generalization introduces neither a false statement nor an unsupported extra premise.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension in Friedman §4.9. |
| hn : 0 < n | standing | Positive dimension; the source proof uses 2nε > 0. |
| U : Set (EuclideanSpace ℝ (Fin n)) | ruled | plan.md section 14: arbitrary bounded open Euclidean set, allowing disconnected sets; proof sketch above. |
| hU : IsOpen U | standing | The source domain is open. |
| hUb : IsBounded U | source | Section 4.9 explicitly fixes a bounded domain. |
| hUne : U.Nonempty | standing | Nonempty domain; required to speak of maxima. |
| u : ℝⁿ → ℝ | typing | A total representative of the source function; no condition outside the closure. |
| hu : HarmonicOnNhd u U | source | Harmonicity from the source. |
| x in HarmonicOnNhd u | source | Every interior point. |
| x ∈ U in HarmonicOnNhd u | source | Localizes harmonicity to the domain. |
| ContDiffAt ℝ 2 u x | source | Unfolded harmonicity requires genuine C² regularity. |
| Δu = 0 in a neighborhood of x | source | On the open domain this is equivalent to pointwise zero Laplacian everywhere. |
| huc : ContinuousOn u (closure U) | source | Continuous extension to the closure. |
| y in the existential conclusion | source | A point attaining the boundary maximum. |
| y ∈ frontier U | source | The maximum is attained on the boundary. |
| x in the pointwise bound | source | Every point of the closure. |
| x ∈ closure U | source | The whole compact closure is bounded by the boundary maximum. |

## Cross-level and semantic checks

The actual production signature and the independent challenge signature are textually identical (checked directly, separately from the generated note). Only `Mathlib` is imported by the challenge; it cannot reach the solution. No project-defined structure or predicate occurs in these signatures, so there are no additional project bundle fields to classify. These are theorem audits, not claims that the proof body was independently replayed.

Source versus note: the source maximum identity is expressed as both boundary attainment and equality of suprema. These are equivalent on the compact nonempty sets here; the note states the scope accurately, including disconnected open sets and positive dimension. It does not claim the stronger interior rigidity theorem.

Note versus Lean: the point y is existential after the data and may depend on U and u, exactly as a maximizing point should; the bound then holds for every x in the closure. The equality uses the images of closure U and frontier U, with the same function on both. No additional constraint is hidden in a project bundle.

Vacuity and junk values: n=1, U=(-1,1), u=0 is a concrete instance. Boundedness and finite dimension make the closure compact; positive dimension and nonemptiness make its frontier nonempty, compact, and contained in the closure. Continuity makes both image sets nonempty and bounded. Thus both real `sSup` values are genuine maxima, not the default for an empty or unbounded set. `HarmonicAt` explicitly requires C² regularity; its local zero Laplacian cannot be obtained from a nondifferentiability fallback. There are no integrals or divisions. Dropping nonemptiness or allowing n=0, U=univ would make the required boundary witness impossible, so these assumptions are substantive source conventions.

Definitions and readability: Mathlib's `HarmonicOnNhd` is local harmonicity at each point, not harmonicity in a fixed neighborhood of the entire closure. Openness makes the local and usual C²(U), Δu=0 descriptions equivalent. Global function carriers impose no exterior regularity. The statement is the named full maximum/uniqueness result, not a proof lemma. The compact-support, L∞-duality, vector-target and L¹-compactness traps are inapplicable here; the codomain is explicitly ℝ. No representative choice affects the assertion.

## Mechanical warnings

`python3 -B tools/mfg.py coherence` completed with exit 0: 671 notes, 0 problems. It printed only unrelated GPSM15/GPSM16 open-task warnings and a generic count of missing upstream notes. It printed no warning for this statement, and no zero-argument Prop-valued definition in its closure. Inspection confirms that the signature contains only standard Mathlib predicates and no project bundle or hidden proposition assumption.

Verdict: PASS — The source, note and actual challenge/production signatures agree, with the valid Euclidean generalization and all boundary/junk-value issues accounted for.
