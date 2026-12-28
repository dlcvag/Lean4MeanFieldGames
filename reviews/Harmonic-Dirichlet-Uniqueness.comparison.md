# Fidelity comparison: Harmonic-Dirichlet-Uniqueness

Auditor: codex (OpenAI family), 2026-11-21.

## Source premises recorded before reading the note statement or Lean

Source checked: Evans, *Partial Differential Equations*, second edition, §2.2.3, Theorem 5 and the proof via Theorem 4, printed pp. 27–28 (local `literature/books/foundations/Evans2010.pdf`, PDF pp. 43–44). Standing setting: positive finite dimension n and an open bounded domain U in R^n. Given continuous source f and continuous boundary datum g, there is at most one u in C²(U) continuous on the closure such that -Δu=f on U and u=g on the boundary. For the harmonic case f=0, any two such functions u,v with equal boundary values agree throughout the closure. Connectedness and boundary smoothness are not assumptions. The result is uniqueness only and asserts no existence.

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
| u₁ : ℝⁿ → ℝ | typing | A total representative of the source function; no condition outside the closure. |
| hu₁ : HarmonicOnNhd u₁ U | source | Harmonicity from the source. |
| x in HarmonicOnNhd u₁ | source | Every interior point. |
| x ∈ U in HarmonicOnNhd u₁ | source | Localizes harmonicity to the domain. |
| ContDiffAt ℝ 2 u₁ x | source | Unfolded harmonicity requires genuine C² regularity. |
| Δu₁ = 0 in a neighborhood of x | source | On the open domain this is equivalent to pointwise zero Laplacian everywhere. |
| hu₁c : ContinuousOn u₁ (closure U) | source | Continuous extension to the closure. |
| u₂ : ℝⁿ → ℝ | typing | A total representative of the source function; no condition outside the closure. |
| hu₂ : HarmonicOnNhd u₂ U | source | Harmonicity from the source. |
| x in HarmonicOnNhd u₂ | source | Every interior point. |
| x ∈ U in HarmonicOnNhd u₂ | source | Localizes harmonicity to the domain. |
| ContDiffAt ℝ 2 u₂ x | source | Unfolded harmonicity requires genuine C² regularity. |
| Δu₂ = 0 in a neighborhood of x | source | On the open domain this is equivalent to pointwise zero Laplacian everywhere. |
| hu₂c : ContinuousOn u₂ (closure U) | source | Continuous extension to the closure. |
| hbd : ∀ x ∈ frontier U, u₁ x = u₂ x | source | The two solutions have the same boundary datum. |
| x in hbd | source | Every boundary point. |
| x ∈ frontier U in hbd | source | Boundary restriction of the common-data equality. |
| x in conclusion | source | An arbitrary point of the closure. |
| x ∈ closure U in conclusion | source | Interior equality together with boundary equality. |

## Cross-level and semantic checks

The actual production signature and the independent challenge signature are textually identical (checked directly, separately from the generated note). Only `Mathlib` is imported by the challenge; it cannot reach the solution. No project-defined structure or predicate occurs in these signatures, so there are no additional project bundle fields to classify. These are theorem audits, not claims that the proof body was independently replayed.

Source versus note: the note states precisely the harmonic Dirichlet uniqueness assertion, with the harmless disconnected-domain generalization justified above. Removing an explicit datum f is equivalent: restrict u₁ to the boundary to obtain the common continuous datum, or eliminate f from u₁=f=u₂. Equality on the closure is already part of the classical problem, and no existence claim is smuggled in.

Note versus Lean: all dimensional, boundedness, openness, nonemptiness, regularity and boundary hypotheses agree. Both variables range over all real-valued functions of the indicated type. The conclusion is equality only on the closure, not equality of arbitrary global extensions. There are no constants or witnesses in the conclusion whose dependencies could be hidden.

Vacuity and junk values: n=1, U=(-1,1), u₁=u₂=0 supplies a concrete instance. The boundary is nonempty under the assumptions; in particular two distinct constants cannot satisfy hbd. `HarmonicAt` unfolds to C² regularity plus local vanishing of the Laplacian, so nondifferentiability cannot turn the equation into a junk zero. No integrals, suprema, quotients, division or arbitrary choices occur in this conclusion. In dimension zero, distinct constants on the one-point full space would agree on its empty boundary, explaining why hn is mathematically essential.

Definitions and readability: Mathlib's `HarmonicOnNhd` is local harmonicity at each point, not harmonicity in a fixed neighborhood of the entire closure. Openness makes the local and usual C²(U), Δu=0 descriptions equivalent. Global function carriers impose no exterior regularity. The statement is the named full maximum/uniqueness result, not a proof lemma. The compact-support, L∞-duality, vector-target and L¹-compactness traps are inapplicable here; the codomain is explicitly ℝ. No representative choice affects the assertion.

## Mechanical warnings

`python3 -B tools/mfg.py coherence` completed with exit 0: 671 notes, 0 problems. It printed only unrelated GPSM15/GPSM16 open-task warnings and a generic count of missing upstream notes. It printed no warning for this statement, and no zero-argument Prop-valued definition in its closure. Inspection confirms that the signature contains only standard Mathlib predicates and no project bundle or hidden proposition assumption.

Verdict: PASS — The source, note and actual challenge/production signatures agree, with the valid Euclidean generalization and all boundary/junk-value issues accounted for.
