# Fidelity comparison: Frechet-Superdifferential-Within

## Source premises (recorded first)

Source checked before opening the note body, Lean, or challenge: `literature/books/Tran2021/` (the audited worktree has no literature directory).

Tran, chapter1-HJ.tex, lines 392–399: Ω is an open subset of ℝⁿ, u:Ω→ℝ is arbitrary (no continuity assumed), x is any point of Ω, and p ranges over ℝⁿ. Membership in D⁺u(x) means limsup as y→x, y≠x, of (u(y)−u(x)−p·(y−x))/|y−x| ≤ 0. Equivalently, for every ε>0 there is a neighbourhood on which the numerator is ≤ ε|y−x|. The neighbourhood may depend on Ω,u,x,p,ε. No boundary or outside-domain values are specified.

## Verdict and comparison

Verdict: PASS — the relative differential is the disclosed R13 extension, with the correct sign, quantifier order, carrier and interior-point agreement with Tran.

| Binder or hypothesis | Classification |
|---|---|
| Universe of E | typing |
| E : Type* (general real inner-product carrier) | ruled (plan.md section 14, target-space generality; proof sketch below) |
| [NormedAddCommGroup E] | typing |
| [InnerProductSpace ℝ E] | ruled (plan.md section 14, target-space generality; proof sketch below) |
| Ω : Set E, arbitrary rather than open | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026) |
| u : E → ℝ, total extension of source function | typing |
| x : E, also allowed outside Ω | ruled (docs/SPEC_CHANGES.md, 4 December 2026, relative differential definition) |
| p : E in the set-builder | source |
| ε : ℝ, universally quantified | source |
| 0 < ε | source |
| y : E, quantified eventually along 𝓝[Ω] x | ruled (pending_decisions.md, R13) |
| y ∈ Ω in the within-filter expansion | source |
| δ : ℝ, existential for each ε in the metric expansion | source |
| 0 < δ | source |
| distance(y,x) < δ in the metric expansion | source |

The note's formula and Lean `frechetSuperdiffWithin` agree literally: for each positive ε, eventually within Ω at x, u(y) ≤ u(x)+⟨p,y−x⟩+ε‖y−x‖. `∀ᶠ` permits a different neighbourhood for each ε and each fixed Ω,u,x,p. It is not one fixed neighbourhood for all ε. The source's open-set and x∈Ω setting is recovered exactly. No continuity assumption was dropped from Definition 1.7: it never imposed one.

Generalization proof sketch: in any real inner product space the displayed inequality is meaningful with p representing the continuous functional h↦⟨p,h⟩. For y≠x its equivalence to the ε-bound on the difference quotient follows by division by the strictly positive ‖y−x‖. At y=x it is equality, so including the base point adds no constraint. If Ω is a neighbourhood of x, 𝓝[Ω]x=𝓝x; changing variables h=y−x recovers the ambient definition. Neither step uses completeness or finite dimension. This is a vector-represented differential, not a claim that every continuous functional on an incomplete inner product space has a Riesz representative. Its identified uses include ℝ and EuclideanSpace in the audited eikonal examples. Thus the modest algebraic generality is justified under section 14, not an unproved infinite-dimensional PDE generalization.

Separate definition checks:

- Body: PASS. The upper error bound has the correct sign and ε quantifier; it is a local Fréchet condition, not the global convex subgradient inequality.
- Carrier/type: PASS. The result is `Set E`, with p a vector and u scalar-valued; this agrees with the source in Euclidean space and the disclosed extension elsewhere.
- Independence of representatives: PASS. These are actual pointwise functions, not almost-everywhere equivalence classes. At x∈Ω, agreement of two functions on Ω gives identical differentials. For arbitrary x the values on Ω∪{x} are needed; the note does not claim outside-extension independence for such x. In particular x in closure Ω but outside Ω is not silently assigned a trace.
- Characterization: PASS. The metric ε–δ expansion is exactly the note's formula, and on the source setting it is equivalent to the punctured extended-real upper limit condition. No finite real limsup/liminf fallback is used.
- Arbitrary choices/junk values: PASS. No `Classical.choose`, derivative, inverse, integral, infimum or supremum occurs in the body. `noncomputable` does not introduce a chosen gradient.

Vacuity and edge tests: u(y)=−|y| on ℝ gives [−1,1] at zero; u(y)=|y| gives the empty set. On [0,∞), the latter gives [1,∞). At an isolated x∈Ω every p satisfies the inequality, because only y=x need be tested. If x is outside closure Ω the within-filter is bottom and every p is admitted. For Ω=∅ the same holds. These cases are stated in the note and are intended for a relative differential, not hidden hypotheses making a theorem empty. The signs of the one-sided examples follow by substituting y>0 and then letting ε tend to zero.

Readability and strength: the definition has a direct ε–δ interpretation, no hidden bundle fields, and defines the full set claimed. The source citation and bibliography key were checked against Tran's local TeX and bibliography entry. No relevant source misprint was found.

## Mechanical checks and limits

`python3 tools/mfg.py coherence` was run without `--write`. It reported no warning for this note or its declarations, and no argument-free Prop warning in their closures. Its global exit status was 1 because `docs/ledger.csv` is stale; the other warnings concerned five unrelated paper tasks, plus an aggregate notice of 422 upstream declarations without notes. Those records were not changed. This is a source/statement audit, not a fresh kernel replay; no build or audit-recording command was run.

The inspected specification uses no hidden project structure or bundle: the viscosity solution is a conjunction of the two displayed predicates, and the relative differentials are plain set-builders. `IsCoerciveStaticHamiltonian`, although in the same file, is not used by these statements and adds no assumptions. No compact-support, L∞ duality, L¹ compactness, or vector-valued integrability trap occurs. Real Euclidean/inner-product norms and scalar-valued functions are explicit.
