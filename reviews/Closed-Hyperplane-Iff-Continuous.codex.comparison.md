Audit by codex, 2026-11-23. Independent source reconstruction was written before opening the note, its Lean declaration, or its challenge. Only citation metadata was read first. No other system's comparison was consulted.

Source checked: `literature/books/foundations/Brezis2011.pdf`, H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011). Bibliography key `brezisFunctionalAnalysisSobolev2010` resolves to this 2011 book; the year in the key is not its publication year.

Source premises and quantifiers (recorded first): Proposition 1.5, printed p. 5 (PDF p. 20), using the definition immediately before it on p. 4 and the chapter's real-scalar convention. E is an arbitrary real normed vector space, with no completeness assumption. f:E -> R is an arbitrary algebraically linear functional which is not identically zero; its continuity is not presumed. alpha is an arbitrary real number. H is the affine level set {x | f(x)=alpha}. The conclusion is that H is norm closed if and only if f is continuous. No chosen basis, complement, or boundedness hypothesis appears.

Verdict: PASS

Source against note: the citation and affine level set are correct. Brezis assumes f is nonzero in the preceding definition of hyperplane, whereas the note deliberately includes f = 0 and describes the set as a level set in its Statement. The Fidelity section explicitly states the difference and its resolution. At f = 0, the set is E if alpha = 0 and empty otherwise, and both sides of the asserted equivalence hold. Thus this is a harmless, fully disclosed extension of the source, not a false claim that the empty set or E is a codimension-one hyperplane.

Note against Lean: inspected `lean/AnalysisBase/FunctionalAnalysis/HahnBanachBasics.lean:69` and `Challenges/AnalysisBase/FunctionalAnalysis/HahnBanachBasics.lean:36`. The outer E, normed-group and real-normed-space binders come from the file-level variable declaration; no completeness or continuity assumption is inherited. The signatures agree. `E →ₗ[ℝ] ℝ` is algebraic linearity only, so continuity is genuinely proved by the reverse implication. The configuration names this declaration and the challenge imports Mathlib only.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `E` | typing | Universe polymorphism only. |
| `E : Type*` | source | The ambient space in Proposition 1.5. |
| `[NormedAddCommGroup E]` | standing | Brezis's normed vector space convention. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention from Chapter 1. |
| `f : E →ₗ[ℝ] ℝ`, including f = 0 | ruled | plan.md section 14 permits the useful normed-space formulation; the explicit proof below establishes the extension, which the Fidelity section discloses. |
| `f.toFun : E → ℝ` (underlying algebraic linear map) | source | The real functional. |
| `f.map_add'` | source | Additivity, part of linearity. |
| `f.map_smul'` | source | Real homogeneity, part of linearity. |
| `α : ℝ` | source | Arbitrary affine level. |
| `x : E` bound in `{x : E ∣ f x = α}` | source | All points at the given level. |
| `f x = α` in the set comprehension | source | The affine equation defining the level set. |

The displayed linear-map fields are upstream fields; there is no project-defined structure or bundle with additional assumptions. In particular, the linear-map type has no continuity field.

Independent proof sketch for the extension permitted by plan.md section 14: if f = 0, all level sets are either E or empty, and the zero map is continuous. If f is nonzero, choose y with f(y) = 1 and let z = alpha*y. Translation by z identifies ker(f) with the level set, so closedness of the level set gives closedness of the kernel. Since y is not in that closed kernel, a ball B(y,r) with r > 0 avoids it. For any v with ||v|| < r, the inequality |f(v)| >= 1 would put y - v/f(v) in ker(f) and in B(y,r), a contradiction. Hence |f(v)| < 1 on B(0,r), which proves continuity at 0 and thus everywhere by linearity. Conversely a continuous f has a closed level set, since {alpha} is closed. This proof covers the entire enlarged statement, including the zero-dimensional E case. The setting serves the project's geometric Hahn-Banach statements without an unnecessary nonzero branch at every application.

Witness dependence: the theorem states an equivalence and exposes no existential estimate. The internal y and radius r may depend on f, while z also depends on alpha; no source restriction on constants is lost. The universal f is chosen before alpha, and the equivalence holds for each level individually.

Vacuity and junk checks: E = R, f = id, arbitrary alpha gives a concrete nonzero example. The zero functional is a meaningful boundary case, not a vacuity device. An everywhere-discontinuous algebraic functional cannot satisfy the closed-level-set side, by the argument above. There are no integrals, derivatives, sums, or default infinities in the statement. In the implementation, the only division is alpha / f(y) after explicitly choosing f(y) != 0. No quotient representative or arbitrary chosen map enters the public statement.

Readability and target strength: the formulation is standard affine geometry in real normed spaces and supplies both directions of the printed equivalence. It neither assumes the desired continuity nor replaces it by a weaker kernel fact. Compact-support, vector-valued duality and L1 weak-compactness traps do not apply.

Mechanical check: the root audit process ran read-only `python3 tools/mfg.py coherence`, exit 0 with 686 notes and 0 problems. It printed no warning about this statement and no zero-argument `Prop` warning in its closure. The three task-state warnings concerned unrelated GPSM notes; the count of 331 unnoted upstream declarations was global. No Lean build or audit-record command was run for this comparison.
