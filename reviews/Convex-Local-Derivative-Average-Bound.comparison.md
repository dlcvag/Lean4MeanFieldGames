# Fidelity comparison: Convex-Local-Derivative-Average-Bound

Auditor: codex. Date: 2026-11-24. Independent comparison; no other system's comparison was read.

## Source premises reconstructed before reading the Lean

I located the source using citation metadata and source-locator lines only. The premises below were written before opening the complete note, the Lean statement, or its challenge.

The checked source is `literature/books/foundations/EvansGariepy2015.pdf`, Chapter 6, §6.3, Theorem 6.7, printed p. 267 (PDF p. 283), with its proof pp. 268–270. Bibliography key `evansgariepy2015` identifies this edition. The theorem assumes a finite, everywhere-defined convex function f : R^n → R; n is a fixed Euclidean dimension. Every center x ∈ R^n and radius r > 0 is universally quantified. The source uses closed balls B(x,r), Euclidean norms, Lebesgue measure, and normalized integral averages. Its constants depend on n only, never f, x, r, or the evaluation point.

Part (ii), second inequality, bounds the essential supremum of |Df| on B(x,r/2) by C(n)/r times the average of |f| over B(x,r). Part (i) supplies local Lipschitz continuity; differentiability exists almost everywhere. The proof first uses a supporting hyperplane at each differentiability point; thus the derivative formulation must quantify over points where the derivative exists, without assigning a derivative at nondifferentiability points. The explicit quantifier order is ∀ n, ∃ C(n), ∀ convex f, ∀ x, ∀ r>0, with pointwise differentiated readings additionally quantifying z in the half ball and its actual derivative.

## Binder and hypothesis table

The actual production signature at `lean/AnalysisBase/Convex/ConvexGradientBound.lean:240` and the independent challenge at `Challenges/AnalysisBase/Convex/ConvexGradientBound.lean:39` agree. No project-defined structure or bundle occurs in their statement closure; `EuclideanSpace`, continuous linear maps, `ConvexOn`, and `HasFDerivAt` are upstream definitions.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ`, positive-dimensional Euclidean case | source | The dimension of R^n in Theorem 6.7. |
| `n = 0`, included by the same binder | ruled | plan.md section 14 permits explicit Euclidean settings; the harmless zero-dimensional extension is proved below. |
| `∃ C : ℝ` | source | Dimension-only constant in Theorem 6.7(ii). |
| `0 ≤ C` | source | The estimate's constant can be enlarged to a nonnegative constant without changing its dependence. |
| `∀ f : EuclideanSpace ℝ (Fin n) → ℝ` | source | Every finite real-valued convex function on R^n. |
| `ConvexOn ℝ univ f` | source | Exactly global convexity from Definition 6.3. |
| `∀ x : EuclideanSpace ℝ (Fin n)` | source | Every center. |
| `∀ r : ℝ` | source | Every radius. |
| `0 < r` | standing | Nondegenerate ball convention needed for the displayed average and radius denominator. |
| `∀ z : EuclideanSpace ℝ (Fin n)` | source | Every evaluation point for the differentiated bound. |
| `z ∈ closedBall x (r / 2)` | source | The inner ball in Theorem 6.7(ii), including its boundary. |
| `∀ f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ` | typing | Names the genuine derivative and represents it as a continuous linear functional. |
| `HasFDerivAt f f' z` | source | Restricts the derivative statement to points of actual differentiability, as the source gradient assertion requires. |
| `y` in the average over `closedBall x r` | source | Lebesgue integration variable on the full ball. |

## Source against note; note against Lean

The source prints an essential-supremum bound. The note explicitly calls this the derivative form and explains recovery of the essential-supremum assertion by Rademacher's theorem. Thus it does not advertise an inequality involving a nonexistent classical derivative at a corner. The pointwise formulation at every actual differentiability point is mathematically equivalent to the source estimate for this purpose, as justified below. The title, Statement, and displayed signature all quantify only real scalar convex functions on Euclidean space, with exactly r/2 and r, correct norm and absolute value, and no extra boundedness or integrability hypothesis. The challenge has the same quantifier order and conclusion; no weaker helper statement replaces it.

The constant is chosen after n and before f, its convexity proof, x, r, z, and f'. Consequently it can depend only on n. The theorem does not choose a separate constant for each function or ball. Nonnegativity imposes no source restriction, since increasing C preserves the bound.

## Independent proof sketch and edge cases

The source's local Lipschitz theorem and its essential gradient bound imply the same Lipschitz bound on the open half ball: mollify inside that ball, use the gradient bound for the smooth approximants, integrate along segments, and pass to the locally uniform limit. Continuity extends the bound to its closure. For a derivative point z on the boundary, apply the estimate with radius r+ε at the same center. Now z is interior to the larger half ball, so the operator norm of the actual derivative is at most C/(r+ε) times the average on B(x,r+ε). Let ε decrease to zero. Convex f is continuous and bounded on a fixed larger compact ball; dominated convergence and the positive finite volume of B(x,r) give the stated bound. This also proves that passing from the essential bound to every actual derivative point is justified, not an unsupported strengthening.

For n=0, Euclidean space is a singleton with zero tangent space and Lebesgue/Haar volume one. Every continuous linear functional from it is zero, every positive-radius ball is that singleton, and the inequality is 0≤C|f|/r. Choosing C=0 proves the added degenerate case. This is the independent proof required for the section 14 row.

## Definitions, vacuity, junk values, readability, and known traps

`HasFDerivAt` is an actual limit property, not the total function `fderiv`, so the estimate cannot be made true by a fallback derivative at a nondifferentiability point. For example f(z)=|z| in one dimension has no derivative witness at zero; the theorem still applies at every nonzero point. Constant and quadratic convex functions supply nonvacuous examples; for f=0 the derivative witness is the zero map everywhere. No Lean witness was newly compiled.

The average is the ordinary normalized Bochner integral: Mathlib's `setAverage_eq` identifies it with `(volume.real B)⁻¹ * ∫_B |f|`. Finite convex functions on all of R^n are continuous; |f| is integrable on every compact ball; and r>0 gives strictly positive, finite ball volume, also for n=0. Both potential junk mechanisms (nonintegrable Bochner integral and division by zero) are therefore excluded. The norm on continuous linear functionals is the Euclidean dual norm, equal to the gradient norm. These definitions have the intended body and carrier; no representative choice or arbitrary fallback is used.

Every condition translates directly into standard mathematical language. There is no restricted-support density claim, no identification of the dual of L∞ with L¹, no unjustified vector-target assertion, and no weak compactness inference from an L¹ bound. This is the quantitative gradient result, not merely local boundedness.

Verdict: PASS — the note and challenge faithfully express the derivative form of the source estimate, with the correct uniform constant and genuine derivative/integral semantics.

## Mechanical warnings and audit scope

The root auditor ran `python3 tools/mfg.py coherence` read-only for this audit. It reported no warning attached to this declaration and no parameter-free `Prop` definition in its statement closure. The run did report repository-wide generated-book/status drift, unrelated GPSM task warnings, and an aggregate backlog of upstream declarations without notes. Those do not add a mathematical premise to this statement. No build was run, and this is a fidelity comparison, not a new claim of kernel verification. No other system's comparison or seeded-test answers were read.
