# Fidelity comparison: Convex-Local-Lipschitz-Average-Bound

Auditor: codex. Date: 2026-11-24. Independent comparison; no other system's comparison was read.

## Source premises reconstructed before reading the Lean

I located the source using citation metadata and source-locator lines only. The premises below were written before opening the complete note, the Lean statement, or its challenge.

The checked source is `literature/books/foundations/EvansGariepy2015.pdf`, Chapter 6, §6.3, Theorem 6.7, printed p. 267 (PDF p. 283), with its proof pp. 268–270. Bibliography key `evansgariepy2015` identifies this edition. The theorem assumes a finite, everywhere-defined convex function f : R^n → R; n is a fixed Euclidean dimension. Every center x ∈ R^n and radius r > 0 is universally quantified. The source uses closed balls B(x,r), Euclidean norms, Lebesgue measure, and normalized integral averages. Its constants depend on n only, never f, x, r, or the evaluation point.

Parts (i) and (ii) say f is locally Lipschitz and bound the essential supremum of its gradient on every half ball by C(n)/r times the average over the full ball. The associated Lipschitz formulation has quantifier order ∀ n, ∃ C(n), ∀ convex f, ∀ x, ∀ r>0, ∀ y,z in B(x,r/2). Its numerical bound is uniform over both points. This follows from the essential gradient bound by mollification and integration along segments, followed by continuity up to the closed-ball boundary. No differentiability hypothesis on f is stated.

## Binder and hypothesis table

The production signature at `lean/AnalysisBase/Convex/ConvexGradientBound.lean:224` agrees with `Challenges/AnalysisBase/Convex/ConvexGradientBound.lean:27`. No project-defined bundle or structure occurs in the statement closure.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ`, positive-dimensional Euclidean case | source | Dimension of the source's R^n. |
| `n = 0`, included by the dimension binder | ruled | plan.md section 14 permits explicit Euclidean settings; the singleton case is proved below. |
| `∃ C : ℝ` | source | Theorem 6.7(ii)'s constant depending only on dimension. |
| `0 ≤ C` | source | An equivalent nonnegative choice of the source constant. |
| `∀ f : EuclideanSpace ℝ (Fin n) → ℝ` | source | Every finite real-valued function on R^n. |
| `ConvexOn ℝ univ f` | source | Global convexity from Definition 6.3. |
| `∀ x : EuclideanSpace ℝ (Fin n)` | source | Universal center of the ball. |
| `∀ r : ℝ` | source | Universal radius. |
| `0 < r` | standing | A nondegenerate ball, giving a meaningful average and 1/r. |
| `y` bound inside the ball average | source | Lebesgue integration variable on B(x,r). |
| First point quantified by `LipschitzOnWith` | source | First arbitrary point in the Lipschitz inequality. |
| First point belongs to `closedBall x (r / 2)` | source | The half-radius ball. |
| Second point quantified by `LipschitzOnWith` | source | Second arbitrary point in the Lipschitz inequality. |
| Second point belongs to `closedBall x (r / 2)` | source | The same half-radius ball. |

## Source against note; note against Lean

The source's theorem combines local Lipschitz regularity with an essential-supremum bound on the gradient. The note explicitly names the Lipschitz form of its second inequality. This is an equivalent quantitative formulation on a convex ball, not a different theorem with stronger hypotheses. The source convention B(x,r) is a closed ball, verified also in its §1.5 notation; the formal use of `closedBall` is correct. The radii, absolute value in the average, Euclidean distance, and factor 1/r all match. The note claims no differentiability assumption, and none appears in Lean.

The constant C is existential immediately after n and universally controls every f, x, r, and every pair of evaluation points. It therefore depends on n only. `Real.toNNReal` converts the displayed bound to a nonnegative real; it cannot silently clamp a negative proposed Lipschitz constant because C≥0, r>0, and the integral of |f| is nonnegative.

## Independent proof sketch and edge cases

Let K=C(n)/r times the average on B(x,r). By Theorem 6.7(i), f is locally Lipschitz, so its distributional gradient agrees almost everywhere with its classical gradient. Part (ii) bounds this gradient by K on the half ball. Mollify f on any compact subball of its interior: the mollified gradient is bounded by K, so integration along line segments gives |fε(y)−fε(z)|≤K|y−z|. Passing to f and then to boundary points by continuity proves the closed-ball Lipschitz bound. Conversely this Lipschitz estimate bounds every derivative at interior points, hence the essential supremum, recovering the printed formulation. This supplies the equivalence argument rather than treating a named variant as automatically faithful.

For n=0 the domain consists of one point, all distances are zero, and every function is 0-Lipschitz. The positive-radius ball has volume one. Choose C=0; this proves the harmless section 14 extension without relying on any junk measure convention.

## Definitions, vacuity, junk values, readability, and known traps

Upstream `LipschitzOnWith K f S` says for all y,z∈S, the distance of f(y) and f(z) is at most K times the distance of y and z. Since f is scalar-valued, this is exactly the absolute-difference inequality in the note. The normalized average is defined by scaling the restricted measure and equals `(volume.real B)⁻¹ * ∫_B |f|`. Global finite convexity gives continuity, compact-ball integrability, and the positive-radius finite-dimensional ball has positive finite volume. Thus the displayed average is genuine; neither the nonintegrable-integral fallback nor division by zero can explain the result. The carrier is explicit finite-dimensional real Euclidean space, and definitions use no representative or arbitrary choice.

The hypotheses are satisfied by constants, linear functionals and nonnegative quadratic forms. For f=0 every displayed expression is zero. These examples show the family of hypotheses is nonempty; no new Lean witness was compiled. The statement is readable, has the actual quantitative bound of interest, and includes all positive radii and closed-ball boundary points. There is no Lp-exponent endpoint to omit. None of the support, L∞-duality, vector-target, or L¹-weak-compactness traps is invoked.

Verdict: PASS — the source gradient estimate and this Lipschitz formulation are equivalent, and the formal statement preserves the dimension-only constant and genuine ball average.

## Mechanical warnings and audit scope

The root auditor ran `python3 tools/mfg.py coherence` read-only for this audit. It reported no warning attached to this declaration and no parameter-free `Prop` definition in its statement closure. The run did report repository-wide generated-book/status drift, unrelated GPSM task warnings, and an aggregate backlog of upstream declarations without notes. Those do not add a mathematical premise to this statement. No build was run, and this is a fidelity comparison, not a new claim of kernel verification. No other system's comparison or seeded-test answers were read.
