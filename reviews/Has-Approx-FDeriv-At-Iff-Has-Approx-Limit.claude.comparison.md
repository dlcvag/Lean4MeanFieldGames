# Has-Approx-FDeriv-At-Iff-Has-Approx-Limit: Claude fidelity audit

Verdict: PASS. The Lean is an exact equivalence between the project's division-free `HasApproxFDerivAt f L x` and Evans–Gariepy's Definition 6.1, phrased through `HasApproxLimit` (EG Definition 1.27). It applies the definition to the difference quotient punctured at y = x, and has no extra hypotheses. The puncture is a typing device for the 0/0 point and does not change the meaning.

Auditor: Claude (Anthropic seat). Declaration: `AnalysisBase.Lp.hasApproxFDerivAt_iff_hasApproxLimit` (`lean/AnalysisBase/Lp/ApproximateDifferentiability.lean:84`). No challenge.

## Premises from the source

Source: Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed. 2015, `literature/books/foundations/EvansGariepy2015.pdf` (pdftotext extraction).

- Definition 1.27 (p. 56): for f : ℝⁿ → ℝᵐ and l ∈ ℝᵐ, ap lim_{y→x} f(y) = l if for each ε > 0, ℒⁿ(B(x, r) ∩ {|f − l| ≥ ε}) / ℒⁿ(B(x, r)) → 0 as r → 0. Here B is the closed ball and ℒⁿ the outer measure.
- Definition 6.1 (p. 262): f is approximately differentiable at x if there is a linear L with ap lim_{y→x} |f(y) − f(x) − L(y − x)| / |y − x| = 0. The quotient is undefined at y = x, a single point, which is null for n ≥ 1.
- Theorem 6.3's proof (p. 262) unpacks this as (⋆): for each ε > 0, the set {y : |f(y) − f(x) − L(y − x)| / |y − x| > ε} has density 0 at x.
- Quantifiers: f, L, x fixed, and ε ranges over (0, ∞).

## Source against note

The note states the equivalence for a vector-valued quotient g(y) = |y − x|⁻¹ (f(y) − f(x) − L(y − x)), with g(x) := 0. Since |g(y) − 0| is EG's scalar quotient for y ≠ x, the condition "ap lim g = 0" is EG's Definition 6.1 condition, except at the one point y = x, where EG's quotient is undefined. Setting g(x) = 0 excludes x from {|g| ≥ ε} for every ε > 0, which matches EG for n ≥ 1, where a point is null anyway. Nothing is lost or added.

## Note against Lean

```lean
theorem hasApproxFDerivAt_iff_hasApproxLimit {n m : ℕ} {f} {L} {x} :
    HasApproxFDerivAt f L x ↔
      HasApproxLimit (fun y => if y = x then 0 else ‖y - x‖⁻¹ • (f y - f x - L (y - x))) x 0
```

The note matches the Lean exactly. `HasApproxLimit` (Spec) uses `ε ≤ ‖f y − l‖`, closed balls and r → 0⁺, which is EG 1.27 verbatim. `HasApproxFDerivAt` (Spec) uses `ε‖y − x‖ < ‖f y − f x − L(y − x)‖`, which is (⋆) multiplied out. Quantifying over all ε > 0 makes the strict and non-strict versions equivalent: {> ε} ⊆ {≥ ε} ⊆ {> ε/2}.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n m : ℕ` | source | ℝⁿ, ℝᵐ. For n = 0 both sides concern the single point x and are both trivially true, which is consistent |
| `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` | source | f : ℝⁿ → ℝᵐ, arbitrary |
| `L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)` | standing | EG's linear L. Continuity is automatic in finite dimension |
| `x : EuclideanSpace ℝ (Fin n)` | source | the base point |
| the branch `if y = x then 0` | typing | It avoids `0⁻¹ = 0` junk at y = x. It changes the function only at the point x, which both sides exclude |

## Constants and witnesses

None. It is a pointwise equivalence.

## Vacuity and junk values

The inverse `‖y − x‖⁻¹` is evaluated only for y ≠ x. Even without the branch, `0⁻¹ • 0 = 0`, so the branch is redundant but harmless. Neither side is trivial: for f(y) = |y|² on ℝ, L = 0 and x = 0, both hold, and for L ≠ 0 both fail.
