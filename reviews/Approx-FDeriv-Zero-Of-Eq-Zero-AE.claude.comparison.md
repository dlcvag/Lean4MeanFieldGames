# Approx-FDeriv-Zero-Of-Eq-Zero-AE: Claude fidelity audit

Verdict: PASS. The Lean states, for an arbitrary f : ℝⁿ → ℝᵐ, that for ℒⁿ-a.e. x with f(x) = 0 every approximate derivative of f at x is 0. This is the literal, unconditional content of "ap Df = 0 ℒⁿ-a.e. on {f = 0}" in Evans–Gariepy Theorem 6.3, read with ap Df as the (partial) approximate-derivative map. No hypothesis is added, nothing is vacuous, and no junk value enters. One inaccuracy in the note's prose is noted below; it does not affect the statement.

Auditor: Claude (Anthropic seat). Declaration: `AnalysisBase.Lp.ae_eq_zero_of_hasApproxFDerivAt` (`lean/AnalysisBase/Lp/ApproximateDifferentiability.lean:422`). No challenge.

## Premises from the source

Source: Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed. 2015, `literature/books/foundations/EvansGariepy2015.pdf`, read through a `pdftotext` extraction.

- Definition 1.27 (p. 56): for f : ℝⁿ → ℝᵐ (no measurability), l = ap lim_{y→x} f(y) if for each ε > 0, ℒⁿ(B(x,r) ∩ {|f − l| ≥ ε}) / ℒⁿ(B(x,r)) → 0 as r → 0. In EG, ℒⁿ is Lebesgue outer measure and B(x,r) is the closed ball.
- Definition 6.1 (p. 262): f : ℝⁿ → ℝᵐ is approximately differentiable at x if there is a linear L : ℝⁿ → ℝᵐ with ap lim_{y→x} |f(y) − f(x) − L(y − x)| / |y − x| = 0; ap Df(x) denotes that L.
- Theorem 6.3 (p. 262): "An approximate derivative is unique and, in particular, ap Df = 0 ℒⁿ-a.e. on {f = 0}." No hypothesis on f. The proof given proves only uniqueness (sector argument).
- Quantifiers: for every f, for ℒⁿ-a.e. x ∈ {f = 0}, [ap Df(x) = 0]. Since ap Df(x) is defined only where f is approximately differentiable, the unconditional reading is: for a.e. x ∈ {f = 0}, every approximate derivative L at x is 0.
- Standing: n ≥ 1 implicit; Euclidean norms.

## Source against note

The note states exactly the unconditional reading, separates it from the existence reading (which is the subject of the two companion notes), and its proof idea (outer density 1 of {f = 0} at a.e. point of it, then a sector of positive relative measure where |L(y − x)| is bounded below) is correct for arbitrary sets because Mathlib's density theorem `Besicovitch.ae_tendsto_measure_inter_div` holds for non-measurable sets with outer measure. Nothing is restricted or lost relative to this reading.

Prose inaccuracy: the Fidelity section says `HasApproxFDerivAt` is "defined outside `Spec/` and `Interface/`". It is in fact defined in `lean/AnalysisBase/Spec/Lp/Approximate.lean` (moved there, per `docs/SPEC_CHANGES.md`). This is a stale explanation of why there is no challenge, not a fidelity defect of the statement.

## Note against Lean

```lean
theorem ae_eq_zero_of_hasApproxFDerivAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    ∀ᵐ x ∂volume, f x = 0 →
      ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasApproxFDerivAt f L x → L = 0
```

`∀ᵐ x ∂volume, f x = 0 → P x` says the set {x | f x = 0 ∧ ¬P x} is volume-null (outer measure 0), which is exactly "a.e. on {f = 0}" for a possibly non-measurable zero set. The L is quantified inside the a.e. statement, so the exceptional null set does not depend on L, matching the source (where L is determined by x).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n m : ℕ` | source | ℝⁿ, ℝᵐ. The case n = 0 is admitted only because ℕ includes it; the statement is true there (volume of a point is 1, so any L : ℝ⁰ → ℝᵐ is 0 anyway) |
| `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` | source | "f : ℝⁿ → ℝᵐ", arbitrary, Euclidean norms |
| `L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)` (bound inside) | standing | EG's linear maps ℝⁿ → ℝᵐ; every linear map on a finite-dimensional space is continuous, so `→L[ℝ]` is the same class |
| hypothesis `f x = 0` (inside) | source | "on {f = 0}" |
| hypothesis `HasApproxFDerivAt f L x` (inside) | source | L is an approximate derivative (Definition 6.1); see the definition check below |

Definition used, `HasApproxFDerivAt f L x` (Spec): for every ε > 0, volume(closedBall x r ∩ {y | ε‖y − x‖ < ‖f y − f x − L(y − x)‖}) / volume(closedBall x r) → 0 as r → 0⁺. This is EG's (⋆) on p. 262 with the strict inequality and no division; for y ≠ x it is the set {|·|/|y − x| > ε}, and y = x is excluded on both sides (on EG's side it is a single null point for n ≥ 1). Quantifying over all ε > 0 makes ">" versus "≥" in Definition 1.27 immaterial (see Has-Approx-FDeriv-At-Iff-Has-Approx-Limit). Closed balls and outer measure match EG's conventions. Body, carrier and meaning agree; no arbitrary choice.

## Constants and witnesses

The conclusion has no constants. The exceptional null set depends only on f (it lies in the set of points of {f = 0} that are not points of outer density 1), as in the source.

## Vacuity and junk values

No division, integral or `fderiv`; ENNReal division in the definition has positive finite denominator for r > 0. The conclusion is non-trivial: for f = 0, it says the only approximate derivative is 0. The statement is not weaker than the source under the unconditional reading; the existence reading is handled, with an added hypothesis, in the companion notes.
