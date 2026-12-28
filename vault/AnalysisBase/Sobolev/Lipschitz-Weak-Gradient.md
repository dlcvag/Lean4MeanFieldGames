---
type: "theorem"
title: "Lipschitz functions have essentially bounded weak gradients"
summary: "Every $L$-Lipschitz function on $\\mathbb{R}^n$ is differentiable almost everywhere and its classical gradient is its weak gradient, with Euclidean norm at most $L$ almost everywhere."
tags: ["analysis", "sobolev-spaces", "weak-derivative", "lipschitz"]
aliases: []
lean: ["AnalysisBase.Sobolev.lipschitz_weak_gradient"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzWeak"
sources: ["evansgariepy2015", "evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$, let $L \ge 0$, and let $u : \mathbb{R}^n \to \mathbb{R}$ be $L$-Lipschitz with respect to the Euclidean norm. Then:

1. $u$ is differentiable almost everywhere on $\mathbb{R}^n$ with respect to Lebesgue measure.
2. $u$ is locally integrable on $\mathbb{R}^n$.
3. The classical gradient $Du(x) = (\partial_1 u(x), \dots, \partial_n u(x)) \in \mathbb{R}^n$ is locally integrable on $\mathbb{R}^n$ and satisfies $\Vert Du(x) \Vert_2 \le L$ for almost every $x \in \mathbb{R}^n$.
4. For every $i \in \{1, \dots, n\}$ and every compactly supported $\varphi \in C^1(\mathbb{R}^n)$,
   $$
   \int_{\mathbb{R}^n} u(x) \, \partial_i \varphi(x) \, dx = -\int_{\mathbb{R}^n} \partial_i u(x) \, \varphi(x) \, dx.
   $$

## Why it matters

This is the forward direction of the equivalence between Lipschitz functions and $W^{1,\infty}_{\mathrm{loc}}$ functions, connecting Rademacher's differentiability theorem with weak derivatives in PDEs and Hamilton–Jacobi equations.

## Proof idea

Rademacher's theorem (`LipschitzWith.ae_differentiableAt`) gives almost-everywhere differentiability of $u$, and the operator norm of the Fréchet derivative is bounded by $L$ at every point of differentiability, yielding $\Vert Du(x) \Vert_2 \le L$ almost everywhere and local integrability of $Du$. Integrating by parts along lines parallel to the $i$-th coordinate axis (via Fubini's theorem and the one-dimensional fundamental theorem of calculus for Lipschitz functions) gives the weak-derivative identity against every $\varphi \in C_c^1(\mathbb{R}^n)$.

## Fidelity

This is Evans and Gariepy (2015), §4.2.3, Theorem 4.5 (first half), printed p. 155, and Evans (2010), §5.8.2, Theorem 4 (first half), printed p. 294, stated globally on $\mathbb{R}^n$ (the local open-set version is `AnalysisBase.Sobolev.local_lipschitz_iff_local_bounded_weak_gradient`). The Lean statement explicitly includes almost-everywhere differentiability and the sharp Euclidean norm bound $\Vert Du(x) \Vert_2 \le L$ almost everywhere.

Vacuity check: `fderiv ℝ u x` is asserted to be the genuine derivative almost everywhere by the first conjunct `∀ᵐ x ∂volume, DifferentiableAt ℝ u x`, so the integrand in the weak-derivative identity is not relying on the zero default of `fderiv`; `φ` is `ContDiff ℝ 1` with compact support, so `fderiv ℝ φ x` is the genuine derivative and both `u * ∂_i φ` and `∂_i u * φ` are integrable on $\mathbb{R}^n$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzWeak`

**Lean:** `AnalysisBase.Sobolev.lipschitz_weak_gradient`, in `AnalysisBase.Sobolev.LipschitzWeak`

```lean
AnalysisBase.Sobolev.lipschitz_weak_gradient {n : ℕ} {L : NNReal} {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu : LipschitzWith L u) :
  (∀ᵐ (x : EuclideanSpace ℝ (Fin n)), DifferentiableAt ℝ u x) ∧
    MeasureTheory.LocallyIntegrable u MeasureTheory.volume ∧
      MeasureTheory.LocallyIntegrable
          (fun x => WithLp.toLp 2 fun i => (fderiv ℝ u x) (EuclideanSpace.single i 1))
          MeasureTheory.volume ∧
        (∀ᵐ (x : EuclideanSpace ℝ (Fin n)),
            ‖WithLp.toLp 2 fun i => (fderiv ℝ u x) (EuclideanSpace.single i 1)‖ ≤ ↑L) ∧
          ∀ (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
            ContDiff ℝ 1 φ →
              HasCompactSupport φ →
                ∫ (x : EuclideanSpace ℝ (Fin n)), u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
                  -∫ (x : EuclideanSpace ℝ (Fin n)),
                      (fderiv ℝ u x) (EuclideanSpace.single i 1) * φ x
```

**Proof record:** [[Lipschitz-Weak-Gradient.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
