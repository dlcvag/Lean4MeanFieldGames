---
type: "theorem"
title: "Functions with essentially bounded weak gradient have a Lipschitz representative"
summary: "A locally integrable function on $\\mathbb{R}^n$ whose weak gradient has Euclidean norm at most $L$ almost everywhere agrees almost everywhere with an $L$-Lipschitz function."
tags: ["analysis", "sobolev-spaces", "weak-derivative", "lipschitz"]
aliases: []
lean: ["AnalysisBase.Sobolev.bounded_weak_gradient_lipschitz"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzWeak"
sources: ["evansgariepy2015", "evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$ and $L \ge 0$. Suppose $u \in L^1_{\mathrm{loc}}(\mathbb{R}^n)$ and $g \in L^1_{\mathrm{loc}}(\mathbb{R}^n; \mathbb{R}^n)$ satisfy $\Vert g(x) \Vert_2 \le L$ for almost every $x \in \mathbb{R}^n$, and
$$
\int_{\mathbb{R}^n} u(x) \, \partial_i \varphi(x) \, dx = -\int_{\mathbb{R}^n} g_i(x) \, \varphi(x) \, dx
$$
for every $i \in \{1, \dots, n\}$ and every compactly supported $\varphi \in C^1(\mathbb{R}^n)$. Then there exists an $L$-Lipschitz function $v : \mathbb{R}^n \to \mathbb{R}$ (with respect to the Euclidean norm) such that $u = v$ almost everywhere on $\mathbb{R}^n$.

## Why it matters

This converse to Rademacher's theorem shows that $W^{1,\infty}$ regularity implies Lipschitz continuity (up to modification on a null set), a standard step in passing from weak gradient bounds to classical Lipschitz estimates for solutions of elliptic and Hamilton–Jacobi equations.

## Proof idea

Convolve $u$ with a standard sequence of normalized smooth bump mollifiers $\eta_k$ of radius $1 / (k + 1)$. Using the weak-derivative identity, the gradient of each mollification $u_k = \eta_k * u$ is $\eta_k * g$, whose Euclidean norm is bounded everywhere by $L$, so each $u_k$ is $L$-Lipschitz. Since $u_k \to u$ almost everywhere (at Lebesgue points) and the family $(u_k)$ is equicontinuous, $(u_k)$ converges locally uniformly to an $L$-Lipschitz function $v$ that agrees with $u$ almost everywhere.

## Fidelity

This is Evans and Gariepy (2015), §4.2.3, Theorem 4.5 (second half), printed p. 155, and Evans (2010), §5.8.2, Theorem 4 (second half), printed p. 294, stated globally on $\mathbb{R}^n$ with the sharp Lipschitz constant $L$ matching the essential supremum bound on the Euclidean norm of $g$.

Vacuity check: since $u$ and $g$ are `LocallyIntegrable` and every test function $\varphi$ is `ContDiff ℝ 1` with compact support, `fderiv ℝ φ` is the genuine derivative and both sides of `hweak` are integrals of integrable functions; any smooth $L$-Lipschitz function (such as a linear functional of norm $\le L$) satisfies all hypotheses.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzWeak`

**Lean:** `AnalysisBase.Sobolev.bounded_weak_gradient_lipschitz`, in `AnalysisBase.Sobolev.LipschitzWeak`

```lean
AnalysisBase.Sobolev.bounded_weak_gradient_lipschitz {n : ℕ} {L : NNReal}
  {u : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  (hu : MeasureTheory.LocallyIntegrable u MeasureTheory.volume)
  (hg : MeasureTheory.LocallyIntegrable g MeasureTheory.volume)
  (hbdd : ∀ᵐ (x : EuclideanSpace ℝ (Fin n)), ‖g x‖ ≤ ↑L)
  (hweak :
    ∀ (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          ∫ (x : EuclideanSpace ℝ (Fin n)), u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
            -∫ (x : EuclideanSpace ℝ (Fin n)), (g x).ofLp i * φ x) :
  ∃ v, LipschitzWith L v ∧ u =ᵐ[MeasureTheory.volume] v
```

**Proof record:** [[Bounded-Weak-Gradient-Lipschitz.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
