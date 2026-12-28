---
type: "theorem"
title: "Matrix variance of a symmetric-matrix-valued function is positive semidefinite"
summary: "For a probability weight m and symmetric matrices R(x), the second moment minus the square of the mean equals the weighted integral of (R - M)^2 and is positive semidefinite."
tags: ["analysis", "linear-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.posSemidef_integral_sq_sub_sq"]
challenge: "Challenges.AnalysisBase.Convex.TraceSquareInequalities"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $(\alpha,\mu)$ be a measure space, $m:\alpha\to\mathbb R$ nonnegative with $\int m\,d\mu=1$, and $R:\alpha\to\mathbb R^{d\times d}$ with every $R(x)$ symmetric and every entry of $mR$ and of $mR^2$ integrable. Put $M=\int mR\,d\mu$ and $R_2=\int mR^2\,d\mu$, entrywise. Then
$$R_2-M^2=\int m\,(R-M)^2\,d\mu,$$
and this matrix is positive semidefinite.

## Why it matters

It is the matrix analogue of the variance identity $\operatorname{Var}=E[X^2]-E[X]^2\ge0$, used when a Hessian matrix is averaged against a probability density.

## Proof idea

Expand $m(R-M)^2=mR^2-mRM-MmR+M^2m$ and integrate, using $\int m=1$ and the definition of $M$. For positive semidefiniteness, $M$ is symmetric, so $(R-M)^2=(R-M)^{\top}(R-M)$ is positive semidefinite for every $x$, and its integral against $m\ge0$ is again.

## Fidelity

A project lemma, a standard fact. The unit cube of the formalization it comes from is replaced by an arbitrary measure space with a probability weight: integrability of the entries of $mR$ and $mR^2$ replaces continuity, and integrability of $m$ follows from $\int m=1$. Positive semidefinite is in the sense of Mathlib, so symmetry is part of the conclusion. The statement is not vacuous: $R$ constant gives $R_2-M^2=0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.TraceSquareInequalities`

**Lean:** `AnalysisBase.Convex.posSemidef_integral_sq_sub_sq`, in `AnalysisBase.Convex.TraceSquareInequalities`

```lean
AnalysisBase.Convex.posSemidef_integral_sq_sub_sq.{u_1} {α : Type u_1} [MeasurableSpace α] {d : ℕ}
  {μ : MeasureTheory.Measure α} {m : α → ℝ} (hm_nonneg : ∀ (x : α), 0 ≤ m x)
  (hm_mass : ∫ (x : α), m x ∂μ = 1) {R : α → Matrix (Fin d) (Fin d) ℝ}
  (hR_symm : ∀ (x : α), (R x).IsSymm)
  (hR_int : ∀ (i j : Fin d), MeasureTheory.Integrable (fun x => m x * R x i j) μ)
  (hRR_int : ∀ (i j : Fin d), MeasureTheory.Integrable (fun x => m x * (R x * R x) i j) μ) :
  have M := Matrix.of fun i j => ∫ (x : α), m x * R x i j ∂μ;
  have R2 := Matrix.of fun i j => ∫ (x : α), m x * (R x * R x) i j ∂μ;
  have diff2 := Matrix.of fun i j => ∫ (x : α), m x * ((R x - M) * (R x - M)) i j ∂μ;
  R2 - M * M = diff2 ∧ (R2 - M * M).PosSemidef
```

**Proof record:** [[Matrix-Variance-Positive-Semidefinite.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
