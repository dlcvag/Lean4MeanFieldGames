---
type: "theorem"
title: "Unique optimizer and inverse derivatives of a Euclidean conjugate"
summary: "Differentiable strictly convex coercive Hamiltonians have differentiable strictly convex conjugates and unique optimizers."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.conjugate_optimizer"]
challenge: "Challenges.AnalysisBase.Convex.ConjugateOptimizer"
task: "CONJUGATE-OPTIMIZER"
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $d\in\mathbb N$, $r>1$, $C>0$, and let $H:\mathbb R^d\to\mathbb R$ be differentiable and strictly convex on all of $\mathbb R^d$. Suppose
$$C^{-1}\lVert x\rVert^r-C\le H(x)\qquad(x\in\mathbb R^d).$$
The real-valued [[Fenchel-Conjugate]] $H^*$ is strictly convex on $\mathbb R^d$. For each $p\in\mathbb R^d$, there is a unique $x$ satisfying
$$H^*(p)=\langle p,x\rangle-H(x),\qquad DH(x)=\langle p,\cdot\rangle,\qquad DH^*(p)=\langle x,\cdot\rangle.$$
The equality is also an equality of extended-real values, so it establishes finiteness. Derivatives are Fréchet derivatives.

## Why it matters

This identifies dual variables with primal optimizers and supplies the inverse-gradient relation used by the variational action.

## Proof idea

Coercivity gives attainment; strict convexity gives uniqueness. Maximizers vary continuously by compactness. Their supporting affine functions give a continuous subgradient field, hence the derivative of the conjugate. Equality in conjugate convexity would force one primal point to have two different derivatives.

## Fidelity

This is the whole-space statement of G4, following the plan’s owner point 3: no extension to arbitrary convex domains is asserted. Source: Rockafellar, Convex Analysis, Theorems 26.5–26.6, pp. 258–260; Gomes–Ricciardi, `final_version.tex`, lines 588–599 and 633. The Rockafellar reference is prose because no verified canonical key was supplied.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ConjugateOptimizer`

**Lean:** `AnalysisBase.Convex.conjugate_optimizer`, in `AnalysisBase.Convex.ConjugateOptimizer`

```lean
AnalysisBase.Convex.conjugate_optimizer {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ) (r C : ℝ)
  (hr : 1 < r) (hC : 0 < C) (hstrict : StrictConvexOn ℝ Set.univ H) (hdiff : Differentiable ℝ H)
  (hlower : ∀ (x : EuclideanSpace ℝ (Fin d)), C⁻¹ * ‖x‖ ^ r - C ≤ H x) :
  (StrictConvexOn ℝ Set.univ fun p =>
      (AnalysisBase.Convex.conjugate (fun x => ↑(H x)) ((innerSL ℝ) p)).toReal) ∧
    ∀ (p : EuclideanSpace ℝ (Fin d)),
      ∃! x,
        AnalysisBase.Convex.conjugate (fun y => ↑(H y)) ((innerSL ℝ) p) = ↑(inner ℝ p x - H x) ∧
          HasFDerivAt H ((innerSL ℝ) p) x ∧
            HasFDerivAt
              (fun q => (AnalysisBase.Convex.conjugate (fun y => ↑(H y)) ((innerSL ℝ) q)).toReal)
              ((innerSL ℝ) x) p
```

**Proof record:** [[Conjugate-Optimizer.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
<!-- generated:end -->
