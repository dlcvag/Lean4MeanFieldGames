---
type: "theorem"
title: "Cylinder weak derivatives vanish almost everywhere on the zero level set"
summary: "Any weak time derivative or weak spatial derivative of a function on the space-time cylinder vanishes almost everywhere on the set where the function equals zero."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_weak_derivative_zero_on_zero_set"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderLattice"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, $T \in \mathbb{R}$, and $f : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$, and equip $\mathbb{R} \times \mathbb{T}^d$ with the [[Cylinder-Measure|cylinder measure]] $\mu_{d,T}$. Then:
- for every $g : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$ that is a [[Cylinder-Weak-Derivatives|weak time derivative]] of $f$ on $(0, T) \times \mathbb{T}^d$, we have $f(z) = 0 \implies g(z) = 0$ for $\mu_{d,T}$-almost every $z$;
- for every $i \in \{1, \dots, d\}$ and every $g : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$ that is the $i$-th [[Cylinder-Weak-Derivatives|weak spatial derivative]] of $f$ on $(0, T) \times \mathbb{T}^d$, we have $f(z) = 0 \implies g(z) = 0$ for $\mu_{d,T}$-almost every $z$.

## Why it matters

Locality of weak derivatives on level sets is essential for identifying weak derivatives of piecewise-defined functions such as $\max(u, v)$ and for proving comparison principles without assuming classical differentiability.

## Proof idea

Write $f = f^+ - f^-$. By [[Cylinder-Time-Positive-Part]] (or [[Cylinder-Space-Positive-Part]]) and linearity of weak derivatives, $f$ has the weak derivative $\mathbf{1}_{\{f > 0\}} g + \mathbf{1}_{\{f < 0\}} g$, which vanishes whenever $f(z) = 0$. Uniqueness of weak derivatives ([[Cylinder-Weak-Time-Derivative-Unique]] and [[Cylinder-Weak-Space-Derivative-Unique]]) implies that $g$ agrees $\mu_{d,T}$-almost everywhere with this function, hence vanishes almost everywhere on $\{f = 0\}$.

## Fidelity

This formalizes Evans and Gariepy (2015), Section 4.2.2, Theorem 4.4(iv), printed p. 153, on the space-time cylinder $(0, T) \times \mathbb{T}^d$. Unlike the Euclidean statement in Evans and Gariepy, which assumes $f \in W^{1,1}_{\mathrm{loc}}$, the cylinder predicate [[Cylinder-Weak-Derivatives]] assumes global $L^1(\mu_{d,T})$ integrability of $f$ and $g$.

Vacuity check: the quantifiers over $g$ are non-vacuous for any weakly differentiable $f$ (e.g. smooth functions) when $T > 0$. For $T \le 0$, $\mu_{d,T} = 0$, so the $\mu_{d,T}$-almost-everywhere conclusion holds trivially.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderLattice`

**Lean:** `AnalysisBase.Sobolev.cylinder_weak_derivative_zero_on_zero_set`, in `AnalysisBase.Sobolev.CylinderLattice`

```lean
AnalysisBase.Sobolev.cylinder_weak_derivative_zero_on_zero_set {d : ℕ} {T : ℝ}
  {f : ℝ × UnitAddTorus (Fin d) → ℝ} :
  (∀ {g : ℝ × UnitAddTorus (Fin d) → ℝ},
      AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv f g →
        ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
          f z = 0 → g z = 0) ∧
    ∀ (i : Fin d) {g : ℝ × UnitAddTorus (Fin d) → ℝ},
      AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i f g →
        ∀ᵐ (z : ℝ × UnitAddTorus (Fin d)) ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T,
          f z = 0 → g z = 0
```

**Proof record:** [[Cylinder-Weak-Derivative-Zero-On-Zero-Set.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Weak-Derivatives]]
<!-- generated:end -->
