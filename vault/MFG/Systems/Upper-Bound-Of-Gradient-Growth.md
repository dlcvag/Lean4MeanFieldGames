---
type: "theorem"
title: "Hamiltonian upper bound from gradient growth"
summary: "The zero-momentum upper bound and momentum-gradient growth imply a uniform upper bound with a negative density term."
tags: ["mfg", "hamiltonian", "growth"]
aliases: []
lean: ["MFG.Systems.upper_bound_of_gradient_growth"]
challenge: "Challenges.MFG.Systems.HamiltonianBounds"
task: "UPPER-BOUND-OF-GRADIENT-GROWTH"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

For every nonnegative integer $d$, real exponents $\alpha,\beta>1$, and real
constant $C>0$, there is a constant $C'>0$, depending only on these parameters,
with the following property. Let $H:\mathbb R^d\times\mathbb R\to\mathbb R$,
$G:\mathbb R^d\times\mathbb R\to\mathbb R^d$, and $V\geq0$. Use the Euclidean
norm on momentum space. Suppose that, for all $p\in\mathbb R^d$ and $m\geq0$,
the function $q\mapsto H(q,m)$ is differentiable at $p$ with gradient $G(p,m)$,
and that
$$
H(0,m)\leq-\frac{m^{\beta-1}}{C}+CV,
$$
$$
\lVert G(p,m)\rVert\leq C\left(
\lVert p\rVert^{\alpha-1}
+m^{\frac{\alpha-1}{\alpha}(\beta-1)}
+V^{\frac{\alpha-1}{\alpha}}\right).
$$
Then, for every $p\in\mathbb R^d$ and $m\geq0$,
$$
H(p,m)\leq C'\bigl(\lVert p\rVert^\alpha+V\bigr)
-\frac{m^{\beta-1}}{C'}.
$$
The same $C'$ works for every admissible $H,G,V,p,m$.

## Why it matters

Together with the assumed Hamiltonian lower bound, this supplies two-sided
growth control for the nonlinear operator and an input to
[[Lagrangian-Lower-Bound]].

## Proof idea

Restrict $H(\cdot,m)$ to the segment from zero to $p$ and estimate its derivative
using the gradient-growth bound. Young's inequality separates the resulting
mixed momentum-density and momentum-potential terms. Choose the density
coefficient small enough to retain a negative multiple of $m^{\beta-1}$, and
enlarge one positive constant to cover all terms.

## Fidelity

Source: Gomes–Üçer, *Existence and Structure for First-Order Time-Dependent
Mean-Field Games with Local Couplings*, registered `main.tex` snapshot
`892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`,
equations `eq:assH.upper.simple` and `eq:assH.DpH.upper.simple`, lines 614–615,
and the derived bound `res:H.upper.simple`, lines 626–630. These are the
references assigned to H2 by section 7 of `GU_EARLY_PLAN.md`; that plan assigns
no separate book reference to H2.

The formal statement is pointwise and retains the exact proposed H2 binders
and hypotheses, with the namespace changed to `MFG.Systems`. Its new positive
constant is quantified before the Hamiltonian, gradient, potential, momentum,
and density, implementing the plan's recommendation about changing constants
while preserving uniformity in space-time applications. It allows $V=0$ and
$m=0$; no normalization $V\geq1$ is needed for this estimate. Explicit
`HasGradientAt` evidence prevents using a default value for an undefined
derivative. The real density argument is constrained only on $[0,\infty)$.
No convexity, density continuity, or behavior at negative density is assumed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Systems.HamiltonianBounds`

**Lean:** `MFG.Systems.upper_bound_of_gradient_growth`, in `MFG.Systems.HamiltonianBounds`

```lean
MFG.Systems.upper_bound_of_gradient_growth {d : ℕ} {α β C : ℝ} (hα : 1 < α) (hβ : 1 < β)
  (hC : 0 < C) :
  ∃ C',
    0 < C' ∧
      ∀ (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (V : ℝ),
        0 ≤ V →
          (∀ (p : EuclideanSpace ℝ (Fin d)) (m : ℝ),
              0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p) →
            (∀ (m : ℝ), 0 ≤ m → H 0 m ≤ -m ^ (β - 1) / C + C * V) →
              (∀ (p : EuclideanSpace ℝ (Fin d)) (m : ℝ),
                  0 ≤ m →
                    ‖G p m‖ ≤
                      C * (‖p‖ ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) + V ^ ((α - 1) / α))) →
                ∀ (p : EuclideanSpace ℝ (Fin d)) (m : ℝ),
                  0 ≤ m → H p m ≤ C' * (‖p‖ ^ α + V) - m ^ (β - 1) / C'
```

**Proof record:** [[Upper-Bound-Of-Gradient-Growth.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
