---
type: "theorem"
title: "Density monotonicity and momentum convexity from coupled monotonicity"
summary: "Coupled monotonicity forces the Hamiltonian to decrease in density and to be convex in momentum, including density zero."
tags: ["mfg", "hamiltonian", "convexity"]
aliases: []
lean: ["MFG.Systems.antitone_convex_of_coupled_monotone"]
challenge: "Challenges.MFG.Systems.HamiltonianBounds"
task: "ANTITONE-CONVEX-OF-COUPLED-MONOTONE"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d$ be a nonnegative integer, let $H:\mathbb R^d\times\mathbb R\to\mathbb R$,
and let $G:\mathbb R^d\times\mathbb R\to\mathbb R^d$. Equip momentum space with
its Euclidean norm and inner product. Suppose that, for every $m\geq0$, the function
$p\mapsto H(p,m)$ is differentiable at every $p$ with gradient $G(p,m)$, and that
$m\mapsto H(p,m)$ is continuous on $[0,\infty)$ for every $p$. Assume that, for
every $p_1,p_2\in\mathbb R^d$ and $m_1,m_2\geq0$,
$$
\bigl(-H(p_1,m_1)+H(p_2,m_2)\bigr)(m_1-m_2)
+\bigl\langle m_1G(p_1,m_1)-m_2G(p_2,m_2),p_1-p_2\bigr\rangle\geq0.
$$
Then $H(p,\cdot)$ is nonincreasing on $[0,\infty)$ for every $p$, and
$H(\cdot,m)$ is convex on all of $\mathbb R^d$ for every $m\geq0$.

## Why it matters

This extracts the momentum convexity needed by [[Lagrangian-Lower-Bound]] from
the coupled monotonicity assumption used in the mean-field-game operator.

## Proof idea

Set $p_1=p_2$ to obtain density monotonicity. For a fixed positive density, set
$m_1=m_2=m$ and divide by $m$ to obtain monotonicity of the momentum gradient.
Restricting to line segments gives convexity. At density zero, pass to the limit
in the convexity inequality using continuity in density; division by $m$ is used
only when $m>0$.

## Fidelity

Source: Gomes–Üçer, *Existence and Structure for First-Order Time-Dependent
Mean-Field Games with Local Couplings*, registered `main.tex` snapshot
`892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`,
Assumption `onH.monotone` and equation `hmon`, lines 539–548, and Remark
`rmk:cxty`, lines 555–558. These are the references assigned to H1 by section 7
of `GU_EARLY_PLAN.md`; that plan assigns no separate book reference to H1.

The formal statement is the pointwise consequence at a fixed space-time point.
It retains the exact proposed H1 binders and hypotheses, with the namespace
changed to `MFG.Systems`. The density argument is real, but every hypothesis
and conclusion is restricted to nonnegative density; no property at negative
density is required. Differentiability is supplied by explicit `HasGradientAt`
evidence, and the continuity hypothesis covers density zero. This follows the
plan's density-zero recommendation rather than cancelling a zero factor.
There is no change to the mathematical conclusion.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Systems.HamiltonianBounds`

**Lean:** `MFG.Systems.antitone_convex_of_coupled_monotone`, in `MFG.Systems.HamiltonianBounds`

```lean
MFG.Systems.antitone_convex_of_coupled_monotone {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
  (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
  (hgrad :
    ∀ (p : EuclideanSpace ℝ (Fin d)) (m : ℝ), 0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p)
  (hcont : ∀ (p : EuclideanSpace ℝ (Fin d)), ContinuousOn (H p) (Set.Ici 0))
  (hmono :
    ∀ (p₁ p₂ : EuclideanSpace ℝ (Fin d)) (m₁ m₂ : ℝ),
      0 ≤ m₁ →
        0 ≤ m₂ →
          0 ≤ (-H p₁ m₁ + H p₂ m₂) * (m₁ - m₂) + inner ℝ (m₁ • G p₁ m₁ - m₂ • G p₂ m₂) (p₁ - p₂)) :
  (∀ (p : EuclideanSpace ℝ (Fin d)), AntitoneOn (H p) (Set.Ici 0)) ∧
    ∀ (m : ℝ), 0 ≤ m → ConvexOn ℝ Set.univ fun p => H p m
```

**Proof record:** [[Antitone-Convex-Of-Coupled-Monotone.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
