---
type: "theorem"
title: "Lagrangian lower bound from Hamiltonian growth"
summary: "Momentum convexity and two-sided Hamiltonian growth give coercive lower growth for the Legendre energy."
tags: ["mfg", "hamiltonian", "convexity", "growth"]
aliases: []
lean: ["MFG.Systems.lagrangian_lower_bound"]
challenge: "Challenges.MFG.Systems.HamiltonianBounds"
task: "LAGRANGIAN-LOWER-BOUND"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

For every nonnegative integer $d$, real exponents $\alpha,\beta>1$, and real
constant $C>0$, there is a constant $C'>0$, depending only on these parameters,
with the following property. Let $H:\mathbb R^d\times\mathbb R\to\mathbb R$,
$G:\mathbb R^d\times\mathbb R\to\mathbb R^d$, and $V\geq0$. Use the Euclidean
norm and inner product on momentum space. Suppose that, for every $m\geq0$,
$H(\cdot,m)$ is convex on $\mathbb R^d$ and differentiable at every $p$, with
gradient $G(p,m)$. Assume, for every $p\in\mathbb R^d$ and $m\geq0$, that
$$
H(p,m)\leq C\bigl(\lVert p\rVert^\alpha+V\bigr)-\frac{m^{\beta-1}}{C},
\qquad
\frac{\lVert p\rVert^\alpha}{C}-C\bigl(m^{\beta-1}+V\bigr)\leq H(p,m).
$$
Then, for every $p\in\mathbb R^d$ and $m\geq0$,
$$
\frac{\lVert p\rVert^\alpha+m^{\beta-1}}{C'}-C'V
\leq \langle G(p,m),p\rangle-H(p,m).
$$
The same $C'$ works for every admissible $H,G,V,p,m$.

## Why it matters

This provides the positive momentum and density terms needed in coercivity
estimates for the mean-field-game variational inequality. Its convexity and
upper-bound hypotheses are supplied by [[Antitone-Convex-Of-Coupled-Monotone]]
and [[Upper-Bound-Of-Gradient-Growth]].

## Proof idea

For $0<\theta<1$, the supporting-plane inequality at $p$, evaluated at
$\theta p$, bounds $(1-\theta)(\langle G(p,m),p\rangle-H(p,m))$ below by
$\theta H(p,m)-H(\theta p,m)$. Apply the lower bound at $p$ and the upper
bound at $\theta p$. The resulting coefficients of $\lVert p\rVert^\alpha$
and $m^{\beta-1}$ are respectively $\theta/C-C\theta^\alpha$ and
$1/C-\theta C$. Both are positive for a sufficiently small positive $\theta$,
since $\alpha>1$. Enlarge a final positive constant to bound the reciprocal
of both coefficients and the potential coefficient.

## Fidelity

Source: Gomes–Üçer, *Existence and Structure for First-Order Time-Dependent
Mean-Field Games with Local Couplings*, registered `main.tex` snapshot
`892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`,
equation `dphdotp-minus-h.lower.bound`, lines 631–634. The source lower
Hamiltonian bound is `eq:assH.lower.simple`, line 616; the improved upper
bound is `res:H.upper.simple`, lines 626–630. These are the references assigned
to H3 by section 7 of `GU_EARLY_PLAN.md`; that plan assigns no separate book
reference to H3.

The formal statement retains the exact proposed H3 binders and hypotheses,
with the namespace changed to `MFG.Systems`. It isolates the pointwise
convexity and growth argument: coupled monotonicity and gradient growth are
used upstream to obtain its hypotheses. The two input bounds use one common
positive constant, which may first be enlarged. The output constant is
quantified before $H,G,V,p,m$, as recommended by the plan. Both $m=0$ and
$V=0$ are included. Explicit `HasGradientAt` evidence makes $G$ the actual
momentum gradient. No condition on negative density is imposed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Systems.HamiltonianBounds`

**Lean:** `MFG.Systems.lagrangian_lower_bound`, in `MFG.Systems.HamiltonianBounds`

```lean
MFG.Systems.lagrangian_lower_bound {d : ℕ} {α β C : ℝ} (hα : 1 < α) (hβ : 1 < β) (hC : 0 < C) :
  ∃ C',
    0 < C' ∧
      ∀ (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (V : ℝ),
        0 ≤ V →
          (∀ (p : EuclideanSpace ℝ (Fin d)) (m : ℝ),
              0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p) →
            (∀ (m : ℝ), 0 ≤ m → ConvexOn ℝ Set.univ fun p => H p m) →
              (∀ (p : EuclideanSpace ℝ (Fin d)) (m : ℝ),
                  0 ≤ m → H p m ≤ C * (‖p‖ ^ α + V) - m ^ (β - 1) / C) →
                (∀ (p : EuclideanSpace ℝ (Fin d)) (m : ℝ),
                    0 ≤ m → ‖p‖ ^ α / C - C * (m ^ (β - 1) + V) ≤ H p m) →
                  ∀ (p : EuclideanSpace ℝ (Fin d)) (m : ℝ),
                    0 ≤ m → (‖p‖ ^ α + m ^ (β - 1)) / C' - C' * V ≤ inner ℝ (G p m) p - H p m
```

**Proof record:** [[Lagrangian-Lower-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
