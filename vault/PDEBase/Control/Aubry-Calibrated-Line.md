---
type: "theorem"
title: "Calibrated curves on $\\mathbb{R}$ through points of the projected Aubry set"
summary: "For a periodic Tonelli Lagrangian L, c = H̄(0) and y in the projected Aubry set, there is a C¹ curve γ on R with γ(0) = y and S(γ(t), y) = −S(y, γ(t)) = ∫₀ᵗ (L(γ, γ') + c) ds, calibrated by every Lipschitz periodic subsolution u, and every such u is differentiable at y with Du(y) = D_vL(y, γ'(0)) = D_xS(y, y)."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: ["Remark 7.47 of Tran", "two-sided minimizer"]
lean: ["PDEBase.Control.exists_calibrated_line_aubry"]
challenge: "Challenges.PDEBase.Control.AubryLagrangian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-REM-7-47-CALIBRATED-LINE"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Let $S$ be the [[Periodic-Metric-Subsolution]] of $H$ at level $c$, and let $y$ be in the [[Projected-Aubry-Set]] of $H$ at level $c$. Then there is a $C^1$ curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ with $\gamma(0) = y$ such that:

1. for every $t \in \mathbb{R}$,
$$
S(\gamma(t), y) = -S(y, \gamma(t)) = \int_0^t \bigl(L(\gamma(s), \gamma'(s)) + c\bigr)\, ds ;
$$
2. for every $u$ among the [[Periodic-Lipschitz-Subsolutions]] of $H(x, Du) = c$: $\gamma$ is a [[Calibrated-Curve]] for $u$ and $L + c$ on $\mathbb{R}$, $u$ is differentiable at $y$, and
$$
Du(y) = D_v L(y, \gamma'(0)) = D_x S(y, y),
$$
with $D_v L$ the velocity gradient of [[Lagrangian-Gradients]], a map on the Euclidean space $\mathbb{R}^n$ of [[Velocity-Path]] and $D_x S(y, y)$ the gradient of $x \mapsto S(x, y)$ at $y$.

## Why it matters

Through every point of the Aubry set passes a two-sided minimizer, a curve calibrated on all of $\mathbb{R}$, and all subsolutions at the critical level have the same gradient on the Aubry set, determined by the velocity of that curve. This is the rigidity behind the graph property of the Aubry set and the uniqueness of solutions prescribed on it ([[Aubry-Set-Comparison]]).

## Proof idea

The curve is the one built in the proof of [[Periodic-Metric-Subsolution-Differentiable-On-Aubry]], which gives part 1. For a subsolution $u$, $u(y) - u(\gamma(t)) \le S(y, \gamma(t))$ and $u(\gamma(t)) - u(y) \le S(\gamma(t), y)$ (definition of $S$, and [[Periodic-Metric-Subsolution-Action-Formula]]), and with part 1 both inequalities become equalities: $u(\gamma(t)) - u(y) = \int_0^t (L + c)$ for all $t$, which is the calibration of $\gamma$ by $u$ on $\mathbb{R}$. Then [[Calibrated-Curve-Differentiability]] at $t = 0$ gives $Du(y) = D_v L(y, \gamma'(0))$, and the same for $u = S(\cdot, y)$.

## Fidelity

1. Tran (2021), Remark 7.47, label `remark:two-sided min`, `chapter-weakkam.tex`, lines 2069–2097, with the display `eq: diff in Aubry 3` of the proof of Proposition 7.46 (lines 2052–2055).
2. Differences from the book:
   - The remark is stated because it makes precise claims: the existence of the two-sided curve with `eq: diff in Aubry 3`, the calibration by every subsolution, and the equality of gradients. "Two-sided minimizer" is stated as calibration on $\mathbb{R}$ (which implies minimality of the action between any two times).
   - The book's level $\overline{H}(0)$ is a [[Cell-Constant]] $c$ at $0$ (owner's decision 2 of 13 December 2026). Curves and points of $\mathbb{T}^n$ are lifts to $\mathbb{R}^n$; the book's subsolutions $u \in \mathrm{Lip}(\mathbb{T}^n)$ of `eq: cell 0 maximal sub` are the [[Periodic-Lipschitz-Subsolutions]] at level $c$.
   - The book assumes `eq: H weak KAM` of $H$; the library assumes the Tonelli conditions of $L$.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$ and $c = 0$, $\gamma \equiv y$ works and the only subsolutions are constants, with gradient $0 = D_v L(y, 0)$. The integrals are of continuous functions of $s$, since $\gamma$ is $C^1$, so no junk value arises.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement. The remark applies Theorem 7.6, stated for solutions, to subsolutions; that is a gap in the argument, closed by [[Calibrated-Curve-Differentiability]], and not a misprint of the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.AubryLagrangian`

**Lean:** `PDEBase.Control.exists_calibrated_line_aubry`, in `PDEBase.Control.AubryLagrangian`

```lean
PDEBase.Control.exists_calibrated_line_aubry {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant (PDEBase.Control.hamOfTonelli L) 0 c)
  {y : EuclideanSpace ℝ (Fin n)}
  (hy : y ∈ PDEBase.HamiltonJacobi.projectedAubrySet (PDEBase.Control.hamOfTonelli L) c) :
  ∃ γ,
    ContDiff ℝ 1 γ ∧
      γ 0 = y ∧
        (∀ (t : ℝ),
            PDEBase.HamiltonJacobi.periodicMetricSubsolution (PDEBase.Control.hamOfTonelli L) c
                  (γ t) y =
                ∫ (s : ℝ) in 0..t, L (γ s) (deriv γ s) + c ∧
              PDEBase.HamiltonJacobi.periodicMetricSubsolution (PDEBase.Control.hamOfTonelli L) c y
                  (γ t) =
                -∫ (s : ℝ) in 0..t, L (γ s) (deriv γ s) + c) ∧
          ∀
            u ∈
              PDEBase.HamiltonJacobi.periodicLipschitzSubsolutions (PDEBase.Control.hamOfTonelli L)
                c,
            PDEBase.Control.IsCalibratedOn L c u γ Set.univ ∧
              DifferentiableAt ℝ u y ∧
                gradient u y = PDEBase.Control.DvL L y (deriv γ 0) ∧
                  gradient u y =
                    gradient
                      (fun x =>
                        PDEBase.HamiltonJacobi.periodicMetricSubsolution
                          (PDEBase.Control.hamOfTonelli L) c x y)
                      y
```

**Proof record:** [[Aubry-Calibrated-Line.proof]]

## Lean dependencies

- [[Calibrated-Curve]]
- [[Cell-Constant]]
- [[Lagrangian-Gradients]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Periodic-Metric-Subsolution]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Projected-Aubry-Set]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Velocity-Path]]
<!-- generated:end -->
