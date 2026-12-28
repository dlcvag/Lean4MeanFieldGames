---
type: "theorem"
title: "Perron's method for the Cauchy problem"
summary: "If the Perron supremum of the continuous subsolutions between u0(x) - C0 t and u0(x) + C0 t is continuous, it is a viscosity solution of the autonomous Hamilton–Jacobi equation on t > 0 and stays between the barriers."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.perronSupremum_isViscositySolution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.PerronCauchy"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $H : \mathbb{R}^d \times (\mathbb{R}^d)^* \to \mathbb{R}$, $(x, p) \mapsto H(x, p)$, be continuous on the product, let $u_0 : \mathbb{R}^d \to \mathbb{R}$ be $C^1$, and let $C_0 \ge 0$ satisfy $|H(x, Du_0(x))| \le C_0$ for all $x \in \mathbb{R}^d$. Let $\bar u = \bar u(H, u_0, C_0)$ be the [[Perron-Supremum]] of the family of [[Perron-Subsolutions]], and assume that $\bar u$ is continuous on $(0, \infty) \times \mathbb{R}^d$. Then:

1. $\bar u$ is a [[Viscosity-Solution]] of $\partial_t u + H(x, D_x u) = 0$ on $(0, \infty) \times \mathbb{R}^d$; and
2. $u_0(x) - C_0 t \le \bar u(t, x) \le u_0(x) + C_0 t$ for all $t > 0$ and all $x \in \mathbb{R}^d$.

## Why it matters

It is the existence half of the Cauchy problem by Perron's method: one obtains a candidate solution without any approximation, as the largest subsolution below a classical supersolution. The barriers force the solution to take the initial value $u_0$ as $t \to 0^+$ at the linear rate $C_0 t$, and with a comparison principle the solution is unique. The a priori Lipschitz estimates of [[Cauchy-Lipschitz-Estimates]] are applied to it.

## Proof idea

The functions $\varphi_1 = u_0 - C_0 t$ and $\varphi_2 = u_0 + C_0 t$ are classical sub- and supersolutions, using $|H(x, Du_0(x))| \le C_0$, so $\varphi_1$ belongs to the family: the set of values defining $\bar u(z)$ is nonempty and bounded above by $\varphi_2(z)$, which gives (2) and makes $\bar u$ a genuine real-valued function with $\bar u \ge \varphi_1$. By [[Viscosity-Subsolution-Supremum]], using the continuity of $\bar u$, $\bar u$ is a viscosity subsolution. For the supersolution property one takes a $C^1$ test function with a local minimum of $\bar u - \psi$ at a point $z_0$, made strict and with $\psi(z_0) = \bar u(z_0)$. If $\bar u(z_0) = \varphi_2(z_0)$, the function $\psi$ touches the classical supersolution $\varphi_2$ from below and the inequality holds. Otherwise $\bar u(z_0) < \varphi_2(z_0)$, and if the inequality failed, $\psi + \varepsilon$ would be a strict subsolution near $z_0$; replacing $\bar u$ by the maximum of $\bar u$ and $\psi + \varepsilon$ on a small closed ball, and by $\bar u$ outside, produces a member of the family exceeding $\bar u$ at $z_0$, a contradiction.

## Fidelity

1. Tran (2021), Theorem 1.34 (Perron's method for the Cauchy problem), label `Perron method for Cauchy problem`, `chapter1-HJ.tex`, lines 1701–1714, proof lines 1727–1772; assumptions at lines 1678–1699.
2. Differences from the book:
   - **Continuity.** The printed theorem does not assume that $\bar u$ is continuous, although the book remarks that $u$ may be discontinuous, and the proof begins by assuming continuity "for simplicity" (line 1728). The Lean adds the continuity of $\bar u$ on $(0, \infty) \times \mathbb{R}^d$ as an explicit hypothesis, so it proves the case treated in the book's proof and not the printed statement (which, as the book itself indicates, would need upper and lower semicontinuous envelopes). This is a genuine weakening of the printed statement, stated in the docstring. Note that the hypothesis is on the output of the construction, so it is not checkable from the data $H$, $u_0$, $C_0$ alone; the book's remark after the theorem obtains it from a comparison principle under further assumptions.
   - **Assumptions on $H$ and $u_0$.** The book assumes $H$ is bounded and uniformly continuous on $\mathbb{R}^n \times B(0, R)$ with $\inf_x H \to \infty$ (see [[Coercive-Static-Hamiltonian]]) and $u_0 \in C^1$ with finite $C^1$ norm, and deduces $|H(x, Du_0(x))| \le C_0$ for some $C_0 > 0$. The Lean assumes only that $H$ is continuous, that $u_0 \in C^1$ and that the bound $|H(x, Du_0(x))| \le C_0$ holds for the given $C_0 \ge 0$. Coercivity, uniform continuity and boundedness of $u_0$ and $Du_0$ are not used. The Lean is therefore more general in these respects.
   - **Domain and initial condition.** The book defines $u$ on $\mathbb{R}^n \times [0, \infty)$ and concludes that $u$ is a viscosity solution of its Cauchy problem (the displayed system at lines 1662–1668), which includes the initial condition $u(x, 0) = u_0(x)$. The Lean differs: its conclusions concern $t > 0$ only, namely the equation on $(0, \infty) \times \mathbb{R}^d$ and the barrier inequalities, and it does not assert the initial condition. The barriers (2) give $|\bar u(t, x) - u_0(x)| \le C_0 t$, so $\bar u(t, x) \to u_0(x)$ as $t \to 0^+$ uniformly in $x$, but the Lean neither proves nor states that $\bar u(0, x) = u_0(x)$. In fact the family places no constraint on its members at $t = 0$, so the set of values at $t = 0$ is all of $\mathbb{R}$ and the real supremum there takes its junk value $0$, which is not $u_0(x)$ in general (for $H = 0$, $u_0 = 1$, $C_0 = 0$, every member is $1$ on $t > 0$). To obtain a solution of the source Cauchy problem from the Lean statement one redefines $\bar u$ at $t = 0$ as $u_0$, which is then continuous up to $t = 0$ by the barriers. So the Lean proves the interior equation and the attainment of the initial datum at rate $C_0 t$, not the printed initial-value assertion as such.
   - **Ordering and the gradient.** The Lean orders variables $(t, x)$ and represents the gradient by a continuous linear functional. The Hamiltonian is the time-independent $(t, x, p) \mapsto H(x, p)$.
   - The book's test functions are $C^1$ on $\mathbb{R}^n \times (0, \infty)$ and the Lean's are globally $C^1$, equivalent by [[Viscosity-Smooth-Test-Equivalence]] for continuous data.
3. Vacuity check: the hypotheses are satisfiable, for example $H = 0$, $u_0 = 0$, $C_0 = 0$, where the family forces $\bar u = 0$ on $t > 0$, which is continuous and a solution. The only supremum, the one inside the Perron supremum, is over a set of reals that is nonempty and bounded above at each point with $t > 0$, by the argument above, so for $t > 0$ it is a genuine supremum: nonemptiness comes from the lower barrier being in the family, which uses $u_0 \in C^1$, continuity of $H$ and $|H(x, Du_0(x))| \le C_0$, and boundedness comes from the upper barrier in the definition of the family. The junk value $0$ of $\mathrm{sSup}$ is therefore not used, for $t > 0$. The hypothesis that $\bar u$ is continuous is a hypothesis about the output, and could in principle fail, in which case the theorem says nothing; it is not known from the statement whether it holds for given data, apart from the cases covered by the comparison principle. Derivatives: $Du_0$ is a genuine derivative since $u_0$ is $C^1$, and test-function derivatives are genuine.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement of Theorem 1.34. Row 26 (the sign of the upper barrier in Step 1 of Theorem 1.36) concerns a different item; the Lean here uses the correct barrier $u_0 + C_0 t$, as in the statement of Theorem 1.34.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.PerronCauchy`

**Lean:** `PDEBase.HamiltonJacobi.perronSupremum_isViscositySolution`, in `PDEBase.HamiltonJacobi.PerronCauchy`

```lean
PDEBase.HamiltonJacobi.perronSupremum_isViscositySolution {d : ℕ}
  {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  (hH_cont : Continuous (Function.uncurry H)) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  (hu₀ : ContDiff ℝ 1 u₀) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
  (hH_u₀ : ∀ (x : EuclideanSpace ℝ (Fin d)), |H x (fderiv ℝ u₀ x)| ≤ C₀)
  (hu_cont : ContinuousOn (PDEBase.HamiltonJacobi.perronSupremum H u₀ C₀) (Set.Ioi 0 ×ˢ Set.univ)) :
  PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0) (fun x x_1 p => H x_1 p)
      (PDEBase.HamiltonJacobi.perronSupremum H u₀ C₀) ∧
    ∀ z ∈ Set.Ioi 0 ×ˢ Set.univ,
      u₀ z.2 - C₀ * z.1 ≤ PDEBase.HamiltonJacobi.perronSupremum H u₀ C₀ z ∧
        PDEBase.HamiltonJacobi.perronSupremum H u₀ C₀ z ≤ u₀ z.2 + C₀ * z.1
```

**Proof record:** [[Perron-Cauchy-Viscosity-Solution.proof]]

## Lean dependencies

- [[Perron-Supremum]]
- [[Viscosity-Solution]]
<!-- generated:end -->
