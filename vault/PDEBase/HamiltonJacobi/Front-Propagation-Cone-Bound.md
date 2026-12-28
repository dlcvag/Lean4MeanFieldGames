---
type: "theorem"
title: "Cone bound for the front-propagation equation"
summary: "A bounded uniformly continuous viscosity subsolution of w_t - C |D w| = 0 that is nonpositive on the ball B(0, R) at time zero is nonpositive in the cone of points x with |x| < R - C t."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.viscositySubsolution_nonpos_in_cone"]
challenge: "Challenges.PDEBase.HamiltonJacobi.FiniteSpeedLemmas"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and let $C > 0$, $R > 0$. Let $w : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be bounded and uniformly continuous on $[0, R/C] \times \mathbb{R}^d$ and a [[Viscosity-Subsolution]] of $\partial_t w - C\,\|D_x w\| = 0$ on $(0, R/C) \times \mathbb{R}^d$ (the Hamiltonian is $(t, x, p) \mapsto -C\|p\|$). Suppose $w(0, x) \le 0$ for every $x$ in the open ball $B(0, R)$. Then $w(t, x) \le 0$ for all $t \in [0, R/C]$ and all $x \in B(0, R - Ct)$.

## Why it matters

Together with [[Viscosity-Subsolution-Difference]], it gives [[Finite-Speed-Of-Propagation]]: taking $w = u - v$ transfers an initial ordering on a ball to an ordering in the cone of dependence.

## Proof idea

If $t = 0$ the claim is the hypothesis. For $0 < t \le R/C$ and $\|x\| < R - Ct$, set $\varepsilon = (R - Ct - \|x\|)/2 > 0$, and let $M$ bound $w$ above (and be nonnegative). Build a $C^1$ nondecreasing cutoff $\xi$ equal to $0$ on $(-\infty, R - \varepsilon]$ and to $M$ on $[R, \infty)$, and put $\psi(s, y) = \xi(\|y\| + Cs)$. Near the origin and for small values of $\|y\| + Cs$ the function $\psi$ vanishes, and elsewhere $\|y\| + Cs \ge R - \varepsilon > 0$ so it is $C^1$ and satisfies $\partial_s \psi - C\|D_y \psi\| = C\xi' - C\xi' = 0$; so $\psi$ is a classical, hence viscosity, supersolution on $(0, t) \times \mathbb{R}^d$. It dominates $w$ at time $0$ (it is $M$ for $\|y\| \ge R$ and $w(0, y) \le 0 = \psi$ inside $B(0, R)$ where $\psi \ge 0$), so the comparison principle on $[0, t] \times \mathbb{R}^d$ gives $w \le \psi$ there. At $(t, x)$ one has $\|x\| + Ct < R - \varepsilon$, so $\psi(t, x) = 0$ and $w(t, x) \le 0$.

## Fidelity

1. Tran (2021), Lemma 1.41, label `lem: finite speed 2`, `chapter1-HJ.tex`, lines 2006–2013, proof lines 2018–2055.
2. Differences from the book:
   - The book states the lemma for a subsolution of $w_t - C|Dw| = 0$ on $\mathbb{R}^n \times (0, \infty)$, with no regularity of $w$ stated. The Lean assumes $w$ bounded and uniformly continuous on the closed slab $[0, R/C] \times \mathbb{R}^d$ and the subsolution property only for times in $(0, R/C)$; the comparison principle used in the proof requires this class, so the added assumptions are the book's implicit ones.
   - The book's $C$ and $R$ are positive constants and the Lean has $C > 0$ and $R > 0$; $R/C$ is a division by a nonzero number.
   - The proof uses the comparison principle for the Cauchy problem on a finite time slab (`viscosity_comparison` in the library), applied to $w$ and the barrier $\psi$ on $[0, t] \times \mathbb{R}^d$; the book's proof follows the same idea with its own barrier.
3. Vacuity check: the hypotheses are satisfiable, for example $w = 0$ or $w(t, x) = -t$ (a classical subsolution since $\partial_t w = -1 \le 0 = C\|D_x w\|$), both bounded and uniformly continuous. The only division is $R/C$ with $C > 0$ assumed. The balls $B(0, R - Ct)$ for $t \in [0, R/C]$ have nonnegative radius, and the one for $t = R/C$ is empty, which only makes the conclusion vacuous at that time. Derivatives are those of $C^1$ test functions; no integral, infimum or supremum occurs.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Lemma 1.41.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.FiniteSpeedLemmas`

**Lean:** `PDEBase.HamiltonJacobi.viscositySubsolution_nonpos_in_cone`, in `PDEBase.HamiltonJacobi.FiniteSpeedLemmas`

```lean
PDEBase.HamiltonJacobi.viscositySubsolution_nonpos_in_cone {d : ℕ} {C R : ℝ} (hC : 0 < C)
  (hR : 0 < R) {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hw_bdd : Bornology.IsBounded (w '' Set.Icc 0 (R / C) ×ˢ Set.univ))
  (hw_uc : UniformContinuousOn w (Set.Icc 0 (R / C) ×ˢ Set.univ))
  (hw_sub :
    PDEBase.HamiltonJacobi.IsViscositySubsolution (Set.Ioo 0 (R / C)) (fun x x_1 p => -C * ‖p‖) w)
  (hinit : ∀ x ∈ Metric.ball 0 R, w (0, x) ≤ 0) (t : ℝ) :
  t ∈ Set.Icc 0 (R / C) → ∀ x ∈ Metric.ball 0 (R - C * t), w (t, x) ≤ 0
```

**Proof record:** [[Front-Propagation-Cone-Bound.proof]]

## Lean dependencies

- [[Viscosity-Subsolution]]
<!-- generated:end -->
