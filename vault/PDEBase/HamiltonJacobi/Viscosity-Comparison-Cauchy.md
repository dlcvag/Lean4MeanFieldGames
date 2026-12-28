---
type: "theorem"
title: "Comparison principle for the Cauchy problem"
summary: "Under Lipschitz conditions on the Hamiltonian, a bounded uniformly continuous viscosity subsolution of the time-dependent Hamilton-Jacobi equation on a time slab lies below a bounded uniformly continuous supersolution whenever it does at time zero."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.viscosity_comparison"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscosityUniqueness"
sources: ["tranHamiltonJacobiEquationsTheory2021", "evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, $T > 0$, $C \ge 0$, and let $H_0 : (\mathbb{R}^d)^* \times \mathbb{R}^d \to \mathbb{R}$ satisfy
$$|H_0(p, x) - H_0(q, x)| \le C\,\|p - q\|, \qquad |H_0(p, x) - H_0(p, y)| \le C\,\|x - y\|\,(1 + \|p\|)$$
for all $p, q, x, y$. Let $u, v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be bounded and uniformly continuous on $[0, T] \times \mathbb{R}^d$, with $u$ a [[Viscosity-Subsolution]] and $v$ a [[Viscosity-Supersolution]] of $\partial_t w + H_0(D_x w, x) = 0$ on $(0, T) \times \mathbb{R}^d$. If $u(0, x) \le v(0, x)$ for every $x$, then $u \le v$ on $[0, T] \times \mathbb{R}^d$.

## Why it matters

It is the core of uniqueness for the Cauchy problem ([[Viscosity-Uniqueness-Cauchy]]). It is also what the Lipschitz estimates ([[Cauchy-Lipschitz-Estimates]]) and the finite speed of propagation ([[Front-Propagation-Cone-Bound]]) use.

## Proof idea

Doubling of variables (Crandall and Lions). Suppose $\sigma = \sup(u - v) > 0$ on the slab, attained near some point. For small $\lambda, \varepsilon > 0$ maximize over $([0, T] \times \mathbb{R}^d)^2$ the function
$$u(t, x) - v(s, y) - \lambda (t + s) - \varepsilon^{-2}\big(|x - y|^2 + (t - s)^2\big) - \varepsilon\,(|x|^2 + |y|^2),$$
whose maximum exists because $u, v$ are bounded and the last term forces compactness. The choice of the parameters keeps the maximum at least $\sigma/2$, gives the estimates $\varepsilon^{-2}(|x_0 - y_0|^2 + (t_0 - s_0)^2) \to 0$ and $\varepsilon |x_0| \to 0$, and, with uniform continuity and the initial ordering, forces both times $t_0, s_0$ to be positive. The maximum point is then a local extremum relative to $(0, T] \times \mathbb{R}^d$ for $u$ and for $v$ separately, so the subsolution inequality for $u$ and the supersolution inequality for $v$ hold there even if a time equals $T$ ([[Viscosity-Terminal-Time-Extrema]]), with the same momentum up to an error of order $\varepsilon |x|$. Subtracting them, the Lipschitz conditions bound the difference of the Hamiltonians by terms that vanish as $\varepsilon \to 0$, leaving $2\lambda \le 0$, a contradiction.

## Fidelity

1. Tran (2021), Theorem 1.23 (label `Comparison principle for Cauchy equation`), `chapter1-HJ.tex`, lines 1088–1093, with the proof of the same file from line 1096. The Lean source cites Evans (2010), Section 10.2, Theorem 1, whose proof is the same doubling argument.
2. Differences from the book:
   - The book writes the Hamiltonian as $H(x, p)$ and the Lean as $H_0(p, x)$ with $p$ a continuous linear functional on $\mathbb{R}^d$; the book's condition (`con:H-Lip`, `chapter1-HJ.tex` line 817) is exactly the pair of Lipschitz conditions above, with the same constant $C$ (the Lean allows $C = 0$).
   - The book takes $u, v \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$ that are a subsolution and a supersolution of the Cauchy problem in the sense of Definition 1.5, which includes the initial inequalities $u(\cdot, 0) \le u_0 \le v(\cdot, 0)$. The Lean replaces those two inequalities by the single hypothesis $u(0, \cdot) \le v(0, \cdot)$, which is what the proof uses and is implied by them. BUC on the closed slab is stated as boundedness of $u''([0, T] \times \mathbb{R}^d)$ plus `UniformContinuousOn`.
   - The sub/supersolution property is the library's definition on the open time set $(0, T)$ with globally $C^1$ test functions and non-strict local maxima, equivalent to the book's strict-maximum test; the book prints the gradient of the solution in the test where the gradient of the test function is meant (finding `TRAN-DEF-TEST-GRADIENT`).
   - The book states the result on $\mathbb{R}^n \times [0, T]$ and the Lean conclusion is `∀ p ∈ Icc 0 T ×ˢ univ, u p ≤ v p`, the same set.
3. Vacuity check: the hypotheses are satisfiable (take $H_0 = 0$, $C = 0$, $u = v = 0$). The Lipschitz conditions are not contradictory with the norms of functionals on $\mathbb{R}^d$ (for $H_0(p, x) = \|p\|$ they hold with $C = 1$). The test functions are $C^1$, so derivatives are real; no integral or division is involved.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 1.23.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscosityUniqueness`

**Lean:** `PDEBase.HamiltonJacobi.viscosity_comparison`, in `PDEBase.HamiltonJacobi.ViscosityUniqueness`

```lean
PDEBase.HamiltonJacobi.viscosity_comparison {d : ℕ} {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
  {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hHp :
    ∀ (p q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)),
      |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
  (hHx :
    ∀ (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
  {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hu_bdd : Bornology.IsBounded (u '' Set.Icc 0 T ×ˢ Set.univ))
  (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
  (hv_bdd : Bornology.IsBounded (v '' Set.Icc 0 T ×ˢ Set.univ))
  (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
  (hu_sub : PDEBase.HamiltonJacobi.IsViscositySubsolution (Set.Ioo 0 T) (fun x x_1 p => H₀ p x_1) u)
  (hv_sup :
    PDEBase.HamiltonJacobi.IsViscositySupersolution (Set.Ioo 0 T) (fun x x_1 p => H₀ p x_1) v)
  (hinit : ∀ (x : EuclideanSpace ℝ (Fin d)), u (0, x) ≤ v (0, x))
  (p : ℝ × EuclideanSpace ℝ (Fin d)) : p ∈ Set.Icc 0 T ×ˢ Set.univ → u p ≤ v p
```

**Proof record:** [[Viscosity-Comparison-Cauchy.proof]]

## Lean dependencies

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->
