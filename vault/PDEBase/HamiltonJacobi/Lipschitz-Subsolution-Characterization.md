---
type: "theorem"
title: "Three characterizations of Lipschitz subsolutions of the cell problem"
summary: "For H convex and uniformly superlinear in p and v Lipschitz, being a viscosity subsolution of H(y, p + Dv) = c, being an almost-everywhere subsolution, and satisfying the action inequality along every Lipschitz curve are equivalent."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isStaticViscositySubsolution_tfae_action_inequality"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ActionInequality"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$ and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be bounded and uniformly continuous on each slab $\mathbb{R}^n \times B(0, R)$, convex in its second variable, and uniformly superlinear, exactly as in [[Action-Inequality-Lipschitz-Curves]], and let $L$ be the [[Lagrangian-Of-Hamiltonian]]. Fix $p \in \mathbb{R}^n$, $c \in \mathbb{R}$, and a Lipschitz function $v : \mathbb{R}^n \to \mathbb{R}$. The following are equivalent:

1. $v$ is a [[Static-Viscosity-Subsolution]] on $\mathbb{R}^n$ of $H(y, p + Dv) - c = 0$;
2. $H(y, p + \nabla v(y)) \le c$ for Lebesgue-almost every $y \in \mathbb{R}^n$;
3. for every $T > 0$ and every curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ that is Lipschitz on $[-T, 0]$,
$$
p \cdot \bigl(\gamma(0) - \gamma(-T)\bigr) + v(\gamma(0)) - v(\gamma(-T)) \le \int_{-T}^0 \bigl( L(\gamma(t), \gamma'(t)) + c \bigr) \, dt .
$$

## Why it matters

The third characterization is the weak KAM notion of a subsolution (domination by the action), and it involves neither derivatives of $v$ nor test functions. The theorem shows that for convex Hamiltonians it agrees with the PDE notions, so the dynamical and the PDE approaches of Chapters 6 and 7 of the book describe the same functions.

## Proof idea

As in the book. (1) and (2) are equivalent by Tran's Theorem 2.32 (`isStaticViscositySubsolution_iff_ae_of_convex`), since $v$ is Lipschitz and $H$ is convex. (1) implies (3) by [[Action-Inequality-Lipschitz-Curves]]. For (3) implies (2), take a point $x$ where $v$ is differentiable (almost every point, by Rademacher's theorem), a direction $e$, and the straight curve $\gamma(t) = x + t e$. Dividing (3) by $T$ and letting $T \to 0^+$ gives $p \cdot e + \nabla v(x) \cdot e \le L(x, e) + c$, and the supremum over $e$ is $H(x, p + \nabla v(x)) \le c$, by the biconjugate identity $H = L^*$ for convex superlinear $H$.

## Fidelity

Tran (2021), Theorem 6.27 (`thm: characterization of Lip subsolutions`), `chapter-convextorus.tex`, lines 1395–1408, proof lines 1411–1440. Differences:

- The hypotheses on $H$ are weaker than the book's `eq: H Tonelli`, and the setting is $\mathbb{R}^n$ instead of the torus, exactly as in [[Action-Inequality-Lipschitz-Curves]]: a periodic Lipschitz $v$ and periodic $H$ are special cases, and curves in $\mathbb{T}^n$ lift to curves in $\mathbb{R}^n$ with the same action and the same increments.
- The constant $c$ replaces $\overline{H}(p)$; the book's equation is the cell problem $H(y, p + Dv) = \overline{H}(p)$, and nothing in the statement or proof uses that $c = \overline{H}(p)$.
- The book's (iii) quantifies over Lipschitz curves $\gamma : [-T, 0] \to \mathbb{T}^n$; the Lean quantifies over $T > 0$, a Lipschitz constant $M$, and curves $\gamma : \mathbb{R} \to \mathbb{R}^n$ that are $M$-Lipschitz on $[-T, 0]$; values off $[-T, 0]$ do not enter, except through `deriv` at the endpoints, a null set.
- The equivalence is stated with Mathlib's `List.TFAE`.
- In (2), $\nabla v$ is Mathlib's `gradient`, which is $0$ where $v$ is not differentiable; that set is null by Rademacher's theorem, so (2) is the book's a.e. condition. In (3), $\gamma'$ is `deriv γ`, as discussed in [[Action-Inequality-Lipschitz-Curves]], whose part 1 shows that the integral is a true integral.

Vacuity check: the hypotheses are satisfiable (for instance $H(x, q) = \tfrac12 \lvert q \rvert^2$, $p = 0$, $c = 0$, $v$ any Lipschitz function), and the equivalence is not trivial: for that $H$, $v = 0$ satisfies all three conditions and $v(y) = 2 y_1$ satisfies none (for (3), take $\gamma(t) = t e_1$ on $[-1, 0]$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ActionInequality`

**Lean:** `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_tfae_action_inequality`, in `PDEBase.HamiltonJacobi.ActionInequality`

```lean
PDEBase.HamiltonJacobi.isStaticViscositySubsolution_tfae_action_inequality {n : ℕ} {K : NNReal}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH_bdd : ∀ R > 0, ∃ M, ∀ (x q : EuclideanSpace ℝ (Fin n)), ‖q‖ < R → |H x q| ≤ M)
  (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x))
  (hH_sup : ∀ (L : ℝ), ∃ R, ∀ (x q : EuclideanSpace ℝ (Fin n)), R ≤ ‖q‖ → L * ‖q‖ ≤ H x q)
  (p : EuclideanSpace ℝ (Fin n)) (c : ℝ) {v : EuclideanSpace ℝ (Fin n) → ℝ}
  (hv : LipschitzWith K v) :
  [PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Set.univ (fun y x q => H y (p + q) - c) v,
      ∀ᵐ (y : EuclideanSpace ℝ (Fin n)), H y (p + gradient v y) ≤ c,
      ∀ (T : ℝ),
        0 < T →
          ∀ (M : NNReal) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
            LipschitzOnWith M γ (Set.Icc (-T) 0) →
              inner ℝ p (γ 0 - γ (-T)) + v (γ 0) - v (γ (-T)) ≤
                ∫ (t : ℝ) in -T..0,
                  PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H (γ t) (deriv γ t) + c].TFAE
```

**Proof record:** [[Lipschitz-Subsolution-Characterization.proof]]

## Lean dependencies

- [[Lagrangian-Of-Hamiltonian]]
- [[Static-Viscosity-Subsolution]]
<!-- generated:end -->
