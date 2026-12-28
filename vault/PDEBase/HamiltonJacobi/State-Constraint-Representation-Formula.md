---
type: "theorem"
title: "Representation formula for the state-constraint problem"
summary: "On a bounded domain with smooth boundary, for H of class C^1, convex and uniformly superlinear in p, the state-constraint problem u + H(x, Du) = 0 has a continuous viscosity solution, and every such solution is the infimum of the discounted actions of absolutely continuous paths that stay in the closure of U."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "boundary-value-problems", "optimal-control"]
aliases: ["Theorem E.3 of Tran"]
lean: ["PDEBase.HamiltonJacobi.stateConstraint_isGLB_discountedAction"]
challenge: "Challenges.PDEBase.HamiltonJacobi.BoundaryRepresentation"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-E-3-STATE-CONSTRAINT-FORMULA"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ and let $U \subseteq \mathbb{R}^n$ be nonempty and bounded, with smooth boundary in the following sense: $U = \{x : \rho(x) < 0\}$ for a function $\rho : \mathbb{R}^n \to \mathbb{R}$ of class $C^\infty$ whose gradient does not vanish where $\rho = 0$. Let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy:

- $H$ is of class $C^1$ on $\overline U \times \mathbb{R}^n$;
- $p \mapsto H(x, p)$ is convex for every $x \in \overline U$;
- (uniformly superlinear) for every $K \in \mathbb{R}$ there is $R$ with $K \lvert p\rvert \le H(x, p)$ whenever $x \in \overline U$ and $\lvert p\rvert \ge R$.

Let $L$ be the [[Lagrangian-Of-Hamiltonian]] of $H$, and let $F(x, z, p) = z + H(x, p)$. Then:

1. there is a function $u$, continuous on $\overline U$, that is a state-constraint viscosity solution of $F = 0$ in the sense of [[Boundary-Viscosity-Special-Problems]];
2. every such $u$ satisfies, for every $x \in \overline U$,
$$
u(x) = \inf \Bigl\{ \int_0^\infty e^{-s} L\bigl(\gamma(s), -\gamma'(s)\bigr)\,ds \,:\, \gamma(0) = x,\ \gamma([0, \infty)) \subseteq \overline U,\ \gamma \text{ absolutely continuous on } [0, T] \text{ for every } T > 0 \Bigr\},
$$
the infimum running over the paths for which $s \mapsto e^{-s} L(\gamma(s), -\gamma'(s))$ is integrable on $[0, \infty)$, and being a greatest lower bound.

In particular the solution is unique.

## Why it matters

It identifies the solution of the state-constraint problem with the value function of a discounted optimal control problem whose trajectories may not leave $\overline U$, which is where the name comes from: the boundary condition is the trace of the constraint on the controlled paths, not a prescribed value. It is the model for the Dirichlet formula of [[Dirichlet-Representation-Formula]], where paths stop at the boundary instead.

## Proof idea

The book states the theorem without proof and refers to Soner and to Capuzzo-Dolcetta and Lions. The standard argument has three steps. First, the value function $w$ given by the formula is bounded and continuous on $\overline U$: $L$ is finite and bounded below on $\overline U \times \mathbb{R}^n$ by superlinearity, the constant path gives an upper bound, and the smoothness of $\partial U$ lets nearby points be joined by short paths inside $\overline U$. Second, $w$ satisfies the dynamic programming principle, from which it is a subsolution in $U$, by testing with straight paths, and a supersolution on all of $\overline U$, by testing along nearly optimal paths, which never leave $\overline U$. Third, Soner's comparison principle for the state-constraint problem, which uses the smoothness of $\partial U$ to push the doubling of variables inside $U$, shows that a continuous subsolution in $U$ lies below a continuous supersolution on $\overline U$, so every solution equals $w$.

## Fidelity

1. Tran (2021), Theorem E.3, label `thm:HJ-state-constraint`, `appendix-boundary-value.tex`, lines 133–148; the problem is (E.3) at lines 76–82. The book gives no proof.
2. Differences from the book:
   - "Open, bounded domain with smooth boundary" (line 21) is written with a defining function $\rho$; $U$ is then open, and its boundary is the smooth hypersurface $\{\rho = 0\}$. Nonemptiness is added, as the book's "domain" implies.
   - $H$ is defined on $\mathbb{R}^n \times \mathbb{R}^n$ and the hypotheses concern only $\overline U \times \mathbb{R}^n$, where the statement uses $H$; "$H \in C^1(\overline U \times \mathbb{R}^n)$" is $C^1$ on that closed set, with derivatives within the set.
   - $\lim_{\lvert p\rvert \to \infty} \min_{x \in \overline U} H(x, p)/\lvert p\rvert = +\infty$ is written without division: for every $K$ there is $R$ with $K\lvert p\rvert \le H(x, p)$ for $x \in \overline U$ and $\lvert p\rvert \ge R$.
   - "The unique viscosity solution has the representation formula" is stated as existence of a continuous solution and the formula for every continuous solution, which gives uniqueness. Solutions are continuous on $\overline U$, as Definition E.1 requires.
   - $\mathrm{AC}([0, \infty), \mathbb{R}^n)$ is read as locally absolutely continuous: absolutely continuous on $[0, T]$ for each $T > 0$; $\gamma'$ is the derivative, which exists almost everywhere.
   - The infimum leaves out paths whose discounted action is not integrable. Since $L$ is bounded below on $\overline U \times \mathbb{R}^n$, such an action is $+\infty$, and the constant path at $x$ has finite action $L(x, 0)$, so the infimum is the book's. It is stated as a greatest lower bound, which needs no convention for empty or unbounded sets.
3. Vacuity check: the hypotheses hold for $U$ the unit ball, $\rho(x) = \lvert x\rvert^2 - 1$, and $H(x, p) = \lvert p\rvert^2/2 - 1$, for which $L(x, v) = \lvert v\rvert^2/2 + 1$ and the solution is $u \equiv 1$, attained by constant paths. Under superlinearity $L$ is finite on $\overline U \times \mathbb{R}^n$, so the Legendre transform takes no junk value along admissible paths; the derivative of $\gamma$ is used only almost everywhere, where it is genuine; the integrals are of integrable functions by the set's definition. The state-constraint condition is not automatic: a solution of the equation in $U$ may fail it on $\partial U$ ([[State-Constraint-Example]]).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem E.3.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.BoundaryRepresentation`

**Lean:** `PDEBase.HamiltonJacobi.stateConstraint_isGLB_discountedAction`, in `PDEBase.HamiltonJacobi.BoundaryRepresentation`

```lean
PDEBase.HamiltonJacobi.stateConstraint_isGLB_discountedAction {n : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin n))} (hU_ne : U.Nonempty) (hU_bdd : Bornology.IsBounded U)
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ (↑⊤) ρ) (hUρ : U = {x | ρ x < 0})
  (hρ_grad : ∀ (x : EuclideanSpace ℝ (Fin n)), ρ x = 0 → gradient ρ x ≠ 0)
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : ContDiffOn ℝ 1 (fun z => H z.1 z.2) (closure U ×ˢ Set.univ))
  (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ Set.univ (H x))
  (hH_sup :
    ∀ (K : ℝ), ∃ R, ∀ x ∈ closure U, ∀ (p : EuclideanSpace ℝ (Fin n)), R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
  (∃ u,
      ContinuousOn u (closure U) ∧
        PDEBase.HamiltonJacobi.IsStateConstraintViscositySolution U (fun x z p => z + H x p) u) ∧
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
      ContinuousOn u (closure U) →
        PDEBase.HamiltonJacobi.IsStateConstraintViscositySolution U (fun x z p => z + H x p) u →
          ∀ x ∈ closure U,
            IsGLB
              {A |
                ∃ γ,
                  γ 0 = x ∧
                    (∀ (s : ℝ), 0 ≤ s → γ s ∈ closure U) ∧
                      (∀ (T : ℝ), 0 < T → AbsolutelyContinuousOnInterval γ 0 T) ∧
                        MeasureTheory.IntegrableOn
                            (fun s =>
                              Real.exp (-s) *
                                PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H (γ s) (-deriv γ s))
                            (Set.Ici 0) MeasureTheory.volume ∧
                          A =
                            ∫ (s : ℝ) in Set.Ici 0,
                              Real.exp (-s) *
                                PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H (γ s) (-deriv γ s)}
              (u x)
```

**Proof record:** [[State-Constraint-Representation-Formula.proof]]

## Lean dependencies

- [[Boundary-Viscosity-Special-Problems]]
- [[Lagrangian-Of-Hamiltonian]]
<!-- generated:end -->
