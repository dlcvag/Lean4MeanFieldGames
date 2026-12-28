---
type: "theorem"
title: "Representation formula for the Dirichlet problem"
summary: "On a bounded domain with smooth boundary, for H of class C^1, convex and uniformly superlinear in p, and g continuous on the boundary, the Dirichlet problem u + H(x, Du) = 0, u = g has a continuous viscosity solution, and every such solution is, in U, the infimum of discounted actions up to the first exit time plus the discounted exit cost."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "boundary-value-problems", "optimal-control"]
aliases: ["Theorem E.5 of Tran"]
lean: ["PDEBase.HamiltonJacobi.dirichlet_isGLB_discountedAction"]
challenge: "Challenges.PDEBase.HamiltonJacobi.BoundaryRepresentation"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-E-5-DIRICHLET-FORMULA"
authored_by: ["claude"]
---

## Statement

Let $n$, $U$, $\rho$, $H$, $L$ and $F(x, z, p) = z + H(x, p)$ be as in [[State-Constraint-Representation-Formula]]: $U = \{\rho < 0\}$ nonempty and bounded with $\rho$ of class $C^\infty$ and nonvanishing gradient where $\rho = 0$, $H$ of class $C^1$ on $\overline U \times \mathbb{R}^n$, convex in $p$ and uniformly superlinear on $\overline U$, and $L$ the [[Lagrangian-Of-Hamiltonian]] of $H$. Let $g : \mathbb{R}^n \to \mathbb{R}$ be continuous on $\partial U$. Then:

1. there is a function $u$, continuous on $\overline U$, that is a Dirichlet viscosity solution of $F = 0$ with datum $g$, in the sense of [[Boundary-Viscosity-Special-Problems]];
2. every such $u$ satisfies, for every $x \in U$,
$$
u(x) = \inf \Bigl\{ \int_0^{\tau} e^{-s} L\bigl(\gamma(s), -\gamma'(s)\bigr)\,ds + e^{-\tau} g(\gamma(\tau)) \,:\, \gamma(0) = x,\ \gamma([0, \infty)) \subseteq \overline U,\ \gamma \text{ absolutely continuous on } [0, T] \text{ for every } T > 0 \Bigr\},
$$
where $\tau = \inf\{t > 0 : \gamma(t) \in \partial U\}$ is the first exit time of $\gamma$; when $\gamma$ never reaches $\partial U$ at a positive time, $\tau = \infty$ and the cost is $\int_0^\infty e^{-s} L(\gamma(s), -\gamma'(s))\,ds$. The infimum runs over the paths whose integrand is integrable on $[0, \tau]$, and is a greatest lower bound.

In particular the solution is unique.

## Why it matters

It identifies the solution of the Dirichlet problem, in the viscosity sense of Definition E.1, with the value function of an exit-time control problem: a path pays the running cost until it first meets $\partial U$ and then the exit cost $g$. The formula explains why $u = g$ may fail at boundary points: $u$ is below $g$ wherever reaching the boundary elsewhere is cheaper ([[Dirichlet-Viscosity-Example]]).

## Proof idea

The book states the theorem without proof. As for [[State-Constraint-Representation-Formula]], the value function $w$ given by the formula is shown to be continuous up to $\partial U$, using that $L$ is finite and bounded below and that near a boundary point any two points of $U$ are joined by short paths in $U$; to satisfy the dynamic programming principle up to the exit time; and hence to be a viscosity solution in $U$ with the generalized Dirichlet condition on $\partial U$. A comparison principle for continuous solutions of the Dirichlet problem in the viscosity sense, which holds for coercive $H$ on smooth domains, gives that every continuous solution equals $w$.

## Fidelity

1. Tran (2021), Theorem E.5, label `thm:HJ-Dirichlet`, `appendix-boundary-value.tex`, lines 209–230; the problem is (E.5) at lines 155–161. The book gives no proof.
2. Differences from the book:
   - Those of [[State-Constraint-Representation-Formula]] for $U$, $H$, superlinearity, uniqueness, absolutely continuous paths and the integrable paths in the infimum. The constant path at $x \in U$ never meets $\partial U$ and has finite cost $L(x, 0)$, so the set is nonempty.
   - $g \in C(\partial U)$ is a function on $\mathbb{R}^n$ continuous on $\partial U$; only its values on $\partial U$ enter.
   - The formula is stated for $x \in U$. The book writes $\tau_x = \min\{t > 0 : \gamma(t) \in \partial U\}$ without saying where $x$ lies; for $x \in \partial U$ this minimum need not exist (a path may meet $\partial U$ at times decreasing to $0$), and for $x \in U$ it exists, is positive and equals the infimum used here, since $\gamma$ is continuous and $\partial U$ is closed. On $\partial U$ a continuous solution is determined by its values in $U$, so uniqueness is not lost.
   - The book's convention "$\tau_x = \infty$ and $e^{-\tau_x} g(\gamma(\tau_x)) = 0$" for paths that never meet $\partial U$ is the second case of the set.
3. Vacuity check: the hypotheses hold for $U$ the unit ball, $\rho(x) = \lvert x\rvert^2 - 1$, $H(x, p) = \lvert p\rvert^2/2 - 1$ and $g \equiv 0$. Constant paths cost $1$, while the straight path from $x$ to the nearest boundary point at unit speed costs $\tfrac32 (1 - e^{-d})$ with $d = 1 - \lvert x\rvert$, which is less than $1$ near $\partial U$; so the solution is not the constant $1$ of the state-constraint problem, and the exit cost matters. The Legendre transform is finite on $\overline U \times \mathbb{R}^n$; $\tau$ is a genuine infimum of a nonempty set bounded below by $0$ in the first case, and the derivative of $\gamma$ is used only almost everywhere.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem E.5. The book's $\min$ in the definition of $\tau_x$ is read as above, which is a restriction of the formula to $x \in U$, not a misprint.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.BoundaryRepresentation`

**Lean:** `PDEBase.HamiltonJacobi.dirichlet_isGLB_discountedAction`, in `PDEBase.HamiltonJacobi.BoundaryRepresentation`

```lean
PDEBase.HamiltonJacobi.dirichlet_isGLB_discountedAction {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  (hU_ne : U.Nonempty) (hU_bdd : Bornology.IsBounded U) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hρ : ContDiff ℝ (↑⊤) ρ) (hUρ : U = {x | ρ x < 0})
  (hρ_grad : ∀ (x : EuclideanSpace ℝ (Fin n)), ρ x = 0 → gradient ρ x ≠ 0)
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : ContDiffOn ℝ 1 (fun z => H z.1 z.2) (closure U ×ˢ Set.univ))
  (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ Set.univ (H x))
  (hH_sup :
    ∀ (K : ℝ), ∃ R, ∀ x ∈ closure U, ∀ (p : EuclideanSpace ℝ (Fin n)), R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
  {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (frontier U)) :
  (∃ u,
      ContinuousOn u (closure U) ∧
        PDEBase.HamiltonJacobi.IsDirichletViscositySolution U (fun x z p => z + H x p) g u) ∧
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
      ContinuousOn u (closure U) →
        PDEBase.HamiltonJacobi.IsDirichletViscositySolution U (fun x z p => z + H x p) g u →
          ∀ x ∈ U,
            IsGLB
              {A |
                ∃ γ,
                  γ 0 = x ∧
                    (∀ (s : ℝ), 0 ≤ s → γ s ∈ closure U) ∧
                      (∀ (T : ℝ), 0 < T → AbsolutelyContinuousOnInterval γ 0 T) ∧
                        ({t | 0 < t ∧ γ t ∈ frontier U}.Nonempty ∧
                            IntervalIntegrable
                                (fun s =>
                                  Real.exp (-s) *
                                    PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H (γ s)
                                      (-deriv γ s))
                                MeasureTheory.volume 0 (sInf {t | 0 < t ∧ γ t ∈ frontier U}) ∧
                              A =
                                (∫ (s : ℝ) in 0..sInf {t | 0 < t ∧ γ t ∈ frontier U},
                                    Real.exp (-s) *
                                      PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H (γ s)
                                        (-deriv γ s)) +
                                  Real.exp (-sInf {t | 0 < t ∧ γ t ∈ frontier U}) *
                                    g (γ (sInf {t | 0 < t ∧ γ t ∈ frontier U})) ∨
                          {t | 0 < t ∧ γ t ∈ frontier U} = ∅ ∧
                            MeasureTheory.IntegrableOn
                                (fun s =>
                                  Real.exp (-s) *
                                    PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H (γ s)
                                      (-deriv γ s))
                                (Set.Ici 0) MeasureTheory.volume ∧
                              A =
                                ∫ (s : ℝ) in Set.Ici 0,
                                  Real.exp (-s) *
                                    PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H (γ s)
                                      (-deriv γ s))}
              (u x)
```

**Proof record:** [[Dirichlet-Representation-Formula.proof]]

## Lean dependencies

- [[Boundary-Viscosity-Special-Problems]]
- [[Lagrangian-Of-Hamiltonian]]
<!-- generated:end -->
