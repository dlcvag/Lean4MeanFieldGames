---
type: "theorem"
title: "Comparison of a time-dependent solution with a separated static Lipschitz function"
summary: "A bounded viscosity subsolution of u_t + G(y, Du) = 0 stays below psi(y) - c t + C when psi is a bounded Lipschitz static supersolution of G(y, D psi) = c and this holds at time 0; the mirror statement holds for supersolutions."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_supersolution", "PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_subsolution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime"
sources: []
authored_by: ["claude"]
---

## Statement

Let $T > 0$, $c, C \in \mathbb{R}$, $L \ge 0$, and let $G : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be uniformly continuous on $\mathbb{R}^n \times B(0, R)$ (open ball) for every $R > 0$. Let $\psi : \mathbb{R}^n \to \mathbb{R}$ be bounded and $L$-Lipschitz, and $u : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ continuous and bounded on $[0, T] \times \mathbb{R}^n$. In $u_t + G(y, D_y u) = 0$ the spatial gradient of a test function, a linear functional, is turned into a vector by the Riesz isomorphism.

1. If $u$ is a [[Viscosity-Subsolution]] of $u_t + G(y, D_y u) = 0$ on $(0, T) \times \mathbb{R}^n$, $\psi$ is a [[Static-Viscosity-Supersolution]] on $\mathbb{R}^n$ of $G(y, D\psi) - c = 0$, and $u(0, x) \le \psi(x) + C$ for all $x$, then $u(t, x) \le \psi(x) - c\,t + C$ for all $t \in [0, T)$ and $x \in \mathbb{R}^n$.
2. If $u$ is a [[Viscosity-Supersolution]] of the same equation, $\psi$ is a [[Static-Viscosity-Subsolution]] of $G(y, D\psi) - c = 0$, and $\psi(x) - C \le u(0, x)$ for all $x$, then $\psi(x) - c\,t - C \le u(t, x)$ for all $t \in [0, T)$ and $x$.

## Why it matters

It is the comparison used in the first proof of [[Effective-Hamiltonian-Large-Time]]: a periodic cell solution, shifted by $-\overline{H}(p)\,t$ and by constants, bounds the solution of the Cauchy problem above and below. It needs only uniform continuity of $G$ on the slabs $\mathbb{R}^n \times B(0, R)$, together with the Lipschitz bound on $\psi$, where the general comparison principle ([[Viscosity-Comparison-Cauchy]]) asks for Lipschitz conditions on the Hamiltonian, which a coercive Hamiltonian fails. Coercivity does not give uniform continuity on slabs ($G(y, q) = y^2 + |q|^2$ on $\mathbb{R}$ is coercive and not uniformly continuous on $\mathbb{R} \times B(0, 1)$); a continuous Hamiltonian that is $\mathbb{Z}^n$-periodic in $y$, as in Theorem 4.12, has it, since it is uniformly continuous on the compact set $[-1, 2]^n \times \overline{B}(0, R)$ and one integer translation moves any two points at distance less than 1 into it. The theorem assumes uniform continuity on slabs directly.

## Proof idea

Since the comparison function $\psi(y) - c t + C$ has time derivative $-c$, only the space variable is doubled, by the method of [[Static-Viscosity-Comparison-Lipschitz]]. The penalization $\kappa e^{\lambda(t - T)} + \eta t$ handles the final time and gives a strict margin, and the initial inequality handles $t = 0$. Part 2 is part 1 applied to $-u$, $-\psi$ and $\widetilde G(y, q) = -G(y, -q)$.

## Fidelity

1. This is a project lemma: no source prints it. Tran (2021) uses a comparison of this kind, without stating it, in the first proof of Theorem 4.12, `chapter-periodic.tex`, lines 821–845, and the method is that of Remark 1.21, item 3 (`chapter1-HJ.tex`, lines 999–1017), which compares two solutions of a static equation, not a time-dependent one with a static one.
2. Differences from the book:
   - The book's comparison principles compare two time-dependent functions with uniformly continuous data. Here the second function has the separated form $\psi(y) - ct \pm C$, and $u$ need only be continuous and bounded on $[0, T] \times \mathbb{R}^n$, not uniformly continuous.
   - $G$ does not depend on time and is only uniformly continuous on slabs; the Lipschitz bound on $\psi$ takes the place of a Lipschitz condition on $G$.
   - The equation is required on the open interval $(0, T)$ and the conclusion is on $[0, T)$; for a bound at time $t$ the theorem is applied with any $T > t$.
3. Vacuity check: satisfiable ($G(y, q) = \lVert q \rVert^2$, $\psi = 0$, $c = 0$, $u = 0$, $C = 0$). The conclusions are pointwise inequalities. The Riesz identification is an isomorphism, the static differentials are sets, and no integral, infimum, supremum or division appears.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime`

**Lean:** `PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_supersolution`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime`

```lean
PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_supersolution {n : ℕ} {L : NNReal}
  {T c C : ℝ} (hT : 0 < T) {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hG_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry G) (Set.univ ×ˢ Metric.ball 0 R))
  {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu_cont : ContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
  (hu_bdd : Bornology.IsBounded (u '' Set.Icc 0 T ×ˢ Set.univ))
  (hψ_bdd : Bornology.IsBounded (Set.range ψ)) (hψ_lip : LipschitzWith L ψ)
  (hu_sub :
    PDEBase.HamiltonJacobi.IsViscositySubsolution (Set.Ioo 0 T)
      (fun x y q => G y ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
  (hψ_sup :
    PDEBase.HamiltonJacobi.IsStaticViscositySupersolution Set.univ (fun y x q => G y q - c) ψ)
  (hinit : ∀ (x : EuclideanSpace ℝ (Fin n)), u (0, x) ≤ ψ x + C) (t : ℝ) :
  t ∈ Set.Ico 0 T → ∀ (x : EuclideanSpace ℝ (Fin n)), u (t, x) ≤ ψ x - c * t + C
```

**Proof record:** [[Comparison-With-Static-Lipschitz-Function.proof]]

## Lean dependencies

- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->
