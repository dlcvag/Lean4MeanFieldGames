---
type: "theorem"
title: "Theorem 4.7, periodic homogenization of the Cauchy problem, under the book's hypotheses"
summary: "For a periodic coercive Hamiltonian H and bounded Lipschitz u0, the effective problem u_t + Hbar(Du) = 0, u(0, .) = u0, has a unique solution Lipschitz in space and time, each oscillating problem u_t + H(x/epsilon, Du) = 0 has a Lipschitz solution, and every family of Lipschitz solutions of the oscillating problems converges to it locally uniformly as epsilon tends to 0."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.homogenization_cauchy_of_lipschitz_data"]
challenge: "Challenges.PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] and $\overline{H}$ its [[Effective-Hamiltonian]]. Functions are on $\mathbb{R} \times \mathbb{R}^n$, time first; in each equation the spatial gradient of a test function, a linear functional, is turned into a vector by the Riesz isomorphism, and $H(x/\varepsilon, \cdot)$ is $H(\varepsilon^{-1} x, \cdot)$. Say that $u$ is *Lipschitz in space and time* if there are $L, C \ge 0$ with $\lvert u(t, x) - u(s, y) \rvert \le L \lVert x - y \rVert + C \lvert t - s \rvert$ for all $t, s \ge 0$ and $x, y$.

Let $K \ge 0$ and let $u_0 : \mathbb{R}^n \to \mathbb{R}$ be bounded and $K$-Lipschitz. There is $\bar u : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ such that

1. $\bar u$ is a [[Viscosity-Solution]] on $(0, \infty) \times \mathbb{R}^n$ of $\partial_t u + \overline{H}(Du) = 0$, with $\bar u(0, \cdot) = u_0$, and is Lipschitz in space and time;
2. every viscosity solution $w$ on $(0, \infty) \times \mathbb{R}^n$ of $\partial_t u + \overline{H}(Du) = 0$ with $w(0, \cdot) = u_0$ that is Lipschitz in space and time equals $\bar u$ on $[0, \infty) \times \mathbb{R}^n$;
3. for every $\varepsilon > 0$ there is a viscosity solution $u$ on $(0, \infty) \times \mathbb{R}^n$ of $\partial_t u + H(x/\varepsilon, Du) = 0$ with $u(0, \cdot) = u_0$ that is Lipschitz in space and time;
4. for every family $(u^\varepsilon)_{\varepsilon}$ such that, for each $\varepsilon > 0$, $u^\varepsilon$ is a viscosity solution on $(0, \infty) \times \mathbb{R}^n$ of $\partial_t u + H(x/\varepsilon, Du) = 0$, $u^\varepsilon(0, \cdot) = u_0$, and $u^\varepsilon$ is Lipschitz in space and time (with constants that may depend on $\varepsilon$), $u^\varepsilon \to \bar u$ uniformly on every compact subset of $[0, \infty) \times \mathbb{R}^n$ as $\varepsilon \to 0^+$.

## Why it matters

This is the main theorem of periodic homogenization (Lions, Papanicolaou and Varadhan; Evans) in the book's form: only the standing assumptions on $H$, and initial data in $\mathrm{BUC} \cap \mathrm{Lip}$. [[Periodic-Homogenization-Cauchy]] proved it with $H$ Lipschitz in $p$ and with the solutions and their bounds assumed; this result removes those hypotheses.

## Proof idea

The book's proof. [[Periodic-Homogenization-Oscillating-Uniform]] gives part 3, with constants $L, C$ independent of $\varepsilon$; a family as in part 4 equals those solutions by uniqueness for the oscillating problem (Theorem 1.38), so it is equi-Lipschitz too. Along any sequence $\varepsilon_k \to 0$, the Arzelà–Ascoli theorem on the compact sets $[0, N] \times \overline{B}(0, N)$ and a diagonal argument give a subsequence converging locally uniformly; the limit solves the effective equation by part 1 of [[Periodic-Homogenization-Cauchy]] (the perturbed test function method), takes the value $u_0$ at $t = 0$, and is Lipschitz with the same constants. By [[Effective-Equation-Unique-Lipschitz]] the limit is always the same function $\bar u$, which gives parts 1 and 2, and a subsequence argument gives convergence of the whole family.

## Fidelity

1. Tran (2021), Theorem 4.7, label `Homogenization for Cauchy problem - classical setting`, `chapter-periodic.tex`, statement lines 430–447, heuristic proof lines 477–536, proof lines 561–646.
2. Differences from the book:
   - The book takes $u^\varepsilon$ to be "the unique viscosity solution", and $u$ the solution of the effective equation. The Lean states existence (parts 1 and 3) and uniqueness of $\bar u$ (part 2) in the class of solutions Lipschitz in space and time, the uniqueness class of Theorem 1.38 on $\mathbb{R}^n$, and convergence (part 4) for every family of such solutions of the oscillating problems. The uniqueness of the oscillating solutions is not stated, but part 4 covers every Lipschitz family, so it covers the book's.
   - "$u^\varepsilon \to u$ locally uniformly on $\mathbb{R}^n \times [0, \infty)$" is stated as uniform convergence on every compact subset of $[0, \infty) \times \mathbb{R}^n$ along $\varepsilon \to 0^+$.
   - $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$ is stated as: bounded and $K$-Lipschitz, which implies uniform continuity.
3. Vacuity check: satisfiable ($H(y, q) = \lVert q \rVert$, $\overline{H}(q) = \lVert q \rVert$, $u_0 = 0$, $\bar u = 0$). The family in part 4 ranges over all solutions with the stated properties, and part 3 shows such families exist, so part 4 is not vacuous. The limit $\varepsilon \to 0^+$ uses the filter of right neighbourhoods of $0$, so only positive $\varepsilon$ count, and $\varepsilon^{-1}$ appears only for $\varepsilon > 0$. $\overline{H}$ is a genuine cell constant. No integral, infimum or supremum appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Theorem 4.7.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence`

**Lean:** `PDEBase.HamiltonJacobi.homogenization_cauchy_of_lipschitz_data`, in `PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence`

```lean
PDEBase.HamiltonJacobi.homogenization_cauchy_of_lipschitz_data {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) {K : NNReal}
  {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_bdd : ∃ M, ∀ (x : EuclideanSpace ℝ (Fin n)), |u₀ x| ≤ M)
  (hu₀_lip : LipschitzWith K u₀) :
  ∃ ū,
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
        (fun x x_1 ℓ =>
          PDEBase.HamiltonJacobi.effectiveHamiltonian hH
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
        ū ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)), ū (0, x) = u₀ x) ∧
        (∃ L C,
            0 ≤ L ∧
              0 ≤ C ∧
                ∀ (t : ℝ),
                  0 ≤ t →
                    ∀ (s : ℝ),
                      0 ≤ s →
                        ∀ (x y : EuclideanSpace ℝ (Fin n)),
                          |ū (t, x) - ū (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) ∧
          (∀ (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
              PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
                  (fun x x_1 ℓ =>
                    PDEBase.HamiltonJacobi.effectiveHamiltonian hH
                      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
                  w →
                (∀ (x : EuclideanSpace ℝ (Fin n)), w (0, x) = u₀ x) →
                  (∃ L C,
                      0 ≤ L ∧
                        0 ≤ C ∧
                          ∀ (t : ℝ),
                            0 ≤ t →
                              ∀ (s : ℝ),
                                0 ≤ s →
                                  ∀ (x y : EuclideanSpace ℝ (Fin n)),
                                    |w (t, x) - w (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) →
                    ∀ (t : ℝ), 0 ≤ t → ∀ (x : EuclideanSpace ℝ (Fin n)), w (t, x) = ū (t, x)) ∧
            (∀ (ε : ℝ),
                0 < ε →
                  ∃ u,
                    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
                        (fun x x_1 ℓ =>
                          H (ε⁻¹ • x_1)
                            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
                        u ∧
                      (∀ (x : EuclideanSpace ℝ (Fin n)), u (0, x) = u₀ x) ∧
                        ∃ L C,
                          0 ≤ L ∧
                            0 ≤ C ∧
                              ∀ (t : ℝ),
                                0 ≤ t →
                                  ∀ (s : ℝ),
                                    0 ≤ s →
                                      ∀ (x y : EuclideanSpace ℝ (Fin n)),
                                        |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) ∧
              ∀ (uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
                (∀ (ε : ℝ),
                    0 < ε →
                      PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
                        (fun x x_1 ℓ =>
                          H (ε⁻¹ • x_1)
                            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
                        (uE ε)) →
                  (∀ (ε : ℝ), 0 < ε → ∀ (x : EuclideanSpace ℝ (Fin n)), uE ε (0, x) = u₀ x) →
                    (∀ (ε : ℝ),
                        0 < ε →
                          ∃ L C,
                            0 ≤ L ∧
                              0 ≤ C ∧
                                ∀ (t : ℝ),
                                  0 ≤ t →
                                    ∀ (s : ℝ),
                                      0 ≤ s →
                                        ∀ (x y : EuclideanSpace ℝ (Fin n)),
                                          |uE ε (t, x) - uE ε (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) →
                      ∀ (Kc : Set (ℝ × EuclideanSpace ℝ (Fin n))),
                        IsCompact Kc →
                          Kc ⊆ Set.Ici 0 ×ˢ Set.univ →
                            TendstoUniformlyOn (fun ε => uE ε) ū (nhdsWithin 0 (Set.Ioi 0)) Kc
```

**Proof record:** [[Periodic-Homogenization-Existence.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
