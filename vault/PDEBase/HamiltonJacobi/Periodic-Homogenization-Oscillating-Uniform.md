---
type: "theorem"
title: "Oscillating Cauchy problems have solutions with Lipschitz bounds uniform in epsilon"
summary: "For a periodic coercive Hamiltonian H and bounded Lipschitz u0, there are L, C >= 0 such that for every epsilon > 0 the problem u_t + H(x/epsilon, Du) = 0, u(0, .) = u0, has a viscosity solution with |u(t, x) - u(s, y)| <= L |x - y| + C |t - s|."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.exists_uniform_lipschitz_solution_oscillating"]
challenge: "Challenges.PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]], $K \ge 0$, and let $u_0 : \mathbb{R}^n \to \mathbb{R}$ be bounded and $K$-Lipschitz. There are $L, C \ge 0$ such that for every $\varepsilon > 0$ there is $u : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ with

1. $u$ a [[Viscosity-Solution]] on $(0, \infty) \times \mathbb{R}^n$ of $\partial_t u + H(x/\varepsilon, Du) = 0$, where $x/\varepsilon$ is $\varepsilon^{-1} x$ and the spatial gradient of a test function is turned into a vector by the Riesz isomorphism;
2. $u(0, x) = u_0(x)$ for every $x$;
3. $\lvert u(t, x) - u(s, y) \rvert \le L \lVert x - y \rVert + C \lvert t - s \rvert$ for all $t, s \ge 0$ and $x, y$.

$L$ and $C$ are chosen before $\varepsilon$.

## Why it matters

This is Step 1 of the proof of Theorem 4.7: the a priori estimates, uniform in $\varepsilon$, from which the Arzelà–Ascoli theorem extracts a convergent subsequence. Together with uniqueness it replaces the hypotheses of part 3 of [[Periodic-Homogenization-Cauchy]], where the solutions and their bounds were assumed.

## Proof idea

Let $C_0$ bound $\lvert H(y, q) \rvert$ for $\lVert q \rVert \le K$, which exists by periodicity and continuity, and let $L \ge K$ be such that $H(y, q) \ge C_0$ for $\lVert q \rVert \ge L$, by coercivity. These constants hold for $H(x/\varepsilon, q)$ for every $\varepsilon$, since rescaling $x$ does not change the range of $H$. The existence theorem for bounded Lipschitz data with explicit constants (Tran's remark after Theorem 1.38, proved in the library by mollifying $u_0$) gives, for each $\varepsilon$, a solution with $\lvert u(t, x) - u(s, y) \rvert \le L \lVert x - y \rVert + C_0 \lvert t - s \rvert$.

## Fidelity

1. Tran (2021), proof of Theorem 4.7, Step 1, `chapter-periodic.tex`, lines 481–485, which quotes Theorem 1.38 (`a priori estimate gives uniqueness`, `chapter1-HJ.tex`, lines 1911–1918) for $\lVert u^\varepsilon_t \rVert_\infty + \lVert Du^\varepsilon \rVert_\infty \le C$ independent of $\varepsilon$; existence for $u_0 \in \mathrm{BUC} \cap \mathrm{Lip}$ is the remark after Theorem 1.38, `chapter1-HJ.tex`, line 1919.
2. Differences from the book:
   - The book's Step 1 bounds the solution $u^\varepsilon$ assumed given; the Lean also constructs it, for each $\varepsilon$, and states the bound as a Lipschitz bound in space and time for $t, s \ge 0$ rather than as $L^\infty$ bounds on $u_t$ and $Du$.
   - Theorem 1.38 assumes `con:H-coercive` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for every $R$, and uniform coercivity) and no Lipschitz structure condition. For each $\varepsilon$, $H(x/\varepsilon, p)$ satisfies it, by periodicity, continuity and coercivity of $H$. The book leaves implicit why its constant $C$ is independent of $\varepsilon$: it depends on $H(x/\varepsilon, \cdot)$ only through the bound of $\lvert H\rvert$ on $\{\lVert p\rVert \le K\}$ and a coercivity radius at that level, and rescaling $x$ changes neither. The Lean makes this explicit by quantifying $L$ and $C$ before $\varepsilon$, as the Proof idea describes.
   - The book has no separate statement; it is a step of a proof.
3. Vacuity check: satisfiable ($H(y, q) = \lVert q \rVert$, $u_0 = 0$, $u = 0$ for every $\varepsilon$, $L = C = 0$). $L$ and $C$ are quantified before $\varepsilon$, so the uniformity is real. Division by $\varepsilon$ is $\varepsilon^{-1}$ with $\varepsilon > 0$. No integral, infimum or supremum appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Theorem 4.7.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence`

**Lean:** `PDEBase.HamiltonJacobi.exists_uniform_lipschitz_solution_oscillating`, in `PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence`

```lean
PDEBase.HamiltonJacobi.exists_uniform_lipschitz_solution_oscillating {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) {K : NNReal}
  {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_bdd : ∃ M, ∀ (x : EuclideanSpace ℝ (Fin n)), |u₀ x| ≤ M)
  (hu₀_lip : LipschitzWith K u₀) :
  ∃ L C,
    0 ≤ L ∧
      0 ≤ C ∧
        ∀ (ε : ℝ),
          0 < ε →
            ∃ u,
              PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
                  (fun x x_1 ℓ =>
                    H (ε⁻¹ • x_1) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
                  u ∧
                (∀ (x : EuclideanSpace ℝ (Fin n)), u (0, x) = u₀ x) ∧
                  ∀ (t : ℝ),
                    0 ≤ t →
                      ∀ (s : ℝ),
                        0 ≤ s →
                          ∀ (x y : EuclideanSpace ℝ (Fin n)),
                            |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + C * |t - s|
```

**Proof record:** [[Periodic-Homogenization-Oscillating-Uniform.proof]]

## Lean dependencies

- [[Periodic-Coercive-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
