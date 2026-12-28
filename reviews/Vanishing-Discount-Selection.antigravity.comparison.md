Verdict: PASS

## Source Premises and Quantifiers

Source: Hung Vinh Tran, *Hamilton--Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-convextorus.tex:465-469` (Theorem 6.9, `thm: selection problem vanishing discount`; proof at lines 471–514), under the chapter standing hypotheses (`condition H convex in torus`, lines 18–24) and discounted cell problem setup (`eq: v lam`, lines 31–33):

- **Dimension and setting (standing):** $n \in \mathbb{N}$ (`ℝⁿ`, with $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$).
- **Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$:**
  1. $H \in C(\mathbb{T}^n \times \mathbb{R}^n)$: continuous jointly in $(y, p)$ and $\mathbb{Z}^n$-periodic in $y$.
  2. Coercive in $p$ uniformly in $y$: $\lim_{\lVert p \rVert \to \infty} H(y, p) = +\infty$ uniformly in $y \in \mathbb{T}^n$.
  3. Convex in $p$: for every $y \in \mathbb{T}^n$, $p \mapsto H(y, p)$ is convex on $\mathbb{R}^n$.
- **Discounted solution and effective Hamiltonian:** For each $\lambda > 0$, $v^\lambda \in C(\mathbb{T}^n)$ is the unique viscosity solution of $\lambda v^\lambda + H(y, Dv^\lambda) = 0$ in $\mathbb{T}^n$, and $\overline{H}(0) \in \mathbb{R}$ is the ergodic constant at $p = 0$.
- **Conclusion:** There exists $v_0 \in C(\mathbb{T}^n)$ (depending only on $n$ and $H$) such that $v^\lambda + \overline{H}(0)/\lambda \to v_0$ uniformly on $\mathbb{T}^n$ as $\lambda \to 0^+$.

## Statement and Note Comparison

Checked against `vault/PDEBase/HamiltonJacobi/Vanishing-Discount-Selection.md` and `Challenges/PDEBase/HamiltonJacobi/VanishingDiscountSelection.lean:62-69` (using `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43-48,74-77` and `lean/PDEBase/Spec/HamiltonJacobi/DiscountedCell.lean:34-42`):

- **Type and geometry:** Functions on $\mathbb{T}^n$ are modeled as $\mathbb{Z}^n$-periodic functions on `EuclideanSpace ℝ (Fin n)`. In the conclusion, `∃ v₀ : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v₀ ∧ TendstoUniformly ... v₀ (𝓝[>] 0)` does not explicitly write a periodicity predicate on `v₀`, which is mathematically equivalent to $v_0 \in C(\mathbb{T}^n)$ because for every $\lambda > 0$, `discountedCellSolution hH lam 0` is $\mathbb{Z}^n$-periodic by construction and `effectiveHamiltonian hH 0 / lam` is constant in $y$, so uniform convergence on `EuclideanSpace ℝ (Fin n)` forces `v₀` to be $\mathbb{Z}^n$-periodic as well. (When `n = 0`, $\mathbb{R}^0 = \mathbb{T}^0$ is a point and the conclusion holds trivially.)
- **Hypotheses:** `hH : IsPeriodicCoerciveHamiltonian H` bundles joint continuity (`hH.continuous`), $\mathbb{Z}^n$-periodicity in $y$ (`hH.periodic`), and uniform coercivity in $p$ (`hH.coercive`), and `hconv : ∀ y, ConvexOn ℝ Set.univ (H y)` states convexity in $p$ for every $y$. All match `condition H convex in torus` (lines 18–24).
- **Non-vacuity and junk-value check:**
  - Witness: $H(y, p) = \lVert p \rVert^2 - \sin(2\pi y_1)$ (for $n \ge 1$, or $\lVert p \rVert^2$ for $n = 0$) satisfies `IsPeriodicCoerciveHamiltonian H` and `∀ y, ConvexOn ℝ Set.univ (H y)`.
  - `discountedCellSolution hH lam 0` (`DiscountedCell.lean:34-42`) uses `Classical.epsilon` to pick the unique bounded continuous viscosity solution of $\lambda v + H(y, Dv) = 0$ for `0 < lam` and defaults to `0` for `lam ≤ 0`. Because `TendstoUniformly` is along `𝓝[>] 0 = nhdsWithin 0 (Set.Ioi 0)`, every point in the filter has `0 < lam`, so neither the `lam ≤ 0` junk branch nor division by zero in `effectiveHamiltonian hH 0 / lam` is ever visited.
- **Constants and witness dependencies:** `v₀` is quantified existentially inside `(n, H, hH, hconv)` and does not depend on $\lambda$; convergence is uniform over all `y : EuclideanSpace ℝ (Fin n)` as `lam → 0⁺`, matching the source.
- **Misprints and note disclosure:** `paper_registry/misprints/Tran2021.md` row 14 records an unrelated duplicate LaTeX label (`eq: new formula v lam`) with no impact on Theorem 6.9. The `## Fidelity` section of `vault/PDEBase/HamiltonJacobi/Vanishing-Discount-Selection.md` accurately discloses the $\mathbb{Z}^n$-periodic lift to $\mathbb{R}^n$, automatic periodicity of the uniform limit `v₀`, and `𝓝[>] 0` filtering.
- **Coherence warnings:** `mfg.py coherence` reports no warnings (`NO COHERENCE WARNINGS`).

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | standing | Ambient Euclidean/torus dimension $n$ in `chapter-convextorus.tex:18-24,465-469` |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Hamiltonian $H(y, p)$ lifted from $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-convextorus.tex:18`) |
| `(hH : IsPeriodicCoerciveHamiltonian H)` | source | Bundled periodic coercive Hamiltonian assumptions (`condition H convex in torus`, lines 18–24) |
| `hH.continuous : Continuous (Function.uncurry H)` | source | $H \in C(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-convextorus.tex:18`) |
| `hH.periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | source | $\mathbb{Z}^n$-periodicity in $y$ representing $\mathbb{T}^n$ (`chapter-convextorus.tex:18`) |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ \lVert p \rVert → M ≤ H y p` | source | Coercivity $\lim_{\lVert p \rVert \to \infty} H(y, p) = +\infty$ uniformly in $y$ (`chapter-convextorus.tex:21`) |
| `(hconv : ∀ y, ConvexOn ℝ Set.univ (H y))` | source | Convexity of $p \mapsto H(y, p)$ for each $y$ (`condition H convex in torus`, line 22) |
