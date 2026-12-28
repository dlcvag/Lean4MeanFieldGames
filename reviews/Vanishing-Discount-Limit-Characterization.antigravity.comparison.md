Verdict: PASS

## Premises reconstructed from the source

Source: Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-convextorus.tex`, Theorem 6.10 (`thm: selection problem vanishing discount with characterization`, lines 527–538; proof lines 546–606), under the standing assumptions `condition H convex in torus` (lines 18–24), the compact-control reduction `eq: H linear growth` (lines 96–109), and the set $\mathcal{M}_0$ of minimizing measures (lines 518–525).

From the source before comparing against the note and Lean:
- Ambient torus dimension $n \in \mathbb{N}$ ($\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$).
- $H \in C(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies `condition H convex in torus`:
  1. $\lim_{\lvert p \rvert \to \infty} \min_{y \in \mathbb{T}^n} H(y, p) = +\infty$, and
  2. $p \mapsto H(y, p)$ is convex for every $y \in \mathbb{T}^n$.
- Reduced representation understood from lines 96–105 and 520–524: $h > 0$ and $L \in C(\mathbb{T}^n \times \overline{B}_h)$ with $H(y, p) = \max_{\lvert v \rvert \le h} (p \cdot v - L(y, v))$ for all $(y, p)$.
- For $\lambda > 0$, $v^\lambda \in \mathrm{Lip}(\mathbb{T}^n)$ is the unique viscosity solution to $\lambda v^\lambda + H(y, Dv^\lambda) = 0$ in $\mathbb{T}^n$.
- $\mathcal{M}_0 = \{\mu \in \mathcal{P} \cap \mathcal{G}_0' : \int_{\mathbb{T}^n \times \overline{B}_h} L(y, v)\, d\mu(y, v) = -\overline{H}(0)\}$, and $\mathcal{E}$ is the family of subsolutions $v$ to the cell problem $H(y, Dv) = \overline{H}(0)$ satisfying $\langle \mu, v \rangle \le 0$ for all $\mu \in \mathcal{M}_0$.
- **Conclusion:** As $\lambda \to 0^+$, $\{v^\lambda + \lambda^{-1} \overline{H}(0)\}_{\lambda > 0}$ converges in $C(\mathbb{T}^n)$ to $v^0 = \sup_{v \in \mathcal{E}} v$.

## Statement comparison (source vs. note vs. Lean) and verification of generalization

- **Source vs. Note (`vault/PDEBase/HamiltonJacobi/Vanishing-Discount-Limit-Characterization.md`) vs. Challenge (`Challenges/PDEBase/HamiltonJacobi/VanishingDiscountSelection.lean:85-105`):**
  1. **Standing assumptions & explicit reduced form `hHL`:** `IsPeriodicCoerciveHamiltonian H` (`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43-48`) encodes continuity, $\mathbb{Z}^n$-periodicity in $y$, and uniform coercivity in $p$, matching `condition H convex in torus` (since $\mathbb{T}^n$ is compact), and `hconv` encodes convexity in $p$. The compact-control reduction (`h > 0`, `L : PeriodicContinuousBall n h`, `hHL : ∀ y p, H y p = evalHamiltonian h L.1 y p`), implicit in the book's definition of $\mathcal{M}_0$, is stated explicitly as a hypothesis in both the note and Lean (`plan.md` section 7).
  2. **Faithful representation of $\mathcal{M}_0$ via real-linear functionals (`M₀`, `plan.md` section 14):** Any real-linear functional $\ell$ satisfying Condition 2 (`ℓ f = 1` whenever `f.1(y, v) = 1` on $\mathbb{R}^n \times \overline{B}_h$) automatically kills every `g` vanishing on $\mathbb{R}^n \times \overline{B}_h$ (`ℓ g = ℓ(1 + g) - ℓ(1) = 1 - 1 = 0`), so $\ell$ depends only on values inside $\mathbb{T}^n \times \overline{B}_h$. Moreover, every $f$ nonnegative on $\mathbb{R}^n \times \overline{B}_h$ belongs to `evalConeZero h` via the constant pair $(f, 0)$ (since $H_f(y, 0) = \sup_{\lvert v \rvert \le h}(-f(y, v)) \le 0$), so Condition 1 (`0 ≤ ℓ f` on `evalConeZero h`) forces positivity on nonnegative functions (`|ℓ f| ≤ ‖f‖_{∞}`). By the Riesz representation theorem, `M₀` is bijectively the book's $\mathcal{M}_0$ of Radon probability measures in $\mathcal{G}_0'$ with $\int L\, d\mu = -\overline{H}(0)$.
  3. **Subsolution class `E`, limit `v⁰`, and filter `𝓝[>] 0`:** `periodicLipschitzSubsolutions H (effectiveHamiltonian hH 0)` (`lean/PDEBase/Spec/HamiltonJacobi/AubrySet.lean:43-47`) captures all cell-problem subsolutions (coercivity makes any continuous periodic subsolution Lipschitz), and quantifying `∀ hv : IsPeriodicContinuousOnBall h fun q => v q.1, ℓ ⟨fun q => v q.1, hv⟩ ≤ 0` avoids arbitrary witnesses for $v(y)$ as a cost on $\mathbb{R}^n \times \overline{B}_h$. The pointwise `sSup ((fun v => v y) '' E)` is over a nonempty bounded set (Theorem 6.6 gives $\mathcal{M}_0 \ne \emptyset$, and accumulation points of $v^\lambda + \lambda^{-1}\overline{H}(0)$ lie in `E`), so `TendstoUniformly` rules out `sSup` junk `0`. Using `𝓝[>] 0` (`λ > 0`) excludes `λ ≤ 0` junk in `discountedCellSolution` and `0`-division in `effectiveHamiltonian hH 0 / lam`. Notice `hconv` is present cleanly as the source's hypothesis (in fact implied by `hHL`, since `evalHamiltonian h L.1 y` is convex as a `sSup` of affine maps).

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $n = 1, H(y, p) = \sup_{\lvert v \rvert \le 1}(p v - L(y, v))$ with $h = 1, L(y, v) = \frac{1}{2} \lvert v \rvert^2 + \sin(2\pi y)$, which satisfies `IsPeriodicCoerciveHamiltonian`, `hconv`, and `hHL`.
- **Junk values:** Restricted filter `𝓝[>] 0` prevents `lam ≤ 0` division/conditional junk; Condition 2 eliminates functionals depending on values outside `closedBall 0 h`; `TendstoUniformly` to pointwise `sSup` prevents `sSup` junk from passing.
- **Coherence:** No coherence warnings reported for this note.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | standing | Torus dimension $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$ in `chapter-convextorus.tex`. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Hamiltonian $H(y, p)$ in Theorem 6.10. |
| `(hH : IsPeriodicCoerciveHamiltonian H)` | source | Chapter 4/6 periodic coercivity and continuity assumptions (`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43-48`). |
| `hH.continuous : Continuous (Function.uncurry H)` | source | $H \in C(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-convextorus.tex`, line 18). |
| `hH.periodic : ∀ k y p, H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | source | $\mathbb{Z}^n$-periodicity of $H$ representing $\mathbb{T}^n$ (line 18). |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ \lVert p \rVert → M ≤ H y p` | source | Coercivity $\lim_{\lvert p \rvert \to \infty} \min_y H(y, p) = +\infty$ (line 21). |
| `(hconv : ∀ y, ConvexOn ℝ Set.univ (H y))` | source | Convexity of $p \mapsto H(y, p)$ for every $y$ (`condition H convex in torus`, line 22). |
| `{h : ℝ}` | standing | Control ball radius $h > 0$ from the Chapter 6 reduction (`chapter-convextorus.tex`, lines 96–105, 520). |
| `(hh : 0 < h)` | standing | Positivity of radius `h` (line 105). |
| `(L : PeriodicContinuousBall n h)` | standing | Continuous periodic cost $L \in C(\mathbb{T}^n \times \overline{B}_h)$ defining $\mathcal{M}_0$ (lines 97–100, 520–524). |
| `(hHL : ∀ y p, H y p = evalHamiltonian h L.1 y p)` | standing | Reduced optimal-control representation `H = H_L` underlying Theorem 6.10 (lines 96–105, explicit in note Fidelity). |
