# Fidelity audit: `Periodic-Homogenization-Existence`

- **Note:** `vault/PDEBase/HamiltonJacobi/Periodic-Homogenization-Existence.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.homogenization_cauchy_of_lipschitz_data` (`Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:91-136`, proved in `lean/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:393-437`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence` (`Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, standing assumptions (line 32, `\eqref{H periodic}` lines 72–74, `\eqref{H coercive}` lines 76–78), Theorem 4.7 (`Homogenization for Cauchy problem - classical setting`, lines 430–447), heuristic proof (lines 478–538), Remark 4.8 (lines 541–552), and rigorous proof (lines 561–646), using Theorem 1.38 / Remark 1.37 (`literature/books/Tran2021/chapter1-HJ.tex`, lines 1874–1919).
- **Fingerprint:** `bebdf672cbfc8d33ddbaf6581c9c1c3f186ca4a994a1c1d083379953f232494c`

Verdict: PASS

## Premises from the source (reconstructed before reading Lean)

In Tran (2021), Chapter 4 (`literature/books/Tran2021/chapter-periodic.tex`):
- **Standing assumptions (lines 32, 71–78):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous, $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`), and uniformly coercive in $p$ (`\eqref{H coercive}`).
- **Theorem 4.7 (`Homogenization for Cauchy problem - classical setting`, lines 430–447):** Assume $H$ satisfies `\eqref{H periodic}` and `\eqref{H coercive}`, and $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$. For each $\varepsilon > 0$, let $u^\varepsilon$ be the unique (Lipschitz, by Theorem 1.38 / Remark 1.37) viscosity solution of
  $$u_t^\varepsilon(x, t) + H\!\left(\frac{x}{\varepsilon}, Du^\varepsilon(x, t)\right) = 0 \quad \text{in } \mathbb{R}^n \times (0, \infty), \qquad u^\varepsilon(x, 0) = u_0(x) \quad \text{on } \mathbb{R}^n.$$
  Then, as $\varepsilon \to 0^+$, $u^\varepsilon$ converges locally uniformly on $\mathbb{R}^n \times [0, \infty)$ to $u$, where $u$ is the unique (Lipschitz, Step 3 line 534) viscosity solution of the effective Cauchy problem
  $$u_t + \overline{H}(Du) = 0 \quad \text{in } \mathbb{R}^n \times (0, \infty), \qquad u(x, 0) = u_0(x) \quad \text{on } \mathbb{R}^n.$$

## Binder and hypothesis table

Every binder, hypothesis, and field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Ambient spatial dimension of $\mathbb{R}^n$ (includes $n = 0$). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Autonomous Hamiltonian $H(y, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$ (lines 32, 431). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `continuous : Continuous (Function.uncurry H)` | standing | Standing joint continuity of $H$ in Chapter 4 (line 32). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `periodic : ∀ (k : Fin n → ℤ) (y p), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | source | $\mathbb{Z}^n$-periodicity `\eqref{H periodic}` (lines 72–74, 431). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | source | Uniform coercivity `\eqref{H coercive}` (lines 76–78, 431). |
| `{K : ℝ≥0}` | source | Explicit nonnegative Lipschitz constant of $u_0 \in \mathrm{Lip}(\mathbb{R}^n)$ (line 432). |
| `{u₀ : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Initial datum $u_0$ (lines 432, 437, 444). |
| `(hu₀_bdd : ∃ M : ℝ, ∀ x, abs (u₀ x) ≤ M)` | source | Boundedness part of $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$ (line 432). |
| `(hu₀_lip : LipschitzWith K u₀)` | source | Lipschitz part of $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$ (line 432; automatically implies uniform continuity on $\mathbb{R}^n$). |

No `excess` hypotheses appear.

## Constants and witness dependencies

- The existentially quantified effective solution `ū : ℝ × EuclideanSpace ℝ (Fin n) → ℝ` and its space-time Lipschitz constants `L, C ≥ 0` depend only on `n`, `H`, and `u₀` (uniquely determined on `[0, ∞) × ℝⁿ` among space-time Lipschitz viscosity solutions of the effective Cauchy problem).
- For each `ε > 0`, the existential oscillating solution `u` (conjunct 5) guarantees that the universal family quantification in conjunct 6 is non-vacuous.
- In conjunct 6, `uE` ranges over every family of space-time Lipschitz viscosity solutions of the oscillating problems with initial value `u₀` (even with Lipschitz constants allowed to depend on `ε`), and converges uniformly to `ū` on every compact subset `Kc ⊆ [0, ∞) × ℝⁿ` as `ε → 0⁺` (`nhdsWithin 0 (Set.Ioi 0)`), which on the locally compact space `[0, ∞) × ℝⁿ` is equivalent to locally uniform convergence on `[0, ∞) × ℝⁿ`.

## Comparison checks

- **Source against note:** Faithful. Captures the full Theorem 4.7 under the book's exact standing hypotheses (`H` continuous, periodic, coercive; `u₀ ∈ BUC ∩ Lip`), without any `H`-Lipschitz structure condition or assumed oscillating solutions/bounds. The space-time Lipschitz uniqueness class (matching Theorem 1.38 / Remark 1.37), the compact-subset formulation of locally uniform convergence on `[0, ∞) × ℝⁿ`, and the handling of oscillating solutions are all transparently documented in `## Statement` and `## Fidelity`.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Periodic-Homogenization-Existence.md`, `Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:91-136`, and `lean/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:393-437`.
- **Vacuity and junk values:** Non-vacuous: take $H(y, q) = \lVert q \rVert$, $\overline{H}(q) = \lVert q \rVert$, $u_0 \equiv 0$, $\bar u \equiv 0$, $u^\varepsilon \equiv 0$ (also valid at $n = 0$ with $\bar u(t, 0) = u^\varepsilon(t, 0) = u_0(0) - H(0, 0)\,t$). `ε⁻¹ • x` appears only under `0 < ε`, and `nhdsWithin 0 (Set.Ioi 0)` tests only `ε > 0`. Under `hH`, `effectiveHamiltonian hH` is the unique genuine cell constant (`Cell-Problem-Existence`). No integrals, suprema, or infima appear.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.homogenization_cauchy_of_lipschitz_data` is listed in `Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `1306 notes, 0 problems` with zero mechanical warnings or zero-argument `Prop` definitions in the closure of `homogenization_cauchy_of_lipschitz_data`.
