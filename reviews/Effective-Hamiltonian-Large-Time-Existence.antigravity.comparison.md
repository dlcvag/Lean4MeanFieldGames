# Fidelity audit: `Effective-Hamiltonian-Large-Time-Existence`

- **Note:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Large-Time-Existence.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_unique_tendstoUniformly_effectiveHamiltonian` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean:35-56`, proved in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean:247-267`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, standing assumptions (line 32, `\eqref{H periodic}` lines 72–74, `\eqref{H coercive}` lines 76–78) and Theorem 4.12 (`thm:H bar large time average`, lines 804–819, first proof lines 821–845), together with Cauchy well-posedness from `literature/books/Tran2021/chapter1-HJ.tex`, Theorem 1.38 (lines 1911–1918) and Remark 1.37 (line 1904).
- **Fingerprint:** `16fe39de744a1b2216336890141c4208ee9715a26ef264d8d4720228a1a476cf`

Verdict: PASS

## Premises from the source (reconstructed before reading Lean)

In Tran (2021), Chapter 4 (`literature/books/Tran2021/chapter-periodic.tex`):
- **Standing assumptions (lines 32, 71–78):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous, $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`: $H(y + k, p) = H(y, p)$ for all $k \in \mathbb{Z}^n$), and uniformly coercive in $p$ (`\eqref{H coercive}`: $\lim_{\lvert p \rvert \to \infty} H(y, p) = +\infty$ uniformly in $y \in \mathbb{R}^n$).
- **Theorem 4.12 (`thm:H bar large time average`, lines 804–819):** Under `\eqref{H periodic}` and `\eqref{H coercive}`, fix $p \in \mathbb{R}^n$ and consider the Cauchy problem `\eqref{Cauchy problem to compute effective H}`:
  $$w_t + H(y, p + Dw) = 0 \quad \text{in } \mathbb{T}^n \times (0, \infty), \qquad w(y, 0) = 0 \quad \text{on } \mathbb{T}^n.$$
  Let $w(y, t)$ be the unique (Lipschitz, by Chapter 1 Theorem 1.38 / Remark 1.37) viscosity solution to `\eqref{Cauchy problem to compute effective H}`. Then
  $$\lim_{t \to \infty} \frac{w(y, t)}{t} = -\overline{H}(p) \qquad \text{uniformly for } y \in \mathbb{T}^n.$$

## Binder and hypothesis table

Every binder, hypothesis, and field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Ambient spatial dimension of $\mathbb{R}^n$ (includes $n = 0$). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Autonomous Hamiltonian $H(y, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$ (lines 32, 73, 805). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `continuous : Continuous (Function.uncurry H)` | standing | Standing joint continuity of $H$ in Chapter 4 (line 32). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `periodic : ∀ (k : Fin n → ℤ) (y p), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | source | $\mathbb{Z}^n$-periodicity `\eqref{H periodic}` (lines 72–74, cited in Theorem 4.12 line 805). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | source | Uniform coercivity `\eqref{H coercive}` (lines 76–78, cited in Theorem 4.12 line 805). |
| `(p : EuclideanSpace ℝ (Fin n))` | source | Fixed momentum $p \in \mathbb{R}^n$ (Theorem 4.12, line 806). |

No `excess` hypotheses appear.

## Constants and witness dependencies

- The existentially quantified solution `w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ` and its space-time Lipschitz constants `L, C ≥ 0` depend only on `n`, `H`, and `p`, matching Theorem 4.12 and Theorem 1.38.
- The uniqueness clause fixes `w` uniquely on `[0, ∞) × ℝⁿ` among all space-time Lipschitz viscosity solutions of `w_t + H(y, p + Dw) = 0` on `(0, ∞) × ℝⁿ` with `w(0, ·) = 0`. Values for `t < 0` are irrelevant to the Cauchy problem and properly left unconstrained.
- Spatial $\mathbb{Z}^n$-periodicity of `w` for `t ≥ 0` follows directly from the uniqueness clause by translating `y ↦ y + k` (since `H` is $\mathbb{Z}^n$-periodic in `y`), and is also stated explicitly as `periodic_of_shifted_solution` (`[[Effective-Hamiltonian-Large-Time-Periodic]]`) in the same challenge file.

## Comparison checks

- **Source against note:** Faithful. Captures Theorem 4.12 together with existence and uniqueness of `w` from Theorem 1.38 / Remark 1.37. Differences between the $\mathbb{T}^n$ formulation and the $\mathbb{R}^n$ Lipschitz-uniqueness formulation are transparently documented in `## Statement` and `## Fidelity` (items 1–2).
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Large-Time-Existence.md`, `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean:35-56`, and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean:247-267`. In `IsViscositySolution (Ioi 0) ...`, `(0, ∞)` is open so relative local extrema coincide with ambient local extrema, `InnerProductSpace.toDual.symm` isometrically converts the spatial Fréchet derivative to a vector in `ℝⁿ`, and `TendstoUniformly (fun t y => w (t, y) / t) (fun _ => -effectiveHamiltonian hH p) atTop` matches uniform convergence to $-\overline{H}(p)$ over $y \in \mathbb{R}^n$ as $t \to \infty$.
- **Vacuity and junk values:** Non-vacuous: for $H(y, q) = \lVert q \rVert^2$ and $p = 0$, $w \equiv 0$ is the unique Lipschitz solution and $\overline{H}(0) = 0$; also holds at $n = 0$ with $w(t, 0) = -H(0, 0)\,t$. In `w (t, y) / t`, the junk value `0 / 0 = 0` at `t = 0` is irrelevant along `Filter.atTop`. Under `hH`, `effectiveHamiltonian hH p` (`Classical.epsilon (IsCellConstant H p)`) is the unique genuine cell constant (`Cell-Problem-Existence`). No integrals, suprema, or infima appear.
- **Challenge configuration:** `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.json` lists `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_unique_tendstoUniformly_effectiveHamiltonian` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` on this branch reports 1 unrelated problem (`docs/ledger.csv` out of date, refreshed on audit commit) and zero warnings or zero-argument `Prop` definitions for `Effective-Hamiltonian-Large-Time-Existence`.
