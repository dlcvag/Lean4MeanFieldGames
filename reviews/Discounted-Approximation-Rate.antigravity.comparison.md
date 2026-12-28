# Fidelity audit: `Discounted-Approximation-Rate`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Discounted-Approximation-Rate.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_rate` and `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_scaled_discounted_rate` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:31-54`, proved in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:205-212, 291-299`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonian` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonian.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Exercise `rate of convergence in cell problem` (lines 376–383) and Corollary 4.6 (`coro: rate E-p`, lines 414–423; standing assumptions lines 32, 72–78)
- **Fingerprint:** `c20d058539f09475d9a6c10111c8448a41d6feeb30d4e3d0bcf20271055b278e`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Standing assumptions (lines 32, 72–78):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous (line 32), $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`, lines 72–74), and coercive uniformly in $y$ (`\eqref{H coercive}`, lines 76–78).
- **Exercise `rate of convergence in cell problem` (lines 376–383):** Fix $p \in \mathbb{R}^n$, and consider the unique viscosity solution $v^\lambda$ of the discounted problem $\lambda v^\lambda + H(y, p + Dv^\lambda) = 0$ on $\mathbb{R}^n$ (`\eqref{discounted lambda - proof of cell problem}`, lines 269–281). Then there exists a constant $C > 0$ independent of $\lambda > 0$ such that $\|\lambda v^\lambda(\cdot) + \overline{H}(p)\|_{L^\infty(\mathbb{T}^n)} \le C\lambda$ for all $\lambda > 0$.
- **Corollary 4.6 (`coro: rate E-p`, lines 414–423):** With $u^\lambda(x) := \lambda v^\lambda(x/\lambda)$ solving $u^\lambda(x) + H(x/\lambda, p + Du^\lambda(x)) = 0$ in $\mathbb{R}^n$ (`\eqref{eq: homogenization of static problem}`, lines 396–404), there is a constant $C > 0$ independent of $\lambda$ such that $\|u^\lambda + \overline{H}(p)\|_{L^\infty(\mathbb{R}^n)} \le C\lambda$ (and hence $u^\lambda \to -\overline{H}(p)$ uniformly in $\mathbb{R}^n$ as $\lambda \to 0$).

## Binder and hypothesis table

Every outer and inner binder and hypothesis, and every field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` (shared by `exists_discounted_rate` and `exists_scaled_discounted_rate`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n$ (lines 32, 378, 416); also valid at $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ (line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$ (Chapter 4 introduction, line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `source` | $\mathbb{Z}^n$-periodicity (`H periodic`, lines 72–74; lines 377, 415). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p` | `source` | Uniform coercivity (`H coercive`, lines 76–78; lines 377, 415). |
| `p : EuclideanSpace ℝ (Fin n)` | `source` | Fixed parameter $p \in \mathbb{R}^n$ (lines 378, 416). |
| Inner `lam : ℝ` and `0 < lam` | `source` | Discount parameter $\lambda > 0$ quantified inside the existential `C` (lines 379, 417). |
| Inner `w : EuclideanSpace ℝ (Fin n) → ℝ`, `Continuous w`, `Bornology.IsBounded (Set.range w)`, and `IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) w` | `source` | Any bounded continuous viscosity solution of $\lambda w + H(y, p + Dw) = 0$ on $\mathbb{R}^n$ (`\eqref{discounted lambda - proof of cell problem}`, lines 270–281, 378, 396–403), which uniquely equals Tran's $v^\lambda$. |

## Constants and witness dependencies

- In both `exists_discounted_rate` and `exists_scaled_discounted_rate`, `∃ C : ℝ, 0 ≤ C ∧ ∀ lam > 0, ∀ w, ...` places `C` outside `lam`, `w`, and the spatial point `y` or `x`. Hence `C` depends only on `n`, `H`, and `p`, and is strictly independent of `λ > 0`, matching Tran's statement verbatim.

## Comparison checks

- **Source against note:** Faithful. Tran states $C > 0$ for the unique periodic solution $v^\lambda$ and concludes $u^\lambda \to -\overline{H}(p)$ uniformly; Lean states $C \ge 0$ for every bounded continuous solution $w$ (equivalent, since $v^\lambda$ is the unique bounded continuous solution), states the PDE and bound for $\lambda w(\lambda^{-1} \cdot)$ in part 2 (from which uniform convergence follows immediately), and documents these choices in Fidelity. Minor metadata note: `sources` in YAML front matter is empty (`[]`), while the Fidelity section cites Tran (2021).
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Discounted-Approximation-Rate.md`, `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:31-54`, and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:205-212, 291-299`. Scalar multiplication `lam⁻¹ • x` represents $x/\lambda$ faithfully because `0 < lam`. Under `hH`, `effectiveHamiltonian hH p` is the unique cell constant $\overline{H}(p)$.
- **Vacuity and junk values:** Non-vacuous: for every `hH`, `p`, and `lam > 0`, a periodic bounded continuous solution $w = v^\lambda$ exists by `exists_discounted_solution` (`Discounted-Cell-Problem`), and concretely $n = 1$, $H(y, q) = \|q\|^2$, $p = 0$, $C = 0$, $w \equiv 0$ satisfies all hypotheses and conclusions. No junk derivatives, integrals, infima, suprema, or divisions appear (scalar inversion `lam⁻¹` is guarded by `0 < lam`).
- **Readability and weak targets:** Clear, faithful statements capturing both the rate exercise and Corollary 4.6.
- **Challenge configuration:** Both `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_rate` and `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_scaled_discounted_rate` are listed in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonian.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** Zero warnings or problems for `Discounted-Approximation-Rate`, and no zero-argument `Prop` definitions in its closure.
