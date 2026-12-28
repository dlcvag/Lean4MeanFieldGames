# Fidelity audit: `Cauchy-Existence-Uniqueness-Lipschitz-Data`

- **Note:** `vault/PDEBase/HamiltonJacobi/Cauchy-Existence-Uniqueness-Lipschitz-Data.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_lipschitz_data` and `PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_lipschitz_data` (`Challenges/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:60-116`, proved in `lean/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:207, 415`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData` (`Challenges/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter1-HJ.tex`, Theorem 1.38 (`a priori estimate gives uniqueness`, lines 1911–1918), the remark sentence immediately following it (`u_0 ∈ BUC(ℝ^n) ∩ Lip(ℝ^n)`, line 1919), and Remark 1.37 (lines 1874–1909), under standing assumption `\eqref{con:H-coercive}` (lines 1806–1809).
- **Fingerprint:** `4cd4c07795351c790683f713c834455a136d07731676645882fa13030bb1d145`

Verdict: PASS

## Premises from the source (reconstructed before reading Lean)

In Tran (2021), Chapter 1 (`literature/books/Tran2021/chapter1-HJ.tex`, lines 1790–1812, 1874–1919):
- **Cauchy problem (`\eqref{Lec10Cauchy}`, lines 1790–1795):** $u_t(x, t) + H(x, Du(x, t)) = 0$ in $\mathbb{R}^n \times (0, \infty)$ with $u(x, 0) = u_0(x)$ on $\mathbb{R}^n$.
- **Assumption `\eqref{con:H-coercive}` (lines 1806–1809):** $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for every $R > 0$, and $\lim_{|p| \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$. (No Lipschitz structure condition `\eqref{con:H-Lip}` is assumed.)
- **Theorem 1.38 (lines 1911–1918) + Remark sentence (line 1919) + Remark 1.37 (line 1904):** Assuming `\eqref{con:H-coercive}` and $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$ (line 1919 relaxing `\eqref{con:u-0-Perron}` without printing a proof), the Cauchy problem has a unique viscosity solution $u$ (in Remark 1.37 line 1904, *"the unique Lipschitz viscosity solution"*) that is Lipschitz in both space and time, satisfying $|u_t(x, t)| + |Du(x, t)| \le C$ a.e. on $\mathbb{R}^n \times [0, \infty)$.

## Binder and hypothesis table

Every binder and hypothesis across `exists_viscositySolution_cauchy_of_lipschitz_data` (item 1, companion given-constants existence lemma explicitly disclosed in `## Fidelity` as having no counterpart in Tran) and `cauchy_existence_uniqueness_lipschitz_data` (item 2, Theorem 1.38 for bounded Lipschitz initial data):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | standing | Ambient spatial dimension of $\mathbb{R}^d$ (includes $d = 0$). |
| `{H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$ with momentum as a continuous linear functional. |
| `(hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ x p, ‖p‖ ≤ R → abs (H x p) ≤ M)` | source | Boundedness part of $H \in \mathrm{BUC}(\mathbb{R}^d \times B(0, R))$ (`\eqref{con:H-coercive}`, line 1808; closed vs open balls are equivalent since $R$ is arbitrary, and $R < 0$ is vacuous). |
| `(hH_buc : ∀ R : ℝ, 0 < R → UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))` | source | Uniform continuity part of $H \in \mathrm{BUC}(\mathbb{R}^d \times B(0, R))$ (`\eqref{con:H-coercive}`, line 1808). |
| `{K : ℝ≥0}` | source | Explicit nonnegative Lipschitz constant of $u_0 \in \mathrm{Lip}(\mathbb{R}^d)$ (line 1919). |
| `{u₀ : EuclideanSpace ℝ (Fin d) → ℝ}` | source | Initial datum $u_0$ at $t = 0$ (line 1793, 1919). |
| `(hu₀_bdd : ∃ M : ℝ, ∀ x, abs (u₀ x) ≤ M)` | source | Boundedness part of $u_0 \in \mathrm{BUC}(\mathbb{R}^d) \cap \mathrm{Lip}(\mathbb{R}^d)$ (line 1919). |
| `(hu₀_lip : LipschitzWith K u₀)` | source | Lipschitz part of $u_0 \in \mathrm{BUC}(\mathbb{R}^d) \cap \mathrm{Lip}(\mathbb{R}^d)$ (line 1919; automatically implies uniform continuity on $\mathbb{R}^d$). |
| Item 1 (`exists_viscositySolution_cauchy_of_lipschitz_data`): `{C₀ L : ℝ}` | ruled (plan.md section 7, 22 November 2026 ruling on project lemmas) | Caller-supplied time-Lipschitz constant $C_0$ and spatial-Lipschitz/coercivity threshold $L$ for the companion given-constants existence lemma (disclosed in `## Fidelity` line 34 as having no counterpart in Tran; proof sketch below). |
| Item 1: `(hC₀ : 0 ≤ C₀)` | ruled (plan.md section 7, 22 November 2026 ruling on project lemmas) | Nonnegativity of $C_0$ (entailed by `hH_K` at `(0, 0)` since `‖0‖ = 0 ≤ K`). |
| Item 1: `(hKL : (K : ℝ) ≤ L)` | ruled (plan.md section 7, 22 November 2026 ruling on project lemmas) | Ensures the spatial Lipschitz bound $L$ dominates the initial datum's Lipschitz constant $K$ (also entails $0 \le L$). |
| Item 1: `(hH_K : ∀ x p, ‖p‖ ≤ (K : ℝ) → abs (H x p) ≤ C₀)` | ruled (plan.md section 7, 22 November 2026 ruling on project lemmas) | Uniform bound on $|H(x, p)|$ over $\|p\| \le K$ so every smooth mollification $u_0^k$ satisfies $|H(x, Du_0^k(x))| \le C_0$ with the same $C_0$. |
| Item 1: `(hLcoer : ∀ x p, L ≤ ‖p‖ → C₀ ≤ H x p)` | ruled (plan.md section 7, 22 November 2026 ruling on project lemmas) | Coercivity of $H$ at level $C_0$ beyond radius $L$ (strictly weaker than global coercivity in `\eqref{con:H-coercive}`). |
| Item 2 (`cauchy_existence_uniqueness_lipschitz_data`): `(hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → M ≤ H x p)` | source | Uniform coercivity $\lim_{|p| \to \infty} \inf_x H(x, p) = +\infty$ (`\eqref{con:H-coercive}`, line 1809). |

No `excess` hypotheses appear.

## Independent proof sketch (for companion item 1)

Under the hypotheses of `exists_viscositySolution_cauchy_of_lipschitz_data`, for $d = 0$ the constant function $u_0$ is already $C^1$ and `exists_viscositySolution_cauchy_of_constants` applies directly. For $d \ge 1$, mollify $u_0$ against a smooth compactly supported radial kernel $\rho_{\delta_k}$ with $\delta_k \to 0^+$ to obtain $u_0^k = \rho_{\delta_k} * u_0 \in C^\infty(\mathbb{R}^d)$. Each $u_0^k$ is bounded by the same $M$, $K$-Lipschitz (so $\|Du_0^k(x)\| \le K$, hence $|H(x, Du_0^k(x))| \le C_0$ by `hH_K` and $|u_0^k(x) - u_0^k(y)| \le L\|x - y\|$ by `hKL`), and satisfies $|u_0^k(x) - u_0(x)| \le K\delta_k$. Since `hH_buc` implies continuity of $H$, `exists_viscositySolution_cauchy_of_constants` produces for each $k$ a viscosity solution $U^k$ on $(0, \infty) \times \mathbb{R}^d$ with $U^k(0, \cdot) = u_0^k$ and the *same* joint Lipschitz bound $|U^k(t, x) - U^k(s, y)| \le L\|x - y\| + C_0|t - s|$ for $t, s \ge 0$ (hence $U^k$ is bounded and uniformly continuous on every slab $[0, T] \times \mathbb{R}^d$). Because $H$ has no $u$-dependence, $U^m \pm K(\delta_k + \delta_m)$ are still viscosity sub/supersolutions, and comparison between $L$-Lipschitz solutions (`cauchy_comparison_of_lipschitz_solutions`, using `hH_bdd` and `hH_buc`) yields $|U^k(t, x) - U^m(t, x)| \le K(\delta_k + \delta_m)$ for all $t \ge 0$ and $x \in \mathbb{R}^d$. Thus $U^k$ is uniformly Cauchy on $[0, \infty) \times \mathbb{R}^d$, converging uniformly to a limit $U$ with $U(0, \cdot) = u_0$, the joint $(L, C_0)$-Lipschitz bound, and the viscosity solution property on $(0, \infty) \times \mathbb{R}^d$ by stability under locally uniform limits. Item 2 follows by taking $C_0 = \max(0, M_K)$ from `hH_bdd K` and $L = \max(K, R_{C_0})$ from `hcoer C₀`, together with `cauchy_unique_of_lipschitz`.

## Constants, witnesses, and comparison checks

- **Constants and witnesses:**
  - In item 1 (`exists_viscositySolution_cauchy_of_lipschitz_data`), the solution `U` achieves the caller-supplied space and time Lipschitz constants `(L, C₀)` explicitly (with no hidden constants).
  - In item 2 (`cauchy_existence_uniqueness_lipschitz_data`), the existential Lipschitz constants `L, C ≥ 0` depend only on `H` and `K` (matching Tran's existential `C > 0` in Theorem 1.38).
- **Source against note:** Faithful. Item 2 captures Tran's Theorem 1.38 + line 1919 (`u_0 ∈ BUC(ℝ^n) ∩ Lip(ℝ^n)`) faithfully, with the Lipschitz uniqueness class matching Remark 1.37 line 1904 and transparently disclosed in `## Statement` and `## Fidelity` line 33 (consistent with approved `Cauchy-Existence-Uniqueness-No-Structure`). Item 1 is transparently disclosed in `## Fidelity` line 34 as a companion given-constants existence lemma with no counterpart in Tran.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Cauchy-Existence-Uniqueness-Lipschitz-Data.md`, `Challenges/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:60-116`, and `lean/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:207, 415`.
- **Vacuity and junk values:** Non-vacuous: take $d \ge 1$, $H(x, p) = \|p\|$, $u_0(x) = \min(1, \max(-1, x_0))$ (bounded by $1$, $1$-Lipschitz, and non-$C^1$), with $K = 1, C_0 = 1, L = 1$ (also valid at $d = 0$ with $u_0 \equiv 0$). No derivative of `u₀`, integral, supremum/infimum, or division appears in either statement (`IsViscositySolution` differentiates only globally $C^1$ test functions).
- **Challenge configuration:** Both `PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_lipschitz_data` and `PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_lipschitz_data` are listed in `Challenges/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `1271 notes, 0 problems`, and there is no zero-argument `Prop` in the closure of either theorem.
