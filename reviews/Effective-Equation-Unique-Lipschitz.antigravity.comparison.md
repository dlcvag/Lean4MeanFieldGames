# Fidelity audit: `Effective-Equation-Unique-Lipschitz`

- **Note:** `vault/PDEBase/HamiltonJacobi/Effective-Equation-Unique-Lipschitz.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.effective_solution_unique_of_lipschitz` (`Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:33-52`, proved in `lean/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:85-108`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence` (`Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, standing assumptions (line 32, `\eqref{H periodic}` lines 72–74, `\eqref{H coercive}` lines 76–78), Theorem 4.7 (`Homogenization for Cauchy problem - classical setting`, lines 430–447), Step 3 of its proof (lines 534–535), and Remark 4.8 (lines 541–551), relying on Chapter 1 Theorem 1.38 / Remark 1.37 (`literature/books/Tran2021/chapter1-HJ.tex`, lines 1874–1918).
- **Fingerprint:** `60cc5e21d58cb7d2c2b7678acb657b801064ca162af739e552d581962bbcbe7a`

Verdict: PASS

## Premises from the source (reconstructed before reading Lean)

In Tran (2021), Chapter 4 (`literature/books/Tran2021/chapter-periodic.tex`):
- **Standing assumptions (lines 32, 71–78):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous, $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`), and uniformly coercive in $p$ (`\eqref{H coercive}`).
- **Theorem 4.7 context (lines 430–446):** $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$, and the effective Cauchy problem `\eqref{Lec 32 - effective equation}` is
  $$u_t + \overline{H}(Du) = 0 \quad \text{in } \mathbb{R}^n \times (0, \infty), \qquad u(x, 0) = u_0(x) \quad \text{on } \mathbb{R}^n.$$
- **Step 3 of proof (lines 534–535) and Remark 4.8 (lines 542, 548):** *"As $\overline{H}$ is continuous and coercive, \eqref{Lec 32 - effective equation} has a unique Lipschitz solution $u$"* (uniqueness in the space-time Lipschitz class of Theorem 1.38 / Remark 1.37, requiring no Lipschitz structure condition on $H$ or $\overline{H}$ in $p$).

## Binder and hypothesis table

Every binder, hypothesis, and field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Ambient spatial dimension of $\mathbb{R}^n$ (includes $n = 0$). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Autonomous Hamiltonian $H(y, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$ (lines 32, 431). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `continuous : Continuous (Function.uncurry H)` | standing | Standing joint continuity of $H$ in Chapter 4 (line 32); needed to define `effectiveHamiltonian hH` and establish continuity of $\overline{H}$. |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `periodic : ∀ (k : Fin n → ℤ) (y p), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | source | $\mathbb{Z}^n$-periodicity `\eqref{H periodic}` (lines 72–74, 431); needed to define `effectiveHamiltonian hH` and establish continuity of $\overline{H}$. |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | source | Uniform coercivity `\eqref{H coercive}` (lines 76–78, 431); needed to define `effectiveHamiltonian hH` (Theorem 4.3) and establish continuity of $\overline{H}$ (Theorem 4.9). |
| `{u₀ : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Initial datum $u_0$ of `\eqref{Lec 32 - effective equation}` (lines 432, 444). |
| `(hu₀_bdd : ∃ M : ℝ, ∀ x, abs (u₀ x) ≤ M)` | ruled (plan.md section 14) | Boundedness part of $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$ (line 432), dropping the explicit Lipschitz/UC requirement on $u_0$ (strictly stronger hypothesis; proof sketch below). |
| `{w₁ w₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | source | Two candidate solutions of `\eqref{Lec 32 - effective equation}` (Step 3, line 534). |
| `(hw₁_lip : ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t ≥ 0, ∀ s ≥ 0, ∀ x y, abs (w₁ (t, x) - w₁ (s, y)) ≤ L * ‖x - y‖ + C * abs (t - s))` | source | Space-time Lipschitz regularity of $w_1$ on $[0, \infty) \times \mathbb{R}^n$ ("unique Lipschitz solution", Step 3 line 534, Remark 4.8 line 548, Remark 1.37 line 1904). |
| `(hw₂_lip : ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t ≥ 0, ∀ s ≥ 0, ∀ x y, abs (w₂ (t, x) - w₂ (s, y)) ≤ L * ‖x - y‖ + C * abs (t - s))` | source | Space-time Lipschitz regularity of $w_2$ on $[0, \infty) \times \mathbb{R}^n$ (with its own constants independent of $w_1$'s). |
| `(hs₁ : IsViscositySolution (Ioi 0) (fun _ _ ℓ => effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) w₁)` | source | $w_1$ is a viscosity solution of $\partial_t u + \overline{H}(Du) = 0$ on $(0, \infty) \times \mathbb{R}^n$ (line 443). |
| `(hs₂ : IsViscositySolution (Ioi 0) (fun _ _ ℓ => effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) w₂)` | source | $w_2$ is a viscosity solution of $\partial_t u + \overline{H}(Du) = 0$ on $(0, \infty) \times \mathbb{R}^n$ (line 443). |
| `(hi₁ : ∀ x, w₁ (0, x) = u₀ x)` | source | Initial condition $w_1(0, x) = u_0(x)$ (line 444). |
| `(hi₂ : ∀ x, w₂ (0, x) = u₀ x)` | source | Initial condition $w_2(0, x) = u_0(x)$ (line 444). |

No `excess` hypotheses appear.

## Proof sketch for weakened initial-datum hypothesis (`plan.md` section 14)

Tran's Theorem 4.7 assumes $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$, while `effective_solution_unique_of_lipschitz` assumes only boundedness of $u_0$ (`hu₀_bdd`). This strictly strengthens the statement and holds immediately:
1. By `hH`, the effective Hamiltonian $\overline{H} : \mathbb{R}^n \to \mathbb{R}$ (`effectiveHamiltonian hH`) is well-defined and continuous (`Effective-Hamiltonian-Properties`, Theorem 4.9). Because $(x, \ell) \mapsto \overline{H}(\ell)$ is independent of $x$ and continuous on the compact closed ball $\overline{B}(0, R)$ for every $R > 0$, it is bounded and uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R > 0$.
2. Moreover, from `hw₁_lip` and `hi₁`, $\lvert u_0(x) - u_0(y) \rvert = \lvert w_1(0, x) - w_1(0, y) \rvert \le L_1 \lVert x - y \rVert$, so $u_0$ is automatically Lipschitz and uniformly continuous (and bounded by `hu₀_bdd`). For each $T > 0$, `hu₀_bdd` and `hwᵢ_lip` imply $\lvert w_i(t, x) \rvert \le M + C_i T$ on $[0, T] \times \mathbb{R}^n$.
3. Uniqueness among space-time Lipschitz viscosity solutions (`cauchy_unique_of_lipschitz`, audited in `Cauchy-Existence-Uniqueness-No-Structure`) therefore yields $w_1(t, x) = w_2(t, x)$ for all $t \ge 0$ and $x \in \mathbb{R}^n$.

## Constants and witness dependencies

No existential constants or witnesses appear in the conclusion. Each of `w₁` and `w₂` is allowed its own Lipschitz constants `(L₁, C₁)` and `(L₂, C₂)`.

## Comparison checks

- **Source against note:** Faithful. Accurately extracts Step 3 of Theorem 4.7 (`chapter-periodic.tex`, lines 534–535; Remark 4.8, line 548) and transparently notes in `## Fidelity` that coercivity of $\overline{H}$ is unused for uniqueness (while `hH` is needed to define $\overline{H}$ and prove its continuity) and that only boundedness of $u_0$ is assumed explicitly.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Effective-Equation-Unique-Lipschitz.md`, `Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:33-52`, and `lean/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:85-108`.
- **Vacuity and junk values:** Non-vacuous: take $H(y, q) = \lVert q \rVert$ (continuous, periodic in $y$, coercive), for which $\overline{H}(q) = \lVert q \rVert$, $u_0 \equiv 0$, and $w_1 = w_2 \equiv 0$ (also valid at $n = 0$ with $w_i(t, 0) = u_0(0) - H(0, 0)\,t$). Under `hH`, `effectiveHamiltonian hH` is the unique genuine cell constant. No integrals, suprema, infima, or division appear.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.effective_solution_unique_of_lipschitz` is listed in `Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `1306 notes, 0 problems` with zero mechanical warnings or zero-argument `Prop` definitions in the closure of `effective_solution_unique_of_lipschitz`.
