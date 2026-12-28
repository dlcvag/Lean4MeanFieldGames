# Fidelity audit: `Periodic-Homogenization-Oscillating-Uniform`

- **Note:** `vault/PDEBase/HamiltonJacobi/Periodic-Homogenization-Oscillating-Uniform.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.exists_uniform_lipschitz_solution_oscillating` (`Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:63-78`, proved in `lean/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:163-177`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence` (`Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, standing assumptions (line 32, `\eqref{H periodic}` lines 72–74, `\eqref{H coercive}` lines 76–78), Theorem 4.7 (`Homogenization for Cauchy problem - classical setting`, lines 430–439), Step 1 of its proof (lines 481–485), and Remark 4.8 (line 542), quoting Theorem 1.38 (`\label{a priori estimate gives uniqueness}`, `literature/books/Tran2021/chapter1-HJ.tex`, lines 1911–1919).
- **Fingerprint:** `42e76ed57521b0a9e81a2bf47cb5e11ae0c41b19fe2fa42b7015c2d8c81e4616`

Verdict: PASS
Rechecked on 13 December 2026 (following commit `97adb47c8` on `fix/tran-objections-c`): the Lean statement and challenge signature are unchanged, and both factual misdescriptions from the earlier FAIL at `19989231` have been corrected. `## Fidelity` line 34 now cites Theorem 1.38 (`a priori estimate gives uniqueness`, `chapter1-HJ.tex`, lines 1911–1918) rather than Theorem 1.36; line 37 accurately explains that Theorem 1.38 assumes `con:H-coercive` with no Lipschitz structure condition and that the Lean makes the $\varepsilon$-independence of the Lipschitz constants explicit; and the challenge and Lean docstrings match the corrected note.

## Premises from the source (reconstructed before reading Lean)

In Tran (2021), Chapter 4 (`literature/books/Tran2021/chapter-periodic.tex`):
- **Standing assumptions (lines 32, 71–78):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous, $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`), and uniformly coercive in $p$ (`\eqref{H coercive}`).
- **Theorem 4.7 context (lines 430–439):** $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$, and for each $\varepsilon > 0$, $u^\varepsilon$ solves the oscillating Cauchy problem `\eqref{Lec 32 - C-varepsilon}`:
  $$u_t^\varepsilon(x, t) + H\!\left(\frac{x}{\varepsilon}, Du^\varepsilon(x, t)\right) = 0 \quad \text{in } \mathbb{R}^n \times (0, \infty), \qquad u^\varepsilon(x, 0) = u_0(x) \quad \text{on } \mathbb{R}^n.$$
- **Step 1 of proof (lines 481–485) and Remark 4.8 (line 542):** Quoting `\ref{a priori estimate gives uniqueness}` — which is **Theorem 1.38** (`literature/books/Tran2021/chapter1-HJ.tex`, lines 1911–1918, assuming only `\eqref{con:H-coercive}`, with line 1919 relaxing the initial datum to $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$) — there exists a constant $C > 0$ **independent of $\varepsilon > 0$** such that
  $$\lVert u_t^\varepsilon \rVert_{L^\infty(\mathbb{R}^n \times [0, \infty))} + \lVert Du^\varepsilon \rVert_{L^\infty(\mathbb{R}^n \times [0, \infty))} \le C.$$

## Binder and hypothesis table

Every binder, hypothesis, and field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` in `exists_uniform_lipschitz_solution_oscillating` (`Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:63-78`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Ambient spatial dimension of $\mathbb{R}^n$ (includes $n = 0$). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Autonomous Hamiltonian $H(y, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$ (lines 32, 431). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `continuous : Continuous (Function.uncurry H)` | standing | Standing joint continuity of $H$ in Chapter 4 (line 32). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `periodic : ∀ (k : Fin n → ℤ) (y p), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | source | $\mathbb{Z}^n$-periodicity `\eqref{H periodic}` (lines 72–74, 431). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | source | Uniform coercivity `\eqref{H coercive}` (lines 76–78, 431). |
| `{K : ℝ≥0}` | source | Explicit nonnegative Lipschitz constant of $u_0 \in \mathrm{Lip}(\mathbb{R}^n)$ (line 432). |
| `{u₀ : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Initial datum $u_0$ (lines 432, 437). |
| `(hu₀_bdd : ∃ M : ℝ, ∀ x, abs (u₀ x) ≤ M)` | source | Boundedness part of $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$ (line 432). |
| `(hu₀_lip : LipschitzWith K u₀)` | source | Lipschitz part of $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$ (line 432; implies uniform continuity on $\mathbb{R}^n$). |

No `excess` hypotheses appear in the statement.

## Constants, witnesses, fidelity, and mechanical checks

- **Constants and witness dependencies:** `L, C ≥ 0` are quantified **before** `ε > 0`, so they depend only on `n`, `H`, and `K` (independent of `ε`), matching Step 1 of Theorem 4.7 verbatim. For each `ε > 0`, the witness `u` may depend on `n`, `H`, `u₀`, and `ε`.
- **Note against Lean and source:** `## Statement` matches `Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:63-78` and `lean/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:163-177` verbatim. `## Fidelity` accurately cites Theorem 4.7 Step 1 (`chapter-periodic.tex`, lines 481–485) and Theorem 1.38 (`a priori estimate gives uniqueness`, `chapter1-HJ.tex`, lines 1911–1919), and correctly explains why Theorem 1.38 requires no Lipschitz structure condition and why `(L, C)` are uniform in `ε`.
- **Vacuity and junk values:** Non-vacuous ($H(y, q) = \|q\|$, $u_0 \equiv 0$, $L = C = 0$, $u \equiv 0$ for all $\varepsilon > 0$; also valid at $n = 0$). `ε⁻¹ • x` is evaluated only for `0 < ε`. No integrals, suprema, or infima appear.
- **Challenge configuration and mechanical warnings:** `PDEBase.HamiltonJacobi.exists_uniform_lipschitz_solution_oscillating` is listed in `Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.json` with standard `permitted_axioms`, and `mfg.py coherence` reports `1462 notes, 0 problems` with zero mechanical warnings or zero-argument `Prop` definitions.

## Verdict

Theorem verdict: **PASS**.
