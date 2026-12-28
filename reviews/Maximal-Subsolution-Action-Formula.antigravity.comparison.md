# Fidelity audit: `Maximal-Subsolution-Action-Formula`

- **Note:** `vault/PDEBase/HamiltonJacobi/Maximal-Subsolution-Action-Formula.md`
- **Lean / Challenge declaration:** `PDEBase.HamiltonJacobi.maximalSubsolution_isGLB_pathActionSet` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:37–46`, config `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter2-HJ.tex`, Theorem 2.47 (`thm: representation of m-mu`, lines 1719–1727), under `con:H-maximal-sub-superlinear` (lines 1709–1715), with Definition 2.38 / Corollary 2.41 (lines 1480–1543)
- **Misprints checked:** `paper_registry/misprints/Tran2021.md` (no misprint affects Theorem 2.47)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `4c5bf4f9e4b92b7b0ba4f9c7c86bf8ae71e105402d0237f54133d0b01e4979de`
- **Date:** 2026-12-13

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/books/Tran2021/chapter2-HJ.tex`, Section 2.7 (lines 1480–1543, 1705–1808):
- Ambient space: $\mathbb{R}^n$ with Euclidean norm $\lvert \cdot \rvert$.
- Assumption `\eqref{con:H-maximal-sub-superlinear}` (lines 1709–1715):
  1. $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$ (bounded and uniformly continuous on slabs).
  2. $p \mapsto H(x, p)$ is convex for all $x \in \mathbb{R}^n$.
  3. $\lim_{\lvert p \rvert \to \infty} \inf_{x \in \mathbb{R}^n} \frac{H(x, p)}{\lvert p \rvert} = +\infty$ (uniform superlinearity).
- Let $L(x, v) = \sup_{p \in \mathbb{R}^n} (p \cdot v - H(x, p))$ be the Legendre transform of $H$, and let $\mu_* = \inf\{\mu \in \mathbb{R} : \exists u \in \mathrm{Lip}(\mathbb{R}^n) \text{ viscosity subsolution to } H(x, Du) = \mu \text{ in } \mathbb{R}^n\}$.
- Conclusion (Theorem 2.47, lines 1719–1727): for every $\mu \ge \mu_*$ and $x \in \mathbb{R}^n$,
  $$m_\mu(x) = \inf \left\{ \int_0^t \bigl(L(\gamma(s), \gamma'(s)) + \mu\bigr)\,ds : \gamma \in \mathrm{AC}([0, t], \mathbb{R}^n) \text{ for } t > 0,\ \gamma(0) = 0,\ \gamma(t) = x \right\}.$$

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.maximalSubsolution_isGLB_pathActionSet` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:37–46`; no project-defined structures appear in the hypotheses):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`; holds for $n = 0$ as well, where $x = 0$, $\mu_* = H(0, 0)$, $L(0, 0) = -H(0, 0)$, and both sides equal $0$). |
| `H` | `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$ (lines 1709–1715). |
| `hH_bdd` | `(hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → abs (H x q) ≤ M)` (written with single absolute-value bars in Lean) | source | Boundedness part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ (`con:H-maximal-sub-superlinear`, line 1711). |
| `hH_uc` | `(hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))` | source | Uniform continuity part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ (line 1711). |
| `hH_conv` | `(hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))` | source | Convexity of $p \mapsto H(x, p)$ for every $x \in \mathbb{R}^n$ (line 1712). |
| `hH_sup` | `(hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)` | source | Uniform superlinearity equivalent to $\lim_{\lvert p \rvert \to \infty} \inf_x H(x, p) / \lvert p \rvert = +\infty$ (line 1713), formulated without division by $\lvert p \rvert$. |
| `μ` | `{μ : ℝ}` | source | Energy level $\mu \in \mathbb{R}$ (line 1721). |
| `hμ` | `(hμ : criticalSubsolutionLevel H ≤ μ)` | source | Admissibility condition $\mu \ge \mu_*$ (line 1721). |
| `x` | `(x : EuclideanSpace ℝ (Fin n))` | source | Target point $x \in \mathbb{R}^n$ (line 1721). |

No `excess` hypotheses appear.

## Source against note and Note against Lean

1. **Definitions inspected:**
   - `criticalSubsolutionLevel H` and `maximalSubsolution H μ x` (`lean/PDEBase/Spec/HamiltonJacobi/MetricSubsolutions.lean:38–69`): `sInf {μ | (globalLipschitzSubsolutions H μ).Nonempty}` and `sSup ((fun v => v x - v 0) '' globalLipschitzSubsolutions H μ)`. Under `hH_bdd`, `hH_uc`, `hH_conv`, `hH_sup`, `H` is uniformly bounded below on $\mathbb{R}^n \times \mathbb{R}^n$ and $H(x, 0)$ is bounded above, so `admissibleSubsolutionLevels H` is nonempty and bounded below (`criticalSubsolutionLevel H` is non-junk); moreover $\mu_*$ is attained (by Arzelà–Ascoli and viscosity stability), so for all $\mu \ge \mu_*$ the set of global Lipschitz subsolutions is nonempty and equi-Lipschitz (`maximalSubsolution H μ x` is finite and non-junk), and coincides with Tran's Definition 2.38 by Corollary 2.41.
   - `lagrangianOfHamiltonian H x v` (`lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean:31–34`): `(AnalysisBase.Convex.conjugate (fun p => (H x p : EReal)) (innerSL ℝ v)).toReal`. Under `hH_bdd` and `hH_sup`, $p \mapsto \langle v, p \rangle - H(x, p)$ is bounded above and finite at $p = 0$, so the `EReal` supremum is finite (`≠ ⊥`, `≠ ⊤`) and `.toReal` has no junk value.
   - `pathActionSet (lagrangianOfHamiltonian H) μ {0} x` (`lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:44–50`): collects $\int_0^t (L(\gamma(s), \gamma'(s)) + \mu)\,ds$ over $t > 0$, `AbsolutelyContinuousOnInterval γ 0 t`, `γ 0 ∈ {0}` (i.e. `γ 0 = 0`), `γ t = x`, and `IntervalIntegrable (fun s => L (γ s) (deriv γ s)) volume 0 t`. Because `L(y, v) ≥ -H(y, 0) ≥ -M_0` is uniformly bounded below, omitting non-integrable paths leaves out only paths with classical action $+\infty$ and prevents Bochner-integral junk `0`.
   - Using `IsGLB` asserts exact lower-boundedness and infimum equality without `sInf` junk.
2. **Boundary cases and vacuity:**
   - Non-vacuous for every $n \ge 0$: for $H(x, p) = \lVert p \rVert^2$, $\mu_* = 0$, $L(x, v) = \lVert v \rVert^2 / 4$, and for any $\mu \ge 0$ both sides equal $\sqrt{\mu}\,\lVert x \rVert$.
   - At $x = 0$ (including $n = 0$), every closed loop has action $\ge u(0) - u(0) = 0$ for any global Lipschitz subsolution $u$ at level $\mu \ge \mu_*$, while the constant path $\gamma \equiv 0$ on $[0, t]$ has action $t(L(0, 0) + \mu) \to 0$ as $t \to 0^+$, so `IsGLB (...) 0` holds and matches $m_\mu(0) = 0$.
3. **Witness / constant dependence:** No existential constants or witnesses appear in the conclusion.
4. **Vault note and challenge config:** `vault/PDEBase/HamiltonJacobi/Maximal-Subsolution-Action-Formula.md` matches Lean and Theorem 2.47 accurately, discloses `IsGLB`, global-characterization `m_μ`, and omitting non-integrable paths; `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json` registers the theorem with standard permitted axioms.

## Mechanical warnings from `mfg.py coherence`

- `python3 tools/mfg.py coherence` reports `coherence: 1400 notes, 0 problems` with zero mechanical warnings on `Maximal-Subsolution-Action-Formula` (no zero-argument `Prop` in its statement closure).
