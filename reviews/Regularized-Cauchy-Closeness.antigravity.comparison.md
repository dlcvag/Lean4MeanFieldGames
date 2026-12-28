# Fidelity audit: `Regularized-Cauchy-Closeness`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Regularized-Cauchy-Closeness.md`
- **Challenge declaration:** `PDEBase.HamiltonJacobi.regularizedCauchy_sub_le` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:168-179`, config `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex`, Lemma 7.26 (`lem:ep`, lines 1261–1325), under `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30), `eq:C1` / `eq:C2` (lines 1193–1205), standard mollifier (`chapter-weakkam.tex`, lines 1179–1181; `appendix-HJ-notions.tex`, lines 146–155), Chapter 1's `Lec7-coercivity of H` (`literature/books/Tran2021/chapter1-HJ.tex`, lines 1287–1293), owner decision 2 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, lines 611–613, 884), `docs/SPEC_CHANGES.md` (13 December 2026), and the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`)
- **Findings checked:** `paper_registry/Tran2021.toml` (`TRAN-BERNSTEIN-PHI-COERCIVE` `resolved`, 15 December 2026)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `277b2e614cbdae88b31de6e0c5e1d50ae65f36e5ca2b0c6f83d76ff941f321b4`
- **Date:** `2026-12-15`

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.2 (lines 18–30, 1174–1205, 1261–1325), and `chapter1-HJ.tex` (lines 1287–1293):
- Standing Chapter 7 assumption `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30): $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ and corresponding Tonelli Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$.
- Chapter 1's Bernstein coercivity condition `Lec7-coercivity of H` (`chapter1-HJ.tex`, lines 1287–1293): $\lim_{\lvert p\rvert \to \infty} \inf_{x} (\frac12 H(x, p)^2 + D_x H(x, p) \cdot p) = +\infty$, added by the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`), matching Tran's use of the uniform Lipschitz bound from Lemma 7.25 (`chapter-weakkam.tex`, line 1292).
- Normalization $\overline{H}(0) = 0$ (line 1263): $u \in \mathrm{Lip}(\mathbb{T}^n)$ is a solution to the cell problem `eq: cell 0` at level $0$, i.e., $H(x, Du) = 0$ in $\mathbb{T}^n$.
- Standard mollifier $\rho \in C^\infty_c(\mathbb{R}^n, [0, \infty))$ with $\operatorname{supp}(\rho) \subset B(0, 1)$, $\int \rho = 1$ (`appendix-HJ-notions.tex`, lines 146–149), and $u^{\varepsilon^4} = \rho^{\varepsilon^4} \star u$.
- For small $\varepsilon > 0$ ($\varepsilon \in (0, 1)$), $w^\varepsilon$ solves `eq:C1` ($\varepsilon w^\varepsilon_t + H(x, Dw^\varepsilon) = \varepsilon^4 \Delta w^\varepsilon$ on $\mathbb{T}^n \times (0, 1)$ with $w^\varepsilon(\cdot, 0) = u^{\varepsilon^4}$) and $\phi^\varepsilon$ solves `eq:C2` (same PDE with $\phi^\varepsilon(\cdot, 0) = u$).
- Conclusion of Lemma 7.26 (lines 1264–1267): there exists $C > 0$ independent of $\varepsilon$ such that
  $$\|w^\varepsilon - u\|_{L^\infty(\mathbb{T}^n \times [0, 1])} + \|\phi^\varepsilon - u\|_{L^\infty(\mathbb{T}^n \times [0, 1])} \le C\varepsilon.$$

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.regularizedCauchy_sub_le` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:168-179`), including every field of `IsPeriodicTonelli` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`) and every conjunct of `IsStandardMollifier` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:82-83`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `standing` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `{θ : ℝ}` | `standing` | Uniform convexity/boundedness constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex`, lines 24–30). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Periodic Tonelli Lagrangian $L(y, v)$ with Hamiltonian `H = hamOfTonelli L` (`chapter-weakkam.tex`, lines 18–30). |
| `hL.theta_pos : 0 < θ` | `standing` | $\theta > 0$ (`chapter-weakkam.tex`, line 27). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | $\mathbb{Z}^n$-periodicity of $L$ (`chapter-weakkam.tex`, line 27). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex`, line 27). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex`, line 28). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex`, line 28). |
| `(hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))` | `ruled (docs/SPEC_CHANGES.md, 15 December 2026; paper_registry/Tran2021.toml, TRAN-BERNSTEIN-PHI-COERCIVE)` | Coercivity of $\Phi(x, p) = \frac12 H(x, p)^2 + D_x H(x, p)\cdot p$ as $\lvert p\rvert \to \infty$ uniformly in $x$ (Chapter 1 `Lec7-coercivity of H`, `chapter1-HJ.tex`, lines 1287–1293), added by the owner's decision of 15 December 2026 (`IsCoercivePhi` is a `def`, not a `structure`, in `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:67-68`). |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Cell solution $u$ lifted to $\mathbb{R}^n$ (`chapter-weakkam.tex`, lines 1154, 1266). |
| `(hu_cont : Continuous u)` | `source` | Continuity of $u$ (coercivity of `hamOfTonelli L` makes every continuous periodic cell solution globally Lipschitz). |
| `(hu_per : IsPeriodic u)` | `source` | $\mathbb{Z}^n$-periodicity encoding $u$ on $\mathbb{T}^n$. |
| `(hu : IsCellSolution (hamOfTonelli L) 0 0 u)` | `source` | Static viscosity solution of $H(x, Du) = 0$ on $\mathbb{R}^n$, encoding $\overline{H}(0) = 0$ per owner decision 2 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, line 884). |
| `{ρ : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Standard mollifier $\rho$ (`chapter-weakkam.tex`, line 1179; `appendix-HJ-notions.tex`, line 146). |
| `hρ` conjunct 1 (`ContDiff ℝ ∞ ρ`) | `source` | $\rho \in C^\infty(\mathbb{R}^n)$ (`appendix-HJ-notions.tex`, line 148). |
| `hρ` conjunct 2 (`∀ x, 0 ≤ ρ x`) | `source` | Nonnegativity $\rho \ge 0$ (`appendix-HJ-notions.tex`, line 148). |
| `hρ` conjunct 3 (`tsupport ρ ⊆ Metric.ball 0 1`) | `source` | Compact support inside $B(0, 1)$ (`appendix-HJ-notions.tex`, line 148; `docs/SPEC_CHANGES.md`, 13 December 2026). |
| `hρ` conjunct 4 (`∫ x, ρ x = 1`) | `source` | Unit total integral $\int_{\mathbb{R}^n} \rho = 1$ (`appendix-HJ-notions.tex`, line 148). |

## Constants and witness dependencies

- In `∃ C : ℝ, ∀ ε ∈ Set.Ioo 0 1, ∀ (w φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ), ... → ∀ x, ∀ t ∈ Set.Icc 0 1, |w (x, t) - u x| + |φ (x, t) - u x| ≤ C * ε`, the constant `C` is quantified before `ε`, `w`, `φ`, `x`, and `t`, so `C` may depend only on `n`, `θ`, `L` (including `hΦ`), `u`, and `ρ`, and is completely independent of $\varepsilon \in (0, 1)$, matching Tran's Lemma 7.26.

## Soundness check (statement truth under `IsPeriodicTonelli L θ` and `IsCoercivePhi`)

- Lemma 7.26 (`regularizedCauchy_sub_le`) is mathematically true for every $\varepsilon \in (0, 1)$ under `IsPeriodicTonelli L θ` and `IsCoercivePhi (hamOfTonelli L)`:
  - For $n = 0$, $\mathbb{R}^0 = \{0\}$, `IsCoercivePhi (hamOfTonelli L)` holds vacuously (take `R = 1`, since `‖p‖ = 0 < 1`), `mollify ρ (ε^4) u 0 = u 0`, and comparison (maximum principle in `t` for spatially constant functions satisfying `derivWithin w t + ε⁻¹ H(0, 0) = 0`) with $H(0, 0) = 0$ (forced by `hu` at `p = 0`) gives $w = \phi = u$ identically.
  - For $n \ge 1$, `hasFDerivAt_hamOfTonelli` (`lean/PDEBase/Control/MinimizerRegularity.lean:371`) guarantees that `Function.uncurry (hamOfTonelli L) = hamF (hamOfTonelli L)` is genuinely Fréchet differentiable everywhere, so `fderiv ℝ (hamF (hamOfTonelli L)) (x, p) (p, 0)` equals $D_x H(x, p) \cdot p$ with no junk value. By `hu_cont`, `hu_per`, `hu` and coercivity of `H = hamOfTonelli L`, $u$ is globally $L_u$-Lipschitz for some finite $L_u$ (and Lemma 7.25 under `hΦ` also supplies a uniform Lipschitz bound for $w$). In the doubling-of-variables argument for $\Phi(x, y, t) = w(x, t) - u(y) - \lvert x - y \rvert^2/(2\varepsilon^2) - K\varepsilon t$ on $\mathbb{T}^n \times \mathbb{T}^n \times [0, 1]$, comparing $\Phi(x_\varepsilon, y_\varepsilon, t_\varepsilon)$ against $\Phi(x_\varepsilon, x_\varepsilon, t_\varepsilon)$ yields
    $$u(x_\varepsilon) - u(y_\varepsilon) \ge \frac{\lvert x_\varepsilon - y_\varepsilon \rvert^2}{2\varepsilon^2} \implies \lvert x_\varepsilon - y_\varepsilon \rvert \le 2 L_u \varepsilon^2 \implies \left\lVert \frac{x_\varepsilon - y_\varepsilon}{\varepsilon^2} \right\rVert \le 2 L_u.$$
    On the compact set $\mathbb{T}^n \times \overline{B}(0, 2 L_u)$, $H \in C^2$ is Lipschitz in $x$ with some finite constant $M_u$, so at an interior time maximum $t_\varepsilon \in (0, 1]$ the parabolic test on `w` and the viscosity test on `u` at `y_ε` yield $K \varepsilon^2 \le n \varepsilon^4 / \varepsilon^2 + \lvert H(y_\varepsilon, p_\varepsilon) - H(x_\varepsilon, p_\varepsilon) \rvert \le (n + 2 M_u L_u)\varepsilon^2$. Choosing $K = n + 2 M_u L_u + 1$ forces $t_\varepsilon = 0$, giving $w(x, t) - u(x) \le L_u \varepsilon^4 + K \varepsilon \le (L_u + K)\varepsilon$ for all $\varepsilon \in (0, 1)$. Symmetric doubling on $u(x) - w(y, t)$ and comparison between $w$ and $\phi$ give the full $\lvert w(x, t) - u(x) \rvert + \lvert \phi(x, t) - u(x) \rvert \le C \varepsilon$ bound.

## Comparison checks

- **Source against note:** Faithful. Every hypothesis (`IsPeriodicTonelli`, `IsCoercivePhi`, `u` continuous periodic cell solution at level `0`, `IsStandardMollifier ρ`, `ε ∈ (0, 1)`, solutions `w` and `φ` of `eq:C1` and `eq:C2`) and the pointwise bound on `ℝⁿ × [0, 1]` match Lemma 7.26 accurately, and `## Statement` and `## Fidelity` items 2–3 document the 15 December 2026 owner decision and resolved finding `TRAN-BERNSTEIN-PHI-COERCIVE`.
- **Note against Lean:** Exact match between `## Statement` and `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:168-179`.
- **Vacuity and junk values:** Non-vacuous: `Regularized-Cauchy-Existence` (`existsUnique_regularizedCauchySolution`) supplies `w` and `φ`; for mechanical Lagrangians $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V \in C^2(\mathbb{T}^n)$ (hence $\theta = 1$), $\Phi(x, p) = \frac12(\frac12\lvert p\rvert^2 + V(x))^2 + DV(x)\cdot p \ge \frac1{32}\lvert p\rvert^4 - \max\lvert DV\rvert\lvert p\rvert \to +\infty$ uniformly in $x$, and for $V = 0$ ($L(x, v) = \frac12\lvert v\rvert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$), $u = 0$, $w = \phi = 0$ satisfies all hypotheses and conclusions. No `fderiv` junk value occurs (`hasFDerivAt_hamOfTonelli`), and since $\varepsilon \in (0, 1)$ gives $\varepsilon^4 > 0$ while `u` is continuous periodic and `IsStandardMollifier ρ` has compact support in `Metric.ball 0 1`, `mollify ρ (ε^4) u` is a genuine Bochner integral with no junk value.
- **Readability and weak targets:** Clear, faithful statement of Lemma 7.26 (`C` quantified before `ε`, `w`, `φ`).
- **Challenge configuration:** `PDEBase.HamiltonJacobi.regularizedCauchy_sub_le` is listed in `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1565 notes, 0 problems` with zero mechanical warnings on `Regularized-Cauchy-Closeness`.
