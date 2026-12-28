# Fidelity audit: `Viscous-Cell-Hessian-Adjoint-Bound`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Viscous-Cell-Hessian-Adjoint-Bound.md`
- **Challenge declaration:** `PDEBase.HamiltonJacobi.integral_hessian_sq_mul_adjoint_le` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:105-114`, config `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex`, Lemma 7.24 (lines 1117–1139), under `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30), `eq: cell 0 ep` (line 942), and `eq: adjoint 0 ep` (lines 1043–1048), together with Chapter 1's `Lec7-coercivity of H` (`literature/books/Tran2021/chapter1-HJ.tex`, lines 1287–1293), owner decision 7 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, lines 575–593, 889), and the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`)
- **Findings checked:** `paper_registry/Tran2021.toml` (`TRAN-LEM-7-24-REGULARITY` `open`, `TRAN-BERNSTEIN-PHI-COERCIVE` `resolved`, 15 December 2026)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `705cd58e2484f673b83d1e42464a612e9970a48c073a97fae373e384cc8fc41b`
- **Date:** `2026-12-15`

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.1 (lines 18–30, 942, 1043–1048, 1117–1139), and `chapter1-HJ.tex` (lines 1287–1293):
- Standing Chapter 7 assumption `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30): $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ and corresponding Tonelli Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$.
- Chapter 1's Bernstein coercivity condition `Lec7-coercivity of H` (`chapter1-HJ.tex`, lines 1287–1293): $\lim_{\lvert p\rvert \to \infty} \inf_{x} (\frac12 H(x, p)^2 + D_x H(x, p) \cdot p) = +\infty$, added by the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`) because the proof of Lemma 7.24 bounds $H_{xx}$ and $H_{xp}$ along $Du^\varepsilon$ via the uniform gradient bound of Theorem 7.22.
- For $\varepsilon \in (0, 1)$, $u^\varepsilon$ solves the viscous cell problem `eq: cell 0 ep`: $H(x, Du^\varepsilon) = \varepsilon \Delta u^\varepsilon + \overline{H}^\varepsilon(0)$ in $\mathbb{T}^n$, and $\sigma^\varepsilon \ge 0$ is its normalized stationary adjoint density solving `eq: adjoint 0 ep` with $\int_{\mathbb{T}^n} \sigma^\varepsilon = 1$.
- Conclusion of Lemma 7.24 (lines 1118–1122): there exists $C > 0$ independent of $\varepsilon \in (0, 1)$ such that
  $$\int_{\mathbb{T}^n} \lvert D^2 u^\varepsilon(x) \rvert^2 \sigma^\varepsilon(x)\,dx \le C.$$

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.integral_hessian_sq_mul_adjoint_le` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:105-114`), including every field of `IsPeriodicTonelli` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `standing` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$ via `euclideanCell n = (0, 1]ⁿ`). |
| `{θ : ℝ}` | `standing` | Uniform convexity/boundedness constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex`, lines 24–30). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Periodic Tonelli Lagrangian $L(y, v)$ defining `H = hamOfTonelli L` (`chapter-weakkam.tex`, lines 18–30). |
| `hL.theta_pos : 0 < θ` | `standing` | $\theta > 0$ (`chapter-weakkam.tex`, line 27). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | $\mathbb{Z}^n$-periodicity of $L$ (`chapter-weakkam.tex`, line 27). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex`, line 27). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex`, line 28). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex`, line 28). |
| `(hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))` | `ruled (docs/SPEC_CHANGES.md, 15 December 2026; paper_registry/Tran2021.toml, TRAN-BERNSTEIN-PHI-COERCIVE)` | Coercivity of $\Phi(x, p) = \frac12 H(x, p)^2 + D_x H(x, p)\cdot p$ as $\lvert p\rvert \to \infty$ uniformly in $x$ (Chapter 1 `Lec7-coercivity of H`, `chapter1-HJ.tex`, lines 1287–1293), added by the owner's decision of 15 December 2026 (`IsCoercivePhi` is a `def`, not a `structure`, in `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:67-68`). |

## Constants and witness dependencies

- In `∃ C : ℝ, ∀ (ε c : ℝ) (u σ : EuclideanSpace ℝ (Fin n) → ℝ), ε ∈ Ioo 0 1 → IsViscousCellSolution (hamOfTonelli L) ε c u → IsStationaryAdjointDensity (hamOfTonelli L) ε u σ → ∫ x in euclideanCell n, ... ≤ C`, the constant `C` is quantified before `ε`, `c`, `u`, and `σ`, so `C` may depend only on `n`, `θ`, `L` (including `hΦ`), and is completely independent of $\varepsilon \in (0, 1)$, matching Lemma 7.24 verbatim. Quantifying over all `c`, `u`, `σ` satisfying the two predicates agrees with the book's `u^ε, σ^ε` because `c = H̄^ε(0)` is unique, `u` is unique up to constants, and `σ` is unique.

## Soundness check (for `C²` solutions under `IsPeriodicTonelli L θ` and `IsCoercivePhi`)

1. **Dimension $n = 0$:** `IsCoercivePhi (hamOfTonelli L)` holds vacuously (take `R = 1`, since `‖p‖ = 0 < 1`), and the double sum over `Fin 0` is `0`, so the integral is `0 ≤ C`.
2. **Dimension $n \ge 1$ — genuine derivative and uniform gradient bound:** Under `IsPeriodicTonelli L θ`, `hasFDerivAt_hamOfTonelli` (`lean/PDEBase/Control/MinimizerRegularity.lean:371`) guarantees that `Function.uncurry (hamOfTonelli L) = hamF (hamOfTonelli L)` is genuinely Fréchet differentiable everywhere, so `fderiv ℝ (hamF (hamOfTonelli L)) (x, p) (p, 0)` equals $D_x H(x, p) \cdot p$ with no junk value. With `hΦ : IsCoercivePhi (hamOfTonelli L)`, Tran's Bernstein estimate (`chapter-weakkam.tex`, lines 993–996, for $\varepsilon < n^{-1}$, plus elliptic regularity / blow-up for bounded $\varepsilon \in [n^{-1}, 1)$ or direct rescaling) directly yields a uniform gradient bound $\lVert Du \rVert_\infty \le M$ independent of $\varepsilon \in (0, 1)$.
3. **Dimension $n \ge 1$ — avoiding $C^4$ via symmetric second differences:** For $h > 0$ and $1 \le i \le n$, define the symmetric second difference $\varphi_h(x) = \frac{u(x + h e_i) - 2 u(x) + u(x - h e_i)}{h^2} \in C^2(\mathbb{R}^n)$, which is $\mathbb{Z}^n$-periodic and admissible in `IsStationaryAdjointDensity` (`Continuous`, `IsPeriodic`, $\sigma \ge 0$, `ContDiff ℝ 2 φ_h`). Subtracting `2` times `eq: cell 0 ep` at $x$ from its evaluations at $x \pm h e_i$, using Taylor expansion of $H \in C^2$ on $\mathbb{T}^n \times \overline{B}(0, M)$ together with $\theta I_n \le D^2_{pp} H$ and boundedness of $H_{x_i x_i}, H_{x_i p_k}$ on $\mathbb{T}^n \times \overline{B}(0, M)$, yields
   $$\frac{\theta}{4}\bigl(\lvert D\Delta^+_{i, h} u(x) \rvert^2 + \lvert D\Delta^-_{i, h} u(x) \rvert^2\bigr) \le C_M + \bigl(D_p H(x, Du(x)) \cdot D\varphi_h(x) - \varepsilon \Delta \varphi_h(x)\bigr) + \omega_h(x),$$
   where $\sup_x \lvert \omega_h(x) \rvert \to 0$ as $h \to 0$ (since $u \in C^2(\mathbb{T}^n)$ implies $\Delta^\pm_{i, h} Du \to D u_{x_i}$ uniformly). Multiplying by $\sigma(x) \ge 0$ and integrating over `(0, 1]ⁿ`, the linearized term $\int_{(0,1]^n} (D_p H \cdot D\varphi_h - \varepsilon \Delta \varphi_h)\sigma\,dx$ vanishes identically by `IsStationaryAdjointDensity`, and $\int_{(0,1]^n} C_M \sigma\,dx = C_M$. Letting $h \to 0^+$ and summing over $i = 1, \dots, n$ yields $\int_{(0,1]^n} \sum_{i, j} (\partial_{ij} u)^2 \sigma\,dx \le \frac{2n C_M}{\theta} =: C$ uniformly in $\varepsilon \in (0, 1)$.

## Comparison checks

- **Source against note:** Faithful. Owner decision 7 ($C^2$ classical solutions), the 15 December 2026 owner decision (`docs/SPEC_CHANGES.md`), and findings `TRAN-LEM-7-24-REGULARITY` (`open`) and `TRAN-BERNSTEIN-PHI-COERCIVE` (`resolved`) are explicitly documented in `## Statement` and `## Fidelity`, and the Frobenius norm $\sum_{i,j} (\partial_{ij} u)^2$ matches Tran line 1138 (`|D u_{x_i}|^2` summed over $i$).
- **Note against Lean:** Exact match between `## Statement` and `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:105-114`.
- **Vacuity and junk values:** Non-vacuous: for mechanical Lagrangians $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V \in C^2(\mathbb{T}^n)$ (hence $\theta = 1$), $\Phi(x, p) = \frac12(\frac12\lvert p\rvert^2 + V(x))^2 + DV(x)\cdot p \ge \frac1{32}\lvert p\rvert^4 - \max \lvert DV\rvert \lvert p\rvert \to +\infty$ uniformly in $x$, and for $V = 0$ ($L(x, v) = \frac12\lvert v\rvert^2$), $\Phi(x, p) = \frac18\lvert p\rvert^4$, solutions $u$ are constant, and the integral is $0$. No `fderiv` junk value occurs (`hasFDerivAt_hamOfTonelli`), and continuity and periodicity of `σ` together with `ContDiff ℝ 2 u` make the integrand continuous and periodic, hence integrable, with genuine second derivatives.
- **Readability and weak targets:** Clear, faithful statement of Lemma 7.24 (`C` quantified outside `ε`, `c`, `u`, `σ`).
- **Challenge configuration:** `PDEBase.HamiltonJacobi.integral_hessian_sq_mul_adjoint_le` is listed in `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1565 notes, 0 problems` with zero mechanical warnings on `Viscous-Cell-Hessian-Adjoint-Bound`.
