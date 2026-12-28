# Fidelity audit: `Viscous-Cell-Problem-Properties`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Viscous-Cell-Problem-Properties.md`
- **Challenge declaration:** `PDEBase.HamiltonJacobi.viscousCell_properties` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:64-82`, config `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.22 (lines 947–1033), under `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30) and `eq: cell 0 ep` (lines 940–944), together with Chapter 1's `Lec7-coercivity of H` (`literature/books/Tran2021/chapter1-HJ.tex`, lines 1287–1293), owner decisions 2 and 7 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, lines 528–550, 884, 889), and the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`)
- **Misprints and findings checked:** `paper_registry/misprints/Tran2021.md` row 86 (`H̄^ε(0) → -c` at line 1023); `paper_registry/Tran2021.toml` findings `TRAN-THM-7-22-SOLUTION-NOTION` (`open`) and `TRAN-BERNSTEIN-PHI-COERCIVE` (`resolved`, 15 December 2026)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `f1ff3e98a402d79afe23fd21087b384a6861db86d467f096ce95a7dbeae69495`
- **Date:** `2026-12-15`

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.1 (lines 18–30, 940–1033), and `chapter1-HJ.tex` (lines 1287–1293):
- Standing Chapter 7 assumption `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30): $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ and corresponding Tonelli Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$.
- Chapter 1's Bernstein coercivity condition `Lec7-coercivity of H` (`chapter1-HJ.tex`, lines 1287–1293): $\lim_{\lvert p\rvert \to \infty} \inf_{x} (\frac12 H(x, p)^2 + D_x H(x, p) \cdot p) = +\infty$, used in the Bernstein step of Theorem 7.22 (`chapter-weakkam.tex`, lines 993–996) and added by the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`).
- Theorem 7.22 (lines 947–960) states:
  1. For every $\varepsilon > 0$, there exists a unique constant $\overline{H}^\varepsilon(0) \in \mathbb{R}$ such that $H(x, Du^\varepsilon) = \varepsilon \Delta u^\varepsilon + \overline{H}^\varepsilon(0)$ in $\mathbb{T}^n$ (`eq: cell 0 ep`) has a solution $u^\varepsilon \in C(\mathbb{T}^n)$ (smooth, classical $C^2$ per owner decision 7).
  2. $u^\varepsilon$ is unique up to additive constants.
  3. $\lim_{\varepsilon \to 0^+} \overline{H}^\varepsilon(0) = \overline{H}(0)$.
  4. There exists a subsequence $\varepsilon_k \to 0$ (and the proof gives one for any sequence $\varepsilon_k \to 0^+$) such that $u^{\varepsilon_k} - \min_{\mathbb{T}^n} u^{\varepsilon_k} \to u$ in $C(\mathbb{T}^n)$ for some solution $u \in C(\mathbb{T}^n)$ of `eq: cell 0` ($H(x, Du) = \overline{H}(0)$ in $\mathbb{T}^n$).

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.viscousCell_properties` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:64-82`), including every field of `IsPeriodicTonelli` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `standing` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `{θ : ℝ}` | `standing` | Uniform convexity/boundedness constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex`, lines 24–30). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Periodic Tonelli Lagrangian $L(y, v)$ defining `H = hamOfTonelli L` (`chapter-weakkam.tex`, lines 18–30). |
| `hL.theta_pos : 0 < θ` | `standing` | $\theta > 0$ (`chapter-weakkam.tex`, line 27). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | $\mathbb{Z}^n$-periodicity of $L$ (`chapter-weakkam.tex`, line 27). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex`, line 27). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex`, line 28). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex`, line 28). |
| `(hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))` | `ruled (docs/SPEC_CHANGES.md, 15 December 2026; paper_registry/Tran2021.toml, TRAN-BERNSTEIN-PHI-COERCIVE)` | Coercivity of $\Phi(x, p) = \frac12 H(x, p)^2 + D_x H(x, p)\cdot p$ as $\lvert p\rvert \to \infty$ uniformly in $x$ (Chapter 1 `Lec7-coercivity of H`, `chapter1-HJ.tex`, lines 1287–1293), added by the owner's decision of 15 December 2026 (`IsCoercivePhi` is a `def`, not a `structure`, in `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:67-68`). |
| `{c₀ : ℝ}` | `source` | Effective Hamiltonian value $\overline{H}(0)$ (`chapter-weakkam.tex`, line 953). |
| `(hc₀ : IsCellConstant (hamOfTonelli L) 0 c₀)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Witnessed cell-problem solvability at level $c_0$, uniquely forcing $c_0 = \overline{H}(0)$ without referencing `effectiveHamiltonian`. |

## Constants and witness dependencies

- **Part 1:** For each $\varepsilon > 0$, `∃! c : ℝ` uniquely determines $\overline{H}^\varepsilon(0)$ as a function of `n`, `θ`, `L` (including `hΦ`), and `ε`.
- **Part 2:** For fixed `ε`, `c`, and solutions `u₁`, `u₂`, `∃ a : ℝ` may depend on `u₁`, `u₂`, and is independent of `x`.
- **Part 3:** Quantifies over any selector `cε : ℝ → ℝ` admitting viscous cell solutions for each `ε > 0` (which by part 1 equals $\varepsilon \mapsto \overline{H}^\varepsilon(0)$), asserting convergence to `c₀` along `𝓝[>] 0`.
- **Part 4:** Given any sequence `ε k > 0` with `ε k → 0` and any choices `(cε k, uε k)` of viscous cell solutions (`cε k = H̄^{ε k}(0)` by part 1), `∃ (φ : ℕ → ℕ) (u : ...)` yields a strictly increasing subsequence index map `φ` and a limit cell solution `u` (possibly depending on `(n, θ, L, hΦ, ε, cε, uε)`), matching the proof of Theorem 7.22.

## Soundness check (classical `C²` solutions under `IsPeriodicTonelli L θ` and `IsCoercivePhi`)

1. **Dimension $n = 0$:** All periodic functions on `EuclideanSpace ℝ (Fin 0) = {0}` are constants, `IsCoercivePhi (hamOfTonelli L)` holds vacuously for every `H` (take `R = 1`, since `‖p‖ = 0 < 1`), and `IsViscousCellSolution` holds iff `c = hamOfTonelli L 0 0` (`c₀` as well), `u₁ = u₂ + a` with `a = u₁ 0 - u₂ 0`, `cε ≡ c₀`, and `uε (φ j) x - ⨅ y, uε (φ j) y ≡ 0`, which solves `IsCellSolution ... 0 c₀ 0`.
2. **Dimension $n \ge 1$:** Under `IsPeriodicTonelli L θ`, `hasFDerivAt_hamOfTonelli` (`lean/PDEBase/Control/MinimizerRegularity.lean:371`) shows that `Function.uncurry (hamOfTonelli L) = hamF (hamOfTonelli L)` is genuinely Fréchet differentiable everywhere, so `fderiv ℝ (hamF (hamOfTonelli L)) (x, p) (p, 0)` equals $D_x H(x, p) \cdot p$ with no junk value. With `hΦ : IsCoercivePhi (hamOfTonelli L)` supplied alongside `IsPeriodicTonelli L θ`:
   - *Uniform gradient bound (Bernstein step):* For any periodic $C^2$ solution of $-\varepsilon \Delta v^\lambda + \lambda v^\lambda + H(x, Dv^\lambda) = 0$ ($\lambda > 0$, $\varepsilon > 0$), maximum principle gives $\lVert \lambda v^\lambda \rVert_\infty \le \lVert H(\cdot, 0) \rVert_\infty$, and at a maximum $x_0$ of $\frac12 \lvert Dv^\lambda \rvert^2$, Tran's Bernstein inequality (`chapter-weakkam.tex`, lines 993–996) yields $\Phi(x_0, Dv^\lambda(x_0)) \le C$ uniformly in $\lambda > 0$ and $\varepsilon \in (0, n^{-1})$, which with `hΦ` directly forces $\lVert Dv^\lambda \rVert_\infty \le C$; Arzelà–Ascoli and elliptic regularity then produce $u^\varepsilon \in C^{3,\alpha}(\mathbb{T}^n) \subset C^2(\mathbb{T}^n)$.
   - *Uniqueness (parts 1–2):* For $\varepsilon > 0$ and classical $C^2$ periodic solutions $u_1, u_2$ at constants $c_1 \le c_2$, evaluating at a maximum of $u_1 - u_2$ forces $c_1 \ge c_2$, so $c_1 = c_2$; strong maximum principle on $u_1 - u_2$ (solving linear uniformly elliptic $-\varepsilon \Delta w + b \cdot Dw = 0$ with bounded $b$) forces $u_1 - u_2$ constant.
   - *Vanishing viscosity limit (parts 3–4):* Uniform gradient bounds for $\varepsilon \in (0, n^{-1})$ and $\lvert c_\varepsilon \rvert \le \lVert H(\cdot, 0) \rVert_\infty$ allow extracting convergent subsequences of $u^{\varepsilon_k} - \min u^{\varepsilon_k}$ in $C(\mathbb{T}^n)$ (where `⨅ y, uε (φ j) y` is an attained minimum of a continuous periodic function on nonempty $\mathbb{R}^n$) and $c_{\varepsilon_k} \to c$, with stability of viscosity solutions giving `IsCellSolution ... 0 c u`, hence $c = c_0$ by `isCellConstant_unique` (giving part 3 for the whole net as $\varepsilon \to 0^+$).

## Comparison checks

- **Source against note:** Faithful. Owner decisions 2 and 7, the 15 December 2026 owner decision (`docs/SPEC_CHANGES.md`), findings `TRAN-THM-7-22-SOLUTION-NOTION` (`open`) and `TRAN-BERNSTEIN-PHI-COERCIVE` (`resolved`), and misprint row 86 (`chapter-weakkam.tex:1023`) are all accurately documented in `## Statement` and `## Fidelity`.
- **Note against Lean:** Exact match between `## Statement` and `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:64-82`.
- **Vacuity and junk values:** Non-vacuous: for $L(x, v) = \frac12\lvert v\rvert^2$, $H(x, p) = \frac12\lvert p\rvert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4 \to +\infty$, and $c_0 = 0$; more generally `IsCoercivePhi` holds for every mechanical Lagrangian $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V \in C^2(\mathbb{T}^n)$ ($\Phi(x, p) \ge \frac1{32}\lvert p\rvert^4 - \max \lvert DV\rvert \lvert p\rvert$ once $\lvert p\rvert^2 \ge 4\max \lvert V\rvert$). No `fderiv` junk value occurs (`hasFDerivAt_hamOfTonelli`), and `⨅ y, uε (φ j) y` is an attained minimum (`bddBelow` on nonempty domain), avoiding `csInf` junk values.
- **Readability and weak targets:** Clean, readable formulation faithful to Theorem 7.22, owner decision 7, and the 15 December 2026 owner decision.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.viscousCell_properties` is listed in `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** Zero mechanical warnings (no zero-argument `Prop` or structural issues) on `Viscous-Cell-Problem-Properties` (prior to recording, `coherence` reported only `docs/ledger.csv is out of date` from commit `022643777`, which `mfg.py audit` updates).
