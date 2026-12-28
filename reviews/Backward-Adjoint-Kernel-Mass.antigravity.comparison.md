# Fidelity audit: `Backward-Adjoint-Kernel-Mass`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Backward-Adjoint-Kernel-Mass.md`
- **Challenge declaration:** `PDEBase.HamiltonJacobi.integral_backwardAdjointKernel_eq_one` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:166-174`, config `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.2, Lemma 7.28 (lines 1350–1367), under `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30), `eq:C1` (lines 1193–1198), and `eq:sig` (lines 1341–1349)
- **Misprints checked:** `paper_registry/misprints/Tran2021.md` row 71 (`D_pH(x, w^\varepsilon, Dw^\varepsilon)` at line 1363, read as `D_pH(x, Dw^\varepsilon)` from `eq:sig`)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `471dc8c7318765ef96ff9ebefe756ad62acab064f63df9f6209e9a5942190b8f`
- **Date:** 2026-12-13

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.2 (lines 18–30, 1193–1198, 1336–1367):
- Standing Chapter 7 assumption `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30): $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ and corresponding Tonelli Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$.
- Context immediately preceding Lemma 7.28: fix $\varepsilon > 0$ (lines 1164, 1331), let $w^\varepsilon$ solve `eq:C1` ($\varepsilon w^\varepsilon_t + H(x, Dw^\varepsilon) = \varepsilon^4 \Delta w^\varepsilon$ on $\mathbb{T}^n \times (0, 1)$ with smooth periodic initial datum at $t = 0$, lines 1193–1198), fix $x_0 \in \mathbb{T}^n$, and let $\sigma^\varepsilon$ be the nonnegative solution to `eq:sig` ($-\varepsilon \sigma^\varepsilon_t - \operatorname{div}(D_p H(x, Dw^\varepsilon)\sigma^\varepsilon) = \varepsilon^4 \Delta \sigma^\varepsilon$ in $\mathbb{T}^n \times (0, 1)$ with terminal value $\sigma^\varepsilon(\cdot, 1) = \delta_{x_0}$, lines 1341–1349). (Note: Lemma 7.28 itself omits an explicit assumption block; its variables $\varepsilon, w^\varepsilon, x_0, \sigma^\varepsilon$ are inherited from lines 1336–1349.)
- Conclusion of Lemma 7.28 (lines 1351–1355): $\int_{\mathbb{T}^n} \sigma^\varepsilon(x, t)\,dx = 1$ for all $t \in (0, 1)$.

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.integral_backwardAdjointKernel_eq_one` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:166-174`), including every field of `IsPeriodicTonelli` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`), `IsRegularizedCauchySolution` / `IsViscousHJSolutionL` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:99-103`, `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:132-145`), and every conjunct of `IsBackwardAdjointKernel` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:114-130`):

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
| `{ε : ℝ}` | `source` | Viscosity parameter $\varepsilon$ (`chapter-weakkam.tex`, lines 1331, 1343). |
| `(hε : 0 < ε)` | `source` | $\varepsilon > 0$ (Section 7.2.2, lines 1164, 1331). |
| `{g : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Initial datum $g$ of `eq:C1` (left arbitrary since the mass identity holds for any solution $w^\varepsilon$). |
| `{w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}` | `source` | Classical solution $w^\varepsilon$ of `eq:C1` (`chapter-weakkam.tex`, lines 1195, 1343). |
| `hw.1.x_smooth : ∀ t ∈ Ioc 0 1, ContDiff ℝ 2 (fun x => w (x, t))` | `source` | $w^\varepsilon(\cdot, t) \in C^2(\mathbb{R}^n)$ for $t \in (0, 1]$ (`chapter-weakkam.tex`, line 1331). |
| `hw.1.t_smooth : ∀ x, ContDiffOn ℝ 1 (fun t => w (x, t)) (Ioc 0 1)` | `source` | $w^\varepsilon(x, \cdot) \in C^1((0, 1])$ (`chapter-weakkam.tex`, line 1331). |
| `hw.1.cont : ContinuousOn w (univ ×ˢ Icc 0 1)` | `source` | Continuity of $w^\varepsilon$ up to $t = 0$. |
| `hw.1.bdd : ∃ C, ∀ p ∈ univ ×ˢ Icc 0 1, \lvert w p \rvert ≤ C` | `source` | Uniform boundedness of $w^\varepsilon$ on $\mathbb{T}^n \times [0, 1]$. |
| `hw.1.grad_bdd : ∃ G, ∀ p ∈ univ ×ˢ Ioc 0 1, ‖gradient (fun y => w (y, p.2)) p.1‖ ≤ G` | `source` | Uniform spatial gradient bound on $w^\varepsilon$. |
| `hw.1.eq : ∀ p ∈ univ ×ˢ Ioc 0 1, w_t - ε^3 Δw + ε⁻¹ H(x, Dw) = 0` | `source` | Regularized Cauchy PDE $\varepsilon w_t + H(x, Dw) = \varepsilon^4 \Delta w$ (`eq:C1`, line 1195), divided by $\varepsilon > 0$. |
| `hw.2.1 : ∀ t ∈ Icc 0 1, IsPeriodic (fun x => w (x, t))` | `source` | Spatial $\mathbb{Z}^n$-periodicity of $w^\varepsilon$. |
| `hw.2.2 : ∀ x, w (x, 0) = g x` | `source` | Initial value $w(\cdot, 0) = g$ (`eq:C1`, line 1196). |
| `{x₀ : EuclideanSpace ℝ (Fin n)}` | `source` | Terminal pole $x_0 \in \mathbb{T}^n$ lifted to $\mathbb{R}^n$ (`eq:sig`, line 1344). |
| `{σ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}` | `source` | Backward adjoint kernel $\sigma^\varepsilon$ of `eq:sig` (`chapter-weakkam.tex`, lines 1341–1354). |
| `hσ` conjunct 1 (`ContinuousOn σ (univ ×ˢ Ico 0 1)`) | `source` | Continuity of $\sigma^\varepsilon$ on $\mathbb{R}^n \times [0, 1)$ (away from the terminal Dirac pole at $t = 1$). |
| `hσ` conjunct 2 (`∀ t ∈ Ico 0 1, IsPeriodic (fun x => σ (x, t))`) | `source` | Spatial $\mathbb{Z}^n$-periodicity of $\sigma^\varepsilon(\cdot, t)$ on $\mathbb{T}^n$. |
| `hσ` conjunct 3 (`∀ x, ∀ t ∈ Ico 0 1, 0 ≤ σ (x, t)`) | `source` | Nonnegativity of the kernel $\sigma^\varepsilon$ (`chapter-weakkam.tex`, line 1348). |
| `hσ` conjunct 4 (`IntegrableOn σ (euclideanCell n ×ˢ Ioo 0 1)`) | `source` | Space-time integrability of $\sigma^\varepsilon$ on $(0, 1]^n \times (0, 1)$ (preventing `∫ = 0` junk). |
| `hσ` conjunct 5 (weak space-time identity for `eq:sig` against `ContDiff ℝ 2 φ`, spatially periodic) | `source` | Weak formulation of $-\varepsilon \sigma_t - \operatorname{div}(D_p H(x, Dw)\sigma) = \varepsilon^4 \Delta \sigma$ with terminal value $\delta_{x_0}$ at $t = 1$ (`chapter-weakkam.tex`, lines 1341–1349). |
| `(t : ℝ)` | `source` | Time variable $t$ (`chapter-weakkam.tex`, line 1353). |
| `(ht : t ∈ Set.Ioo 0 1)` | `source` | $t \in (0, 1)$ (`chapter-weakkam.tex`, line 1353). |

## Constants and witness dependencies

- No existential constants or witnesses appear in the conclusion `∫ x in AnalysisBase.Domains.euclideanCell n, σ (x, t) = 1`.

## Soundness and proof check

For every $t \in [0, 1)$, let $m(t) = \int_{(0, 1]^n} \sigma(x, t)\,dx$. Since $\sigma$ is continuous on $\mathbb{R}^n \times [0, 1)$ and `[0, 1]^n` is compact, `m` is continuous on `[0, 1)`. Testing `hσ` conjunct 5 with spatially constant test functions $\varphi(x, t) = \chi(t)$ ($\chi \in C^2(\mathbb{R})$) makes $D\varphi = 0$ and $\Delta \varphi = 0$, leaving
$$\varepsilon \int_0^1 m(t)\chi'(t)\,dt = \varepsilon\bigl(\chi(1) - \chi(0) m(0)\bigr).$$
Dividing by $\varepsilon > 0$ (`hε`), taking $\chi \equiv 1$ gives $m(0) = 1$, and taking $\chi(t) = \int_0^t \psi(s)\,ds$ for arbitrary $\psi \in C^\infty_c((0, 1))$ gives $\int_0^1 (m(t) - 1)\psi(t)\,dt = 0$ (since $\chi(0) = 0$ and $\chi(1) = \int_0^1 \psi$). By density/du Bois-Reymond and continuity of $m$ on `(0, 1)`, $m(t) = 1$ for all $t \in (0, 1)$ (including $n = 0$, where `euclideanCell 0` has volume `1`).

## Comparison checks

- **Source against note:** Faithful. Tran's unstated standing context for Lemma 7.28 is supplied explicitly and matches Section 7.2.2; row 71 of `paper_registry/misprints/Tran2021.md` ($D_p H(x, w^\varepsilon, Dw^\varepsilon)$ vs $D_p H(x, Dw^\varepsilon)$ at line 1363) is explicitly cited and read correctly.
- **Note against Lean:** Exact match between `## Statement` and `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:166-174`.
- **Vacuity and junk values:** Non-vacuous: `exists_backwardAdjointKernel` (`Backward-Adjoint-Kernel-Existence`) provides kernels in general, and for $L(x, v) = \frac{1}{2}\lVert v \rVert^2$, $g = 0$, $w = 0$, the periodized backward heat kernel has unit mass at every $t \in (0, 1)$. For $t \in (0, 1)$, $\sigma(\cdot, t)$ is continuous on compact $[0, 1]^n$, so $\int_{(0,1]^n} \sigma(x, t)\,dx$ is a genuine Bochner integral with no junk value.
- **Readability and weak targets:** Clear, faithful formalization of Lemma 7.28.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.integral_backwardAdjointKernel_eq_one` is listed in `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1531 notes, 0 problems` with zero mechanical warnings on `Backward-Adjoint-Kernel-Mass`.
