# Fidelity audit: `Backward-Adjoint-Kernel-Existence`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Backward-Adjoint-Kernel-Existence.md`
- **Challenge declaration:** `PDEBase.HamiltonJacobi.exists_backwardAdjointKernel` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:153-160`, config `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.2: `eq:C1` (lines 1193–1198) and `eq:sig` with unnumbered existence/positivity prose (lines 1336–1349), under `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30); authorized as a `project-lemma` under `plan.md` section 7 (line 547) and `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 337–342, 870)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `925f61940f3e45c6ba24f0717408494210b56173a54f56b706a06d4ff73f25dd`
- **Date:** 2026-12-13

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.2 (lines 18–30, 1193–1198, 1336–1349):
- Standing Chapter 7 assumption `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30): $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ and corresponding Tonelli Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$.
- Regularized Cauchy problem `eq:C1` (lines 1193–1198): for $\varepsilon > 0$, $w^\varepsilon$ solves $\varepsilon w^\varepsilon_t + H(x, Dw^\varepsilon) = \varepsilon^4 \Delta w^\varepsilon$ on $\mathbb{T}^n \times (0, 1)$ with initial datum $w^\varepsilon(\cdot, 0) = g$ (taken as $u^{\varepsilon^4}$ in `eq:C1`).
- Backward adjoint equation `eq:sig` (lines 1341–1349):
  $$-\varepsilon \sigma^\varepsilon_t - \operatorname{div}(D_p H(x, Dw^\varepsilon)\sigma^\varepsilon) = \varepsilon^4 \Delta \sigma^\varepsilon \quad \text{in } \mathbb{T}^n \times (0, 1), \qquad \sigma^\varepsilon(x, 1) = \delta_{x_0},$$
  for a given point $x_0 \in \mathbb{T}^n$. After `eq:sig`, Tran remarks without a numbered theorem or proof: "It is clear that $\sigma^\varepsilon > 0$ in $\mathbb{T}^n \times (0, 1)$. Basically, $\sigma^\varepsilon$ is the fundamental solution to the above backward parabolic equation in $\mathbb{T}^n \times (0, 1)$."
- Because Tran states this as unnumbered prose without a formal theorem (or general smooth initial datum `g`), formalizing existence as an explicit `project-lemma` is required to prevent Lemma 7.28 and Theorems 7.29–7.30 from being vacuous (`plan.md` section 7, line 547; `docs/proposals/TRAN-CH7-STATEMENTS.md`, lines 337–342, 870).

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.exists_backwardAdjointKernel` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:153-160`), including every field of `IsPeriodicTonelli` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`), `IsRegularizedCauchySolution` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:99-103`), and `IsViscousHJSolutionL` (`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:132-145`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `standing` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (lifted to $\mathbb{R}^n$). |
| `{θ : ℝ}` | `standing` | Uniform convexity/boundedness constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex`, lines 24–30). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Periodic Tonelli Lagrangian $L(y, v)$ with Hamiltonian `H = hamOfTonelli L` (`chapter-weakkam.tex`, lines 18–30). |
| `hL.theta_pos : 0 < θ` | `standing` | $\theta > 0$ (`chapter-weakkam.tex`, line 27). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | $\mathbb{Z}^n$-periodicity of $L$ (`chapter-weakkam.tex`, line 27). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex`, line 27). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex`, line 28). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex`, line 28). |
| `{ε : ℝ}` | `source` | Viscosity parameter $\varepsilon$ (`chapter-weakkam.tex`, line 1195). |
| `(hε : 0 < ε)` | `source` | $\varepsilon > 0$ (Section 7.2.2, lines 940, 1164, 1331). |
| `{g : EuclideanSpace ℝ (Fin n) → ℝ}` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, lines 337–342, 870)` | Initial datum $g$ of `eq:C1` (project lemma generalizing the book's mollified datum $u^{\varepsilon^4}$ to any $C^2$ periodic datum). |
| `(hg : ContDiff ℝ 2 g)` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, lines 337–342, 870)` | $g \in C^2(\mathbb{R}^n)$, covering $u^{\varepsilon^4}$ and supplying parabolic regularity up to $t = 0$. |
| `(hg_per : IsPeriodic g)` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, lines 337–342, 870)` | $\mathbb{Z}^n$-periodicity of $g$ (`g` on $\mathbb{T}^n$). |
| `{w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}` | `source` | Classical solution $w^\varepsilon$ of `eq:C1` (`chapter-weakkam.tex`, lines 1195, 1343). |
| `hw.1.x_smooth : ∀ t ∈ Ioc 0 1, ContDiff ℝ 2 (fun x => w (x, t))` | `source` | $w^\varepsilon(\cdot, t) \in C^2(\mathbb{R}^n)$ for $t \in (0, 1]$ (`chapter-weakkam.tex`, line 1331). |
| `hw.1.t_smooth : ∀ x, ContDiffOn ℝ 1 (fun t => w (x, t)) (Ioc 0 1)` | `source` | $w^\varepsilon(x, \cdot) \in C^1((0, 1])$ (`chapter-weakkam.tex`, line 1331). |
| `hw.1.cont : ContinuousOn w (univ ×ˢ Icc 0 1)` | `source` | Continuity of $w^\varepsilon$ up to $t = 0$ on $\mathbb{R}^n \times [0, 1]$. |
| `hw.1.bdd : ∃ C, ∀ p ∈ univ ×ˢ Icc 0 1, \lvert w p \rvert ≤ C` | `source` | Uniform boundedness of $w^\varepsilon$ on $\mathbb{T}^n \times [0, 1]$. |
| `hw.1.grad_bdd : ∃ G, ∀ p ∈ univ ×ˢ Ioc 0 1, ‖gradient (fun y => w (y, p.2)) p.1‖ ≤ G` | `source` | Uniform spatial gradient bound on $w^\varepsilon$ (as in Lemma 7.25). |
| `hw.1.eq : ∀ p ∈ univ ×ˢ Ioc 0 1, w_t - ε^3 Δw + 0 * w + ε⁻¹ H(x, Dw) = 0` | `source` | Regularized Cauchy PDE $\varepsilon w_t + H(x, Dw) = \varepsilon^4 \Delta w$ (`eq:C1`, line 1195), divided by $\varepsilon > 0$. |
| `hw.2.1 : ∀ t ∈ Icc 0 1, IsPeriodic (fun x => w (x, t))` | `source` | Spatial $\mathbb{Z}^n$-periodicity of $w^\varepsilon(\cdot, t)$ on $\mathbb{T}^n \times [0, 1]$. |
| `hw.2.2 : ∀ x, w (x, 0) = g x` | `source` | Initial condition $w(\cdot, 0) = g$ (`eq:C1`, line 1196). |
| `(x₀ : EuclideanSpace ℝ (Fin n))` | `source` | Terminal pole $x_0 \in \mathbb{T}^n$ lifted to $\mathbb{R}^n$ (`eq:sig`, line 1344). |

## Constants and witness dependencies

- The existential witness `σ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ` may depend on `n`, `θ`, `L`, `ε`, `g`, `w`, and `x₀`, matching Tran's fundamental solution $\sigma^\varepsilon$ of `eq:sig` anchored at $(x_0, 1)$ with drift $D_p H(x, Dw)$.

## Proof sketch (project lemma check)

1. **Signs of the weak form (`IsBackwardAdjointKernel`):** Multiplying Tran's backward equation $-\varepsilon \sigma_t - \operatorname{div}(D_p H(x, Dw) \sigma) - \varepsilon^4 \Delta \sigma = 0$ by a smooth periodic test function $\varphi(x, t)$ and integrating over $\mathbb{T}^n \times (0, 1)$ integrates $-\varepsilon \sigma_t \varphi$ in $t$ to $+\varepsilon \sigma \varphi_t - \varepsilon [\sigma(\cdot, 1)\varphi(\cdot, 1) - \sigma(\cdot, 0)\varphi(\cdot, 0)]$, integrates $-\operatorname{div}(b \sigma)\varphi$ in $x$ to $+\sigma b \cdot D\varphi$, and integrates $-\varepsilon^4 (\Delta \sigma)\varphi$ in $x$ to $-\varepsilon^4 \sigma \Delta \varphi$. Moving the boundary terms $\varepsilon \varphi(x_0, 1) - \varepsilon \int_{\mathbb{T}^n} \sigma(x, 0) \varphi(x, 0)\,dx$ to the right-hand side reproduces `lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:124-130` identically (`chapter-weakkam.tex`, lines 1396–1399).
2. **Dimension $n = 0$:** `EuclideanSpace ℝ (Fin 0)` is a singleton `{0}` with `volume (euclideanCell 0) = 1`. Taking `σ ≡ 1` gives continuity on `univ ×ˢ Ico 0 1`, trivial periodicity, `0 < σ(0, t)` on `(0, 1)`, `IntegrableOn` on `euclideanCell 0 ×ˢ Ioo 0 1`, and weak identity `∫ t in 0..1, ε * deriv (φ (0, ·)) t = ε * φ (0, 1) - ε * φ (0, 0)` by the Fundamental Theorem of Calculus since `ContDiff ℝ 2 φ`.
3. **Dimension $n \ge 1$:** Under `hL`, `H = hamOfTonelli L` is $C^2$ and $\mathbb{Z}^n$-periodic in $x$, so $D_p H$ is $C^1$ and bounded on `Set.univ ×ˢ Metric.closedBall 0 G`. Together with `hw.1.grad_bdd`, the drift $b(x, t) = D_p H(x, Dw(x, t))$ is uniformly bounded on $\mathbb{T}^n \times (0, 1]$, periodic in $x$, and smooth in $x$ for $t > 0$ (indeed, since $g \in C^2(\mathbb{T}^n)$, parabolic regularity for `hw.1.eq` extends $Dw$ continuously up to $t = 0$). Reversing time $s = 1 - t \in (0, 1]$, `eq:sig` becomes the uniformly parabolic forward Fokker–Planck equation $\sigma_s = \varepsilon^3 \Delta \sigma + \varepsilon^{-1} \operatorname{div}(b(x, 1 - s)\sigma)$ on $\mathbb{T}^n$ with initial datum $\delta_{x_0}$. By standard Levi parametrix / Aronson fundamental-solution construction on $\mathbb{T}^n$ (for uniformly elliptic diffusion coefficient $\varepsilon^3 > 0$ and bounded measurable drift $b$), there exists a fundamental solution $\sigma(x, t)$ that is periodic in $x$, continuous on $\mathbb{R}^n \times [0, 1)$ (since $t = 0$ corresponds to $s = 1 > 0$, strictly away from the pole at $s = 0$), strictly positive on $\mathbb{R}^n \times (0, 1)$ by Aronson's lower Gaussian bound / strong maximum principle, satisfies $\int_{\mathbb{T}^n} \sigma(x, t)\,dx = 1$ for $t \in [0, 1)$ (giving `IntegrableOn σ (euclideanCell n ×ˢ Ioo 0 1)` by Tonelli's theorem), and satisfies the weak space-time identity for every $\varphi \in C^2(\mathbb{R}^n \times \mathbb{R})$ periodic in $x$.

## Comparison checks

- **Project-lemma compliance (`plan.md` section 7, line 547):** Passed. `vault/PDEBase/HamiltonJacobi/Backward-Adjoint-Kernel-Existence.md` carries the `project-lemma` tag in front matter and states explicitly in `## Fidelity` item 1 that Tran asserts positivity and fundamental-solution existence without a proof or theorem number (`chapter-weakkam.tex`, lines 1339–1350).
- **Source against note:** Faithful. All hypotheses (including the $C^2$ periodic initial datum `g` covering $u^{\varepsilon^4}$ and omitting unproved uniqueness of weak kernels) and conclusions ($\sigma$ satisfies `IsBackwardAdjointKernel` and $\sigma(x, t) > 0$ on $\mathbb{R}^n \times (0, 1)$) match the note accurately.
- **Note against Lean:** Exact match between `## Statement` and `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:153-160`.
- **Vacuity and junk values:** Non-vacuous ($L(x, v) = \frac{1}{2}\lVert v \rVert^2$, $g = 0$, $w = 0$, periodized backward heat kernel on $\mathbb{T}^n \times (0, 1)$). `IsBackwardAdjointKernel` explicitly requires `IntegrableOn σ (euclideanCell n ×ˢ Ioo 0 1)` (`ViscousAdjoint.lean:121`), and `ContDiff ℝ 2 φ` with spatial periodicity ensures all test derivatives are bounded and continuous, preventing `∫ = 0` or `deriv = 0` junk values.
- **Readability and weak targets:** Clear, self-contained formulation eliminating vacuity for Lemma 7.28 and Theorems 7.29–7.30.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.exists_backwardAdjointKernel` is listed in `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1531 notes, 0 problems` with zero mechanical warnings on `Backward-Adjoint-Kernel-Existence`.
