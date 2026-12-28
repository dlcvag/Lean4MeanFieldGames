# Fidelity comparison: `Viscous-Adjoint-Mather-Measure`

- **Note:** `vault/PDEBase/HamiltonJacobi/Viscous-Adjoint-Mather-Measure.md`
- **Declaration:** `PDEBase.HamiltonJacobi.isMatherMeasure_of_viscousAdjoint`
- **Challenge:** `Challenges/PDEBase/HamiltonJacobi/ViscousAdjointMather.lean` (lines 65–80) and `Challenges/PDEBase/HamiltonJacobi/ViscousAdjointMather.json`
- **Spec files:** `lean/PDEBase/Spec/Control/PeriodicTonelli.lean`, `lean/PDEBase/Spec/Control/LagrangianFlow.lean`, `lean/PDEBase/Spec/Control/MatherMeasures.lean`, `lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean`, `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications*, `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.23 (`thm: PDE to have Mather measure 1`, lines 1068–1072), construction lines 1038–1066, proof lines 1077–1114, viscous cell problem `eq: cell 0 ep` (lines 940–960), standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30), together with Chapter 1's `Lec7-coercivity of H` (`literature/books/Tran2021/chapter1-HJ.tex`, lines 1287–1293), rulings in `docs/proposals/TRAN-CH7-STATEMENTS.md` (Owner decisions 1 and 7 of 13 December 2026), and the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`, resolving `TRAN-BERNSTEIN-PHI-COERCIVE` in `paper_registry/Tran2021.toml`)
- **Fingerprint:** `2090080343af2574a42c57fe59a7c67e3d7510b5b3f1d6663cb9df443325f9ad`
- **Auditor:** `antigravity` (`antigravity-audit-1`), `2026-12-15`

## 1. Premises from the source

Before inspecting the note, challenge, and Lean declaration, Tran (2021), `chapter-weakkam.tex` sets out the following premises for Theorem 7.23 (`thm: PDE to have Mather measure 1`, lines 1068–1072):
- **Standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, lines 18–30):** dimension $n \ge 1$ implicit; $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H(y, p) \le \theta^{-1} I_n$ for some $\theta > 0$, equivalently its Legendre-dual Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$.
- **Chapter 1 Bernstein coercivity (`Lec7-coercivity of H`, `chapter1-HJ.tex`, lines 1287–1293):** $\lim_{\lvert p\rvert \to \infty} \inf_{x} (\frac12 H(x, p)^2 + D_x H(x, p) \cdot p) = +\infty$, added by the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`) so the gradient bound of Theorem 7.22 yields $\operatorname{spt} \mu^\varepsilon \subseteq \mathbb{T}^n \times \overline{B}(0, C)$ directly (`chapter-weakkam.tex`, line 1057).
- **Procedure / hypotheses (lines 940–960, 1038–1066):**
  - A positive vanishing sequence $\varepsilon_k \to 0^+$.
  - For each $k$, $(u^{\varepsilon_k}, c_k)$ solves the viscous cell problem `eq: cell 0 ep`: $H(x, Du^\varepsilon(x)) = \varepsilon \Delta u^\varepsilon(x) + c^\varepsilon$ in $\mathbb{T}^n$ (classical $C^2$ periodic solution per Owner decision 7 of 13 December 2026).
  - For each $k$, $\sigma^{\varepsilon_k}$ is a nonnegative solution of unit mass $\int_{\mathbb{T}^n} \sigma^{\varepsilon_k}(x)\,dx = 1$ to the stationary adjoint equation `eq: adjoint 0 ep`, $-\operatorname{div}(D_p H(x, Du^\varepsilon) \sigma^\varepsilon) - \varepsilon \Delta \sigma^\varepsilon = 0$ in $\mathbb{T}^n$.
  - For each $k$, $\mu^{\varepsilon_k} \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\int_{\mathbb{T}^n \times \mathbb{R}^n} \psi(x, p)\,d\mu^{\varepsilon_k}(x, p) = \int_{\mathbb{T}^n} \psi(x, Du^{\varepsilon_k}(x))\,\sigma^{\varepsilon_k}(x)\,dx$ for every bounded continuous $\psi$.
  - $\mu^{\varepsilon_k} \to \mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ weakly (narrowly) in the sense of probability measures.
  - $\nu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\int_{\mathbb{T}^n \times \mathbb{R}^n} \psi(x, p)\,d\mu(x, p) = \int_{\mathbb{T}^n \times \mathbb{R}^n} \psi(x, D_v L(x, v))\,d\nu(x, v)$ for every bounded continuous $\psi$.
- **Conclusion (line 1071):** $\nu$ is a Mather measure (`IsMatherMeasure L ν`).

## 2. Mechanical checks

- `git branch --show-current` is `fix/tran-bernstein-coercive`.
- `python3 tools/mfg.py coherence` reports `coherence: 1565 notes, 0 problems` (zero mechanical warnings).
- No misprint in `paper_registry/misprints/Tran2021.md` concerns Theorem 7.23.

## 3. Binder and hypothesis classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | typing | Spatial dimension $n \ge 0$ (`Fin n`); the book takes $n \ge 1$ implicitly, and at $n = 0$ `TorusPhase 0` is a singleton and the theorem holds trivially. |
| `{θ : ℝ}` | standing | Uniform convexity parameter $\theta$ of `eq: L weak KAM` (`chapter-weakkam.tex:25–30`). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | standing | Periodic Tonelli Lagrangian $L(x, v)$ corresponding by Legendre transform to $H = \operatorname{hamOfTonelli} L$ (`eq: H weak KAM` / `eq: L weak KAM`). |
| `hL.theta_pos : 0 < θ` | standing | $\theta > 0$ (`IsPeriodicTonelli`, line 27). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | standing | $\mathbb{Z}^n$-periodicity of $L$ in position (`IsPeriodicTonelli`, line 27). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | standing | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`IsPeriodicTonelli`, line 27). |
| `hL.hess_lower` | standing | $\theta \lVert w \rVert^2 \le D^2_{vv} L(y, v)(w, w)$ (`IsPeriodicTonelli`, line 28). |
| `hL.hess_upper` | standing | $D^2_{vv} L(y, v)(w, w) \le \theta^{-1} \lVert w \rVert^2$ (`IsPeriodicTonelli`, line 28). |
| `(hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))` | ruled (docs/SPEC_CHANGES.md, 15 December 2026; paper_registry/Tran2021.toml, TRAN-BERNSTEIN-PHI-COERCIVE) | Coercivity of $\Phi(x, p) = \frac12 H(x, p)^2 + D_x H(x, p)\cdot p$ as $\lvert p\rvert \to \infty$ uniformly in $x$ (Chapter 1 `Lec7-coercivity of H`, `chapter1-HJ.tex`, lines 1287–1293), added by the owner's decision of 15 December 2026 (`IsCoercivePhi` is a `def`, not a `structure`, in `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:67-68`). |
| `(ε : ℕ → ℝ)`, `(hε : ∀ k, 0 < ε k)`, `(hε0 : Tendsto ε atTop (𝓝 0))` | source | Positive vanishing sequence $\varepsilon_k \to 0^+$ (`chapter-weakkam.tex:1058, 1070`). |
| `(cε : ℕ → ℝ)` and `(uε : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Viscous cell constants $c_k = \overline{H}^{\varepsilon_k}(0)$ and solutions $u^{\varepsilon_k}$ (`chapter-weakkam.tex:942, 1052, 1070`). |
| `hu` (`∀ k, IsViscousCellSolution (hamOfTonelli L) (ε k) (cε k) (uε k)`: `ContDiff ℝ 2 (uε k)`, `IsPeriodic (uε k)`, and `∀ x, H x (gradient (uε k) x) = ε k * Δ(uε k)(x) + cε k`) | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, Owner decision 7 of 13 December 2026) | Classical $C^2$ periodic solution of `eq: cell 0 ep` (lines 942, 950); Owner decision 7 fixes classical $C^2$ regularity for viscous cell solutions. |
| `(σε : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)` and `hσ` (`∀ k, IsStationaryAdjointDensity (hamOfTonelli L) (ε k) (uε k) (σε k)`: `Continuous (σε k)`, `IsPeriodic (σε k)`, `∀ x, 0 ≤ σε k x`, `∫ x in euclideanCell n, σε k x = 1`, weak adjoint identity `∀ φ ∈ C²_per, ∫ (⟪D_p H(x, Du_k), Dφ⟫ - ε_k Δφ) σ_k = 0`) | source | Nonnegative unit-mass solution of `eq: adjoint 0 ep` (`chapter-weakkam.tex:1043–1049`); the weak test form matches the integration by parts of lines 1080–1084 and 1095–1099 without requiring derivatives of $\sigma^{\varepsilon_k}$ or $D_p H(x, Du_k)$. |
| `(με : ℕ → ProbabilityMeasure (TorusPhase n))` and `hμε` (`∀ k ψ, ∫ q, ψ q ∂(με k) = ∫ x in euclideanCell n, ψ (torusQuotient n x, gradient (uε k) x) * σε k x`) | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md section 1.2 and Owner decision 1 of 13 December 2026) | Probability measures $\mu^{\varepsilon_k} \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ characterizing `chapter-weakkam.tex:1050–1054`; measures live on `TorusPhase n` per Owner decision 1. |
| `(μ : ProbabilityMeasure (TorusPhase n))` and `hlim : Tendsto με atTop (𝓝 μ)` | source | Narrow limit $\mu^{\varepsilon_k} \to \mu$ (`chapter-weakkam.tex:1058`; passing to a convergent sequence is equivalent to taking a convergent subsequence). |
| `(ν : ProbabilityMeasure (TorusPhase n))` and `hν` (`∀ ψ, ∫ q, ψ q ∂μ = ∫ q, ψ (q.1, DvL L (torusSection n q.1) q.2) ∂ν`) | source | Legendre pullback $\nu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ from $(x, p)$ to $(x, v)$ variables (`chapter-weakkam.tex:1060–1065`). |

## 4. Mathematical soundness, constants/witnesses, and absence of junk values

1. **Constants and witnesses:** None; the conclusion is `IsMatherMeasure L ν` for the given `ν`.
2. **Soundness under `IsPeriodicTonelli L θ` and `IsCoercivePhi (hamOfTonelli L)`:**
   - For $n = 0$, `TorusPhase 0` is a singleton, `IsCoercivePhi (hamOfTonelli L)` holds vacuously (take `R = 1`, since `‖p‖ = 0 < 1`), and the theorem holds trivially.
   - For $n \ge 1$, `hasFDerivAt_hamOfTonelli` (`lean/PDEBase/Control/MinimizerRegularity.lean:371`) guarantees that `Function.uncurry (hamOfTonelli L) = hamF (hamOfTonelli L)` is genuinely Fréchet differentiable everywhere, so `fderiv ℝ (hamF (hamOfTonelli L)) (x, p) (p, 0)` equals $D_x H(x, p) \cdot p$ with no junk value. With `hΦ`, the Bernstein uniform gradient bound of Theorem 7.22 yields $\operatorname{spt} \mu^{\varepsilon_k} \subseteq \mathbb{T}^n \times \overline{B}(0, C)$ directly for passing to the narrow limit in unbounded integrands; moreover, testing `hσ k` against $\varphi = u^{\varepsilon_k} \in C^2_{\mathrm{per}}$ and integrating `hu k` against $\sigma^{\varepsilon_k}$ yields $\int_{\mathbb{T}^n \times \mathbb{R}^n} (D_p H(x, p) \cdot p - H(x, p))\,d\mu^{\varepsilon_k} = -c^{\varepsilon_k}$ and hence uniformly bounded second moments $\sup_k \int \lVert p \rVert^2\,d\mu^{\varepsilon_k} < \infty$ as well.
   - For any $\phi \in C^2_{\mathrm{per}}$, narrow convergence $\mu^{\varepsilon_k} \to \mu$ passes the limit in `hσ k` to give $\int v \cdot D\phi\,d\nu = 0$ and $\int \lVert v \rVert\,d\nu < \infty$, so `IsClosedMeasure ν` holds (extending to $C^1_{\mathrm{per}}$ by approximation).
   - Passing $k \to \infty$ using $c^{\varepsilon_k} \to \overline{H}(0)$ (Theorem 7.22 part 3) gives $\int L\,d\nu = -\overline{H}(0)$, and Theorem 7.19 (`isMatherMeasure_of_closed_minimizing`) concludes `IsMatherMeasure L ν`.
3. **Sign check:** `IsViscousCellSolution` uses $H(x, Du) = \varepsilon \Delta u + c$ (`eq: cell 0 ep`), and `IsStationaryAdjointDensity` uses $\int (D_p H(x, Du) \cdot D\varphi - \varepsilon \Delta \varphi)\,\sigma = 0$, matching the integration by parts of $-\operatorname{div}(D_p H(x, Du)\sigma) - \varepsilon \Delta \sigma = 0$ (`eq: adjoint 0 ep`).
4. **No junk values:** `hamOfTonelli L x` is $C^2$ everywhere under `IsPeriodicTonelli L θ`, `hasFDerivAt_hamOfTonelli` ensures no `fderiv` junk value in `IsCoercivePhi`, `uε k` is $C^2$ by `IsViscousCellSolution`, `σε k` is continuous on the compact closure of `euclideanCell n`, and `L` is $\mathbb{Z}^n$-periodic so `DvL L (torusSection n q.1) q.2` is independent of the cell representative. Every `gradient` and Bochner integral is genuine.
5. **Vacuity check:** Non-vacuous: for mechanical Lagrangians $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V \in C^2(\mathbb{T}^n)$ (hence $\theta = 1$), $\Phi(x, p) = \frac12(\frac12\lvert p\rvert^2 + V(x))^2 + DV(x)\cdot p \ge \frac1{32}\lvert p\rvert^4 - \max\lvert DV\rvert\lvert p\rvert \to +\infty$ uniformly in $x$; for $V = 0$ ($L(x, v) = \frac{1}{2}\lVert v \rVert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$), $H(x, p) = \frac{1}{2}\lVert p \rVert^2$, $\varepsilon_k = (k + 1)^{-1}$, $c_k = 0$, $u_k = 0$, $\sigma_k = 1$, and $\mu_k = \mu = \nu = \operatorname{Haar}_{\mathbb{T}^n} \otimes \delta_0$ satisfy all hypotheses and yield a Mather measure.

## 5. Note and cross-reference fidelity

`vault/PDEBase/HamiltonJacobi/Viscous-Adjoint-Mather-Measure.md` accurately matches `isMatherMeasure_of_viscousAdjoint`, discloses all differences from Tran's book (including the added `Bernstein-Coercivity` hypothesis and resolved finding `TRAN-BERNSTEIN-PHI-COERCIVE`, the procedure expanded into hypotheses, narrow convergence, `TorusPhase n`, classical $C^2$ solutions, and hypotheses on $L$), and gives a valid vacuity check.

Verdict: PASS
