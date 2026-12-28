# Fidelity comparison: `Backward-Adjoint-Mather-Measure`

- **Note:** `vault/PDEBase/HamiltonJacobi/Backward-Adjoint-Mather-Measure.md`
- **Declaration:** `PDEBase.HamiltonJacobi.isMatherMeasure_of_backwardAdjoint`
- **Challenge:** `Challenges/PDEBase/HamiltonJacobi/ViscousAdjointMather.lean` (lines 97–118) and `Challenges/PDEBase/HamiltonJacobi/ViscousAdjointMather.json`
- **Spec files:** `lean/PDEBase/Spec/Control/PeriodicTonelli.lean`, `lean/PDEBase/Spec/Control/LagrangianFlow.lean`, `lean/PDEBase/Spec/Control/MatherMeasures.lean`, `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean`, `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications*, `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.29 (`thm: PDE to have Mather measure 2`, lines 1385–1390), setup and construction lines 1154–1210 and 1336–1383, proof lines 1392–1416, standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30), together with Chapter 1's `Lec7-coercivity of H` (`literature/books/Tran2021/chapter1-HJ.tex`, lines 1287–1293); misprint row 72 of `paper_registry/misprints/Tran2021.md`; rulings in `docs/proposals/TRAN-CH7-STATEMENTS.md` (Owner decisions 1 and 2 of 13 December 2026) and the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`, resolving `TRAN-BERNSTEIN-PHI-COERCIVE` in `paper_registry/Tran2021.toml`)
- **Fingerprint:** `416400a72797d779a51fa7aae2952561251c14f79c2033ca6872f56cc2b80e34`
- **Auditor:** `antigravity` (`antigravity-audit-1`), `2026-12-15`

## 1. Premises from the source

Before inspecting the note, challenge, and Lean declaration, Tran (2021), `chapter-weakkam.tex` sets out the following premises for Theorem 7.29 (`thm: PDE to have Mather measure 2`, lines 1385–1390):
- **Standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, lines 18–30):** dimension $n \ge 1$ implicit; $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H(y, p) \le \theta^{-1} I_n$ for some $\theta > 0$, equivalently its Legendre-dual Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$.
- **Chapter 1 Bernstein coercivity (`Lec7-coercivity of H`, `chapter1-HJ.tex`, lines 1287–1293):** $\lim_{\lvert p\rvert \to \infty} \inf_{x} (\frac12 H(x, p)^2 + D_x H(x, p) \cdot p) = +\infty$, added by the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`) so Lemma 7.25 yields $\operatorname{spt} \mu^{\varepsilon_j} \subseteq \mathbb{T}^n \times \overline{B}(0, C)$ and Lemma 7.26 gives $w^{\varepsilon_j} \to u$ directly (`chapter-weakkam.tex`, line 1376).
- **Section 7.3.2 setup and construction (lines 1154–1206, 1336–1383):**
  - Normalization $\overline{H}(0) = 0$ and a cell solution $u \in \operatorname{Lip}(\mathbb{T}^n)$ (equivalently continuous $\mathbb{Z}^n$-periodic under coercivity) of $H(x, Du) = 0$ in $\mathbb{T}^n$.
  - Standard mollifier $\rho \in C_c^\infty(\mathbb{R}^n, [0, \infty))$ supported in $B(0, 1)$ with $\int \rho = 1$, forming $u^{\varepsilon^4} = \rho^{\varepsilon^4} \star u$.
  - Terminal point $x_0 \in \mathbb{T}^n$ (lifted to $\mathbb{R}^n$) and positive vanishing sequence $\varepsilon_j \to 0^+$.
  - For each $j$, $w^{\varepsilon_j}$ solves `eq:C1`: $\varepsilon_j w_t + H(x, Dw) = \varepsilon_j^4 \Delta w$ in $\mathbb{T}^n \times (0, 1)$ with $w(\cdot, 0) = u^{\varepsilon_j^4}$.
  - For each $j$, $\sigma^{\varepsilon_j} \ge 0$ solves the backward adjoint equation `eq:sig`: $-\varepsilon_j \sigma_t - \operatorname{div}(D_p H(x, Dw^{\varepsilon_j}) \sigma) = \varepsilon_j^4 \Delta \sigma$ in $\mathbb{T}^n \times (0, 1)$ with $\sigma(\cdot, 1) = \delta_{x_0}$.
  - For each $j$, $\mu^{\varepsilon_j} \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\int \psi(x, p)\,d\mu^{\varepsilon_j}(x, p) = \int_0^1 \int_{\mathbb{T}^n} \psi(x, Dw^{\varepsilon_j}(x, t)) \sigma^{\varepsilon_j}(x, t)\,dx\,dt$ for all bounded continuous $\psi$ (correcting the misprint $Du^\varepsilon$ at line 1372, row 72 of `paper_registry/misprints/Tran2021.md`).
  - $\mu^{\varepsilon_j} \to \mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ weakly (narrowly), and $\nu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\int \psi(x, p)\,d\mu = \int \psi(x, D_v L(x, v))\,d\nu$ for all bounded continuous $\psi$.
- **Conclusion (line 1389):** $\nu$ is a Mather measure (`IsMatherMeasure L ν`).

## 2. Mechanical checks

- `git branch --show-current` is `fix/tran-bernstein-coercive`.
- `python3 tools/mfg.py coherence` reports `coherence: 1565 notes, 0 problems` (zero mechanical warnings).
- Misprint row 72 of `paper_registry/misprints/Tran2021.md` (`Du^ε` printed for `Dw^ε(x, t)` at line 1372) is properly handled and documented.

## 3. Binder and hypothesis classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | typing | Spatial dimension $n \ge 0$ (`Fin n`); the book takes $n \ge 1$ implicitly, and at $n = 0$ `TorusPhase 0` is a singleton and `ρ ≡ 1` is a standard mollifier so the theorem holds non-vacuously. |
| `{θ : ℝ}` | standing | Uniform convexity parameter $\theta$ of `eq: L weak KAM` (`chapter-weakkam.tex:25–30`). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | standing | Periodic Tonelli Lagrangian $L(x, v)$ with Legendre Hamiltonian $H = \operatorname{hamOfTonelli} L$. |
| `hL.theta_pos`, `hL.periodic`, `hL.contDiff`, `hL.hess_lower`, `hL.hess_upper` | standing | All five fields of `IsPeriodicTonelli L θ`: $\theta > 0$, $\mathbb{Z}^n$-periodicity in position, $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$, and $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$ (`chapter-weakkam.tex:25–30`). |
| `(hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))` | ruled (docs/SPEC_CHANGES.md, 15 December 2026; paper_registry/Tran2021.toml, TRAN-BERNSTEIN-PHI-COERCIVE) | Coercivity of $\Phi(x, p) = \frac12 H(x, p)^2 + D_x H(x, p)\cdot p$ as $\lvert p\rvert \to \infty$ uniformly in $x$ (Chapter 1 `Lec7-coercivity of H`, `chapter1-HJ.tex`, lines 1287–1293), added by the owner's decision of 15 December 2026 (`IsCoercivePhi` is a `def`, not a `structure`, in `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:67-68`). |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}`, `hu_cont : Continuous u`, `hu_per : IsPeriodic u` | source | Cell solution $u$ fixed in Section 7.3.2 (`chapter-weakkam.tex:1154`); under coercivity continuous periodic cell solutions are automatically Lipschitz. |
| `hu : IsCellSolution (hamOfTonelli L) 0 0 u` | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, Owner decision 2 of 13 December 2026) | Encodes both $H(x, Du) = 0$ and the normalization $\overline{H}(0) = 0$ (`chapter-weakkam.tex:1154, 1174, 1387`) via `IsCellSolution` at level `0` per Owner decision 2. |
| `{ρ : EuclideanSpace ℝ (Fin n) → ℝ}` and `hρ : IsStandardMollifier ρ` (`ContDiff ℝ ∞ ρ`, `∀ x, 0 ≤ ρ x`, `tsupport ρ ⊆ Metric.ball 0 1`, `∫ x, ρ x = 1`) | source | Standard mollifier (`chapter-weakkam.tex:1179`, `appendix-HJ-notions.tex:146–149`). |
| `(x₀ : EuclideanSpace ℝ (Fin n))` | source | Terminal Dirac point $x_0$ for `eq:sig` (`chapter-weakkam.tex:1344, 1347`). |
| `(ε : ℕ → ℝ)`, `(hε : ∀ j, 0 < ε j)`, `(hε0 : Tendsto ε atTop (𝓝 0))` | source | Positive vanishing sequence $\varepsilon_j \to 0^+$ (`chapter-weakkam.tex:1377, 1388`). |
| `(wε : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ)` and `hw : ∀ j, IsRegularizedCauchySolution (hamOfTonelli L) (ε j) (mollify ρ (ε j ^ 4) u) (wε j)` (fields of `IsViscousHJSolutionL`: `x_smooth`, `t_smooth`, `cont`, `bdd`, `grad_bdd`, `eq`; plus `∀ t ∈ Icc 0 1, IsPeriodic (fun x => wε j (x, t))` and `∀ x, wε j (x, 0) = mollify ρ (ε j ^ 4) u x`) | source | Classical periodic solution of `eq:C1`, $\varepsilon_j w_t + H(x, Dw) = \varepsilon_j^4 \Delta w$ on $\mathbb{T}^n \times (0, 1]$ with $w(\cdot, 0) = u^{\varepsilon_j^4}$ (`chapter-weakkam.tex:1193–1198, 1331`). |
| `(σε : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ)` and `hσ : ∀ j, IsBackwardAdjointKernel (hamOfTonelli L) (ε j) (wε j) x₀ (σε j)` (`ContinuousOn` on `univ ×ˢ Ico 0 1`, periodic on `Ico 0 1`, nonnegative on `Ico 0 1`, `IntegrableOn` on `euclideanCell n ×ˢ Ioo 0 1`, weak space-time adjoint identity for all periodic $C^2$ test functions $\varphi$) | source | Nonnegative backward adjoint kernel solving `eq:sig` with terminal datum $\delta_{x_0}$ (`chapter-weakkam.tex:1341–1349`); weak form holds the terminal Dirac condition and avoids assuming derivatives of $\sigma^{\varepsilon_j}$. |
| `(με : ℕ → ProbabilityMeasure (TorusPhase n))` and `hμε` (`∀ j ψ, ∫ q, ψ q ∂(με j) = ∫ t in 0..1, ∫ x in euclideanCell n, ψ (torusQuotient n x, gradient (fun y => wε j (y, t)) x) * σε j (x, t)`) | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md section 1.2 and Owner decision 1 of 13 December 2026) | Probability measures $\mu^{\varepsilon_j}$ on `TorusPhase n` (`chapter-weakkam.tex:1370–1375`, with $Dw_j(x, t)$ per misprint row 72; measures live on `TorusPhase n` per Owner decision 1). |
| `(μ : ProbabilityMeasure (TorusPhase n))` and `hlim : Tendsto με atTop (𝓝 μ)` | source | Narrow limit $\mu^{\varepsilon_j} \to \mu$ (`chapter-weakkam.tex:1377`; convergent sequence is equivalent to convergent subsequence). |
| `(ν : ProbabilityMeasure (TorusPhase n))` and `hν` (`∀ ψ, ∫ q, ψ q ∂μ = ∫ q, ψ (q.1, DvL L (torusSection n q.1) q.2) ∂ν`) | source | Legendre pullback $\nu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex:1379–1383`). |

## 4. Mathematical soundness, constants/witnesses, and absence of junk values

1. **Constants and witnesses:** None; the conclusion is `IsMatherMeasure L ν` for the given `ν`.
2. **Sign verification:**
   - In `IsRegularizedCauchySolution`, `IsViscousHJSolutionL (ε ^ 3) 0 (fun x p => ε⁻¹ * H x p) 1 w` asserts $w_t - \varepsilon^3 \Delta w + \varepsilon^{-1} H(x, Dw) = 0$; multiplying by $\varepsilon > 0$ gives $\varepsilon w_t + H(x, Dw) = \varepsilon^4 \Delta w$, matching `eq:C1` (line 1195).
   - In `IsBackwardAdjointKernel`, integrating $-\varepsilon \sigma_t - \operatorname{div}(D_p H(x, Dw)\sigma) - \varepsilon^4 \Delta \sigma = 0$ with $\sigma(\cdot, 1) = \delta_{x_0}$ against periodic $C^2$ $\varphi(x, t)$ by parts yields $\int_0^1 \int_{\mathbb{T}^n} \sigma (\varepsilon \varphi_t + D_p H(x, Dw) \cdot D\varphi - \varepsilon^4 \Delta \varphi)\,dx\,dt = \varepsilon \varphi(x_0, 1) - \varepsilon \int_{\mathbb{T}^n} \sigma(x, 0)\varphi(x, 0)\,dx$, matching lines 124–130 of `ViscousAdjoint.lean` and Tran lines 1396–1399 and 1408–1411.
3. **Soundness under `IsPeriodicTonelli L θ` and `IsCoercivePhi (hamOfTonelli L)`:**
   - For $n = 0$, `TorusPhase 0` is a singleton, `IsCoercivePhi (hamOfTonelli L)` holds vacuously (take `R = 1`, since `‖p‖ = 0 < 1`), and the theorem holds trivially.
   - For $n \ge 1$, `hasFDerivAt_hamOfTonelli` (`lean/PDEBase/Control/MinimizerRegularity.lean:371`) guarantees that `Function.uncurry (hamOfTonelli L) = hamF (hamOfTonelli L)` is genuinely Fréchet differentiable everywhere, so `fderiv ℝ (hamF (hamOfTonelli L)) (x, p) (p, 0)` equals $D_x H(x, p) \cdot p$ with no junk value. Testing `hσ j` against space-independent $\varphi(x, t) = \eta(t)$ forces $\int_{\mathbb{T}^n} \sigma^{\varepsilon_j}(x, t)\,dx = 1$ for all $t \in [0, 1)$ (Lemma 7.28). With `hΦ`, Lemma 7.25's Bernstein gradient bound directly gives $\operatorname{spt} \mu^{\varepsilon_j} \subseteq \mathbb{T}^n \times \overline{B}(0, C)$ and Lemma 7.26 gives $\lVert w^{\varepsilon_j} - u \rVert_\infty \le C \varepsilon_j$ (hence $w^{\varepsilon_j} \to u$ and uniform boundedness $\lVert w^{\varepsilon_j} \rVert_\infty \le M_1$; uniform second moments also follow from the adjoint energy identity).
   - Approximating $w^{\varepsilon_j}$ by periodic $C^2$ functions in `hσ j` and combining with `eq:C1` yields $\int (D_p H(x, p) \cdot p - H(x, p))\,d\mu^{\varepsilon_j} = \varepsilon_j w^{\varepsilon_j}(x_0, 1) - \varepsilon_j \int w^{\varepsilon_j}(\cdot, 0)\sigma^{\varepsilon_j}(\cdot, 0) \to 0$.
   - Narrow convergence passes the limit in `hσ j` (`IsClosedMeasure ν`) and in the action identity ($\int L\,d\nu = 0 = -\overline{H}(0)$), and Theorem 7.19 yields `IsMatherMeasure L ν`.
4. **No junk values:** `hamOfTonelli L x` is $C^2$ everywhere, `hasFDerivAt_hamOfTonelli` ensures no `fderiv` junk value in `IsCoercivePhi`, `wε j (·, t)` is $C^2$ for $t \in (0, 1]$, `σε j` is continuous on $\mathbb{R}^n \times [0, 1)$ and integrable on `euclideanCell n ×ˢ Ioo 0 1`, `gradient (fun y => wε j (y, t)) x` is jointly measurable and bounded on `Ioc 0 1`, and `L` is $\mathbb{Z}^n$-periodic so `DvL L (torusSection n q.1) q.2` is independent of the representative. Every derivative and Bochner integral is genuine.
5. **Vacuity check:** Non-vacuous: for mechanical Lagrangians $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V \in C^2(\mathbb{T}^n)$ (hence $\theta = 1$), $\Phi(x, p) = \frac12(\frac12\lvert p\rvert^2 + V(x))^2 + DV(x)\cdot p \ge \frac1{32}\lvert p\rvert^4 - \max\lvert DV\rvert\lvert p\rvert \to +\infty$ uniformly in $x$; for $V = 0$ ($L(x, v) = \frac{1}{2}\lVert v \rVert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$), $u = 0$, $w_j = 0$, $\sigma_j$ the periodic backward heat kernel at diffusivity $\varepsilon_j^3$ from $x_0$, $\mu_j = m_j \otimes \delta_0 \to \delta_{[x_0]} \otimes \delta_0 = \mu = \nu$, which is flow-invariant with action $0$, hence a Mather measure.

## 5. Note and cross-reference fidelity

`vault/PDEBase/HamiltonJacobi/Backward-Adjoint-Mather-Measure.md` accurately describes `isMatherMeasure_of_backwardAdjoint`, documents all differences from Tran (2021) (including the added `Bernstein-Coercivity` hypothesis and resolved finding `TRAN-BERNSTEIN-PHI-COERCIVE`) and misprint row 72, and provides a valid vacuity check.

Verdict: PASS
