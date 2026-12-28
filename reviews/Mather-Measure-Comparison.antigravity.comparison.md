# Fidelity comparison: `Mather-Measure-Comparison`

- **Note:** `vault/PDEBase/HamiltonJacobi/Mather-Measure-Comparison.md`
- **Declaration:** `PDEBase.HamiltonJacobi.le_of_integral_le_matherMeasures`
- **Challenge:** `Challenges/PDEBase/HamiltonJacobi/ViscousAdjointMather.lean` (lines 130–142) and `Challenges/PDEBase/HamiltonJacobi/ViscousAdjointMather.json`
- **Spec files:** `lean/PDEBase/Spec/Control/PeriodicTonelli.lean`, `lean/PDEBase/Spec/Control/LagrangianFlow.lean`, `lean/PDEBase/Spec/Control/MatherMeasures.lean`, `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications*, `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.30 (`thm: CP with Mather measures`, lines 1422–1431; proof lines 1437–1458) and standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30), together with Chapter 1's `Lec7-coercivity of H` (`literature/books/Tran2021/chapter1-HJ.tex`, lines 1287–1293); rulings in `docs/proposals/TRAN-CH7-STATEMENTS.md` (Owner decisions 1 and 2 of 13 December 2026) and the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`, resolving `TRAN-BERNSTEIN-PHI-COERCIVE` in `paper_registry/Tran2021.toml`)
- **Fingerprint:** `1e99d29bef3cf39fbc5a14cf93692cbe6f36c89f07d83af18f65acc9d230fbe8`
- **Auditor:** `antigravity` (`antigravity-audit-1`), `2026-12-15`

## 1. Premises from the source

Before inspecting the note, challenge, and Lean declaration, Tran (2021), `chapter-weakkam.tex`, Theorem 7.30 (`thm: CP with Mather measures`, lines 1422–1431) states:
- **Standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, lines 18–30):** dimension $n \ge 1$ implicit; $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H(y, p) \le \theta^{-1} I_n$, equivalently its Legendre-dual Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$.
- **Chapter 1 Bernstein coercivity (`Lec7-coercivity of H`, `chapter1-HJ.tex`, lines 1287–1293):** $\lim_{\lvert p\rvert \to \infty} \inf_{x} (\frac12 H(x, p)^2 + D_x H(x, p) \cdot p) = +\infty$, added by the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`) because the proof constructs the regularized Cauchy solutions $w^\varepsilon, \bar w^\varepsilon$ of `eq:C1` and passes through Lemmas 7.25–7.26 and Theorem 7.29.
- **Theorem 7.30 hypotheses (lines 1424–1430):**
  - Normalization $\overline{H}(0) = 0$.
  - $u, \bar u \in \operatorname{Lip}(\mathbb{T}^n)$ are two viscosity solutions of `eq: cell 0`, $H(x, Du) = \overline{H}(0) = 0$ in $\mathbb{T}^n$.
  - $\int_{\mathbb{T}^n \times \mathbb{R}^n} \bar u(x)\,d\nu(x, v) \le \int_{\mathbb{T}^n \times \mathbb{R}^n} u(x)\,d\nu(x, v)$ for all Mather measures $\nu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$.
- **Conclusion (line 1430):** $\bar u(x) \le u(x)$ for all $x$.

## 2. Mechanical checks

- `git branch --show-current` is `fix/tran-bernstein-coercive`.
- `python3 tools/mfg.py coherence` reports `coherence: 1565 notes, 0 problems` (zero mechanical warnings).
- No misprint in `paper_registry/misprints/Tran2021.md` concerns Theorem 7.30.

## 3. Binder and hypothesis classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | typing | Spatial dimension $n \ge 0$ (`Fin n`); the book takes $n \ge 1$ implicitly, and at $n = 0$ `TorusPhase 0` is a singleton and the theorem holds directly. |
| `{θ : ℝ}` | standing | Uniform convexity parameter $\theta$ of `eq: L weak KAM` (`chapter-weakkam.tex:25–30`). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | standing | Periodic Tonelli Lagrangian $L(x, v)$ with Legendre Hamiltonian $H = \operatorname{hamOfTonelli} L$. |
| `hL.theta_pos`, `hL.periodic`, `hL.contDiff`, `hL.hess_lower`, `hL.hess_upper` | standing | All five fields of `IsPeriodicTonelli L θ`: $\theta > 0$, $\mathbb{Z}^n$-periodicity in position, $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$, and $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$ (`chapter-weakkam.tex:25–30`). |
| `(hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))` | ruled (docs/SPEC_CHANGES.md, 15 December 2026; paper_registry/Tran2021.toml, TRAN-BERNSTEIN-PHI-COERCIVE) | Coercivity of $\Phi(x, p) = \frac12 H(x, p)^2 + D_x H(x, p)\cdot p$ as $\lvert p\rvert \to \infty$ uniformly in $x$ (Chapter 1 `Lec7-coercivity of H`, `chapter1-HJ.tex`, lines 1287–1293), added by the owner's decision of 15 December 2026 (`IsCoercivePhi` is a `def`, not a `structure`, in `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:67-68`). |
| `{u ū : EuclideanSpace ℝ (Fin n) → ℝ}`, `hu_cont : Continuous u`, `hu_per : IsPeriodic u`, `hū_cont : Continuous ū`, `hū_per : IsPeriodic ū` | source | Two continuous $\mathbb{Z}^n$-periodic functions representing $u, \bar u$ on $\mathbb{T}^n$ (`chapter-weakkam.tex:1425`); under coercivity every continuous periodic cell solution is automatically Lipschitz, matching $\operatorname{Lip}(\mathbb{T}^n)$. |
| `hu : IsCellSolution (hamOfTonelli L) 0 0 u`, `hū : IsCellSolution (hamOfTonelli L) 0 0 ū` | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, Owner decision 2 of 13 December 2026) | Encodes both `eq: cell 0` and the normalization $\overline{H}(0) = 0$ (`chapter-weakkam.tex:1424–1425`) via cell solutions at level `0` per Owner decision 2. |
| `hle : ∀ ν : ProbabilityMeasure (TorusPhase n), IsMatherMeasure L ν → ∫ q, ū (torusSection n q.1) ∂ν ≤ ∫ q, u (torusSection n q.1) ∂ν` | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md section 1.2 and Owner decision 1 of 13 December 2026) | Integral comparison over every Mather measure $\nu$ (`chapter-weakkam.tex:1426–1430`); measures live on `TorusPhase n` per Owner decision 1. |
| `x : EuclideanSpace ℝ (Fin n)` (in conclusion `∀ x, ū x ≤ u x`) | source | Pointwise inequality $\bar u(x) \le u(x)$ (`chapter-weakkam.tex:1430`). |

## 4. Mathematical soundness, constants/witnesses, and absence of junk values

1. **Constants and witnesses:** None; the conclusion is the pointwise inequality `∀ x, ū x ≤ u x`.
2. **Inequality direction and soundness:**
   - For $n = 0$, `TorusPhase 0` is a singleton, `IsCoercivePhi (hamOfTonelli L)` holds vacuously (take `R = 1`, since `‖p‖ = 0 < 1`), $u, \bar u$ are constants, and `hle` against the unique invariant probability measure gives $\bar u \le u$ directly.
   - For $n \ge 1$, `hasFDerivAt_hamOfTonelli` (`lean/PDEBase/Control/MinimizerRegularity.lean:371`) guarantees that `Function.uncurry (hamOfTonelli L) = hamF (hamOfTonelli L)` is genuinely Fréchet differentiable everywhere, so `fderiv ℝ (hamF (hamOfTonelli L)) (x, p) (p, 0)` equals $D_x H(x, p) \cdot p$ with no junk value, and `hΦ` directly supplies the Bernstein bounds behind Tran's PDE proof (`chapter-weakkam.tex:1438–1458`) through `eq:C1`, Lemmas 7.25–7.26, and Theorem 7.29.
   - Convexity of $H$ gives $H(x, D\bar w^\varepsilon) - H(x, Dw^\varepsilon) \ge D_p H(x, Dw^\varepsilon) \cdot D(\bar w^\varepsilon - w^\varepsilon)$, yielding $\mathcal{L}^\varepsilon[\bar w^\varepsilon - w^\varepsilon] \le 0$, so $(\bar w^\varepsilon - w^\varepsilon)(x_0, 1) \le \int_0^1 \int_{\mathbb{T}^n} (\bar w^\varepsilon - w^\varepsilon)\,\sigma^\varepsilon$, and letting $\varepsilon_j \to 0$ gives $\bar u(x_0) - u(x_0) \le \int (\bar u - u)\,d\nu \le 0$ for the limit Mather measure $\nu$.
3. **No junk values:** Because `u` and `ū` are continuous and $\mathbb{Z}^n$-periodic, `q ↦ u (torusSection n q.1)` and `q ↦ ū (torusSection n q.1)` are continuous, bounded, and independent of the cell representative; against any probability measure `ν : ProbabilityMeasure (TorusPhase n)`, both functions are genuinely integrable, so neither Bochner integral can degenerate to Mathlib's junk value `0`, and `hasFDerivAt_hamOfTonelli` guarantees no `fderiv` junk value in `IsCoercivePhi`.
4. **Vacuity check:** Non-vacuous: for mechanical Lagrangians $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V \in C^2(\mathbb{T}^n)$ (hence $\theta = 1$), $\Phi(x, p) = \frac12(\frac12\lvert p\rvert^2 + V(x))^2 + DV(x)\cdot p \ge \frac1{32}\lvert p\rvert^4 - \max\lvert DV\rvert\lvert p\rvert \to +\infty$ uniformly in $x$; for $V = 0$ ($L(x, v) = \frac{1}{2}\lVert v \rVert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$), $H(x, p) = \frac{1}{2}\lVert p \rVert^2$, $\overline{H}(0) = 0$, and constant solutions $\bar u = 0$, $u = 1$ (or $\bar u = u = 0$) satisfy all hypotheses. Moreover, Mather measures always exist under `IsPeriodicTonelli L θ` (Theorem 7.9, `isLeast_integral_flowInvariant`), so `hle` is never vacuously true (if it were empty, $\bar u = 1, u = 0$ would refute the conclusion).

## 5. Note and cross-reference fidelity

`vault/PDEBase/HamiltonJacobi/Mather-Measure-Comparison.md` accurately states `le_of_integral_le_matherMeasures`, documents all design choices (the added `Bernstein-Coercivity` hypothesis and resolved finding `TRAN-BERNSTEIN-PHI-COERCIVE`, level `0` encoding $\overline{H}(0) = 0$, continuous periodic vs. Lipschitz, `torusSection` evaluation and integrability, hypotheses on $L$), and gives a thorough vacuity check.

Verdict: PASS
