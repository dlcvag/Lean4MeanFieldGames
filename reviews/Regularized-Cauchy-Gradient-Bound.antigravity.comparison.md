# Fidelity audit: `Regularized-Cauchy-Gradient-Bound`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Regularized-Cauchy-Gradient-Bound.md`
- **Challenge declaration:** `PDEBase.HamiltonJacobi.regularizedCauchy_gradient_bound` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:145-157`, config `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex`, Lemma 7.25 (`lem:grad-bound`, lines 1216–1259), under `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30), `eq:C1` (lines 1193–1198), standard mollifier (`chapter-weakkam.tex`, lines 1179–1181; `appendix-HJ-notions.tex`, lines 146–149), Chapter 1's `Lec7-coercivity of H` (`literature/books/Tran2021/chapter1-HJ.tex`, lines 1287–1293), owner decisions 2 and 8 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, lines 608–609, 884, 890), `docs/SPEC_CHANGES.md` (13 December 2026), and the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`)
- **Findings checked:** `paper_registry/Tran2021.toml` (`TRAN-BERNSTEIN-PHI-COERCIVE` `resolved`, 15 December 2026)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `9f665cc42e0febc19d30b5f6f323e6e9de18b928e7d64df2be40640b2428c121`
- **Date:** `2026-12-15`

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.2 (lines 18–30, 1174–1198, 1216–1259), and `chapter1-HJ.tex` (lines 1287–1293):
- Standing Chapter 7 assumption `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30): $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ and corresponding Tonelli Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$.
- Chapter 1's Bernstein coercivity condition `Lec7-coercivity of H` (`chapter1-HJ.tex`, lines 1287–1293): $\lim_{\lvert p\rvert \to \infty} \inf_{x} (\frac12 H(x, p)^2 + D_x H(x, p) \cdot p) = +\infty$, used in the Bernstein step of Lemma 7.25 (`chapter-weakkam.tex`, lines 1255–1258) and added by the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`).
- Cell solution $u \in \mathrm{Lip}(\mathbb{T}^n)$ of `eq: cell 0`: $H(x, Du) = \overline{H}(0)$ in $\mathbb{T}^n$ (note: line 1174 normalizes $\overline{H}(0) = 0$ for simplicity, which is not needed for Lemma 7.25 itself).
- Standard mollifier $\rho \in C^\infty_c(\mathbb{R}^n, [0, \infty))$ with $\operatorname{supp}(\rho) \subset B(0, 1)$, $\int \rho = 1$ (`appendix-HJ-notions.tex`, lines 146–149), and $u^{\varepsilon^4} = \rho^{\varepsilon^4} \star u$.
- For $\varepsilon > 0$ ($\varepsilon \in (0, 1)$ per owner decision 8), $w^\varepsilon$ solves `eq:C1` ($\varepsilon w^\varepsilon_t + H(x, Dw^\varepsilon) = \varepsilon^4 \Delta w^\varepsilon$ in $\mathbb{T}^n \times (0, 1)$ with $w^\varepsilon(\cdot, 0) = u^{\varepsilon^4}$).
- Conclusion of Lemma 7.25 (lines 1218–1221): there is $C > 0$ independent of $\varepsilon$ such that
  $$\varepsilon \|w^\varepsilon_t\|_{L^\infty(\mathbb{T}^n \times [0, 1])} + \|Dw^\varepsilon\|_{L^\infty(\mathbb{T}^n \times [0, 1])} \le C.$$

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.regularizedCauchy_gradient_bound` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:145-157`), including every field of `IsPeriodicTonelli` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`) and every conjunct of `IsStandardMollifier` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:82-83`):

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
| `{c : ℝ}` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Cell constant $c = \overline{H}(0)$, uniquely forced by `(hu_cont, hu_per, hu)` without invoking `effectiveHamiltonian`. |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Cell solution $u$ lifted to $\mathbb{R}^n$ (`chapter-weakkam.tex`, line 1154). |
| `(hu_cont : Continuous u)` | `source` | Continuity of $u$ (coercivity of `hamOfTonelli L` makes every continuous periodic cell solution globally Lipschitz). |
| `(hu_per : IsPeriodic u)` | `source` | $\mathbb{Z}^n$-periodicity encoding $u$ on $\mathbb{T}^n$. |
| `(hu : IsCellSolution (hamOfTonelli L) 0 c u)` | `source` | Static viscosity solution of $H(x, Du) = c$ on $\mathbb{R}^n$ (`eq: cell 0`, line 908). |
| `{ρ : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Standard mollifier $\rho$ (`chapter-weakkam.tex`, line 1179; `appendix-HJ-notions.tex`, line 146). |
| `hρ` conjunct 1 (`ContDiff ℝ ∞ ρ`) | `source` | $\rho \in C^\infty(\mathbb{R}^n)$ (`appendix-HJ-notions.tex`, line 148). |
| `hρ` conjunct 2 (`∀ x, 0 ≤ ρ x`) | `source` | Nonnegativity $\rho \ge 0$ (`appendix-HJ-notions.tex`, line 148). |
| `hρ` conjunct 3 (`tsupport ρ ⊆ Metric.ball 0 1`) | `source` | Compact support inside $B(0, 1)$ (`appendix-HJ-notions.tex`, line 148; `docs/SPEC_CHANGES.md`, 13 December 2026). |
| `hρ` conjunct 4 (`∫ x, ρ x = 1`) | `source` | Unit total integral $\int_{\mathbb{R}^n} \rho = 1$ (`appendix-HJ-notions.tex`, line 148). |

## Constants and witness dependencies

- In `∃ C : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ w, IsRegularizedCauchySolution (hamOfTonelli L) ε (mollify ρ (ε ^ 4) u) w → ∀ x, ∀ t ∈ Set.Ioc 0 1, ε * |derivWithin (fun s => w (x, s)) (Set.Ioc 0 1) t| + ‖gradient (fun y => w (y, t)) x‖ ≤ C`, the constant `C` is quantified outside `ε ∈ (0, 1)`, `w`, `x`, and `t ∈ (0, 1]`, so `C` depends only on `n`, `θ`, `L` (including `hΦ`), `c`, `u`, and `ρ`, and is independent of `ε ∈ (0, 1)`, matching Tran's uniformity in $\varepsilon$ restricted to $\varepsilon \in (0, 1)$ per owner decision 8 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, lines 608–609, 890).

## Soundness check (statement truth under `IsPeriodicTonelli L θ` and `IsCoercivePhi`)

1. For $n = 0$, $\mathbb{R}^0 = \{0\}$, `IsCoercivePhi (hamOfTonelli L)` holds vacuously (take `R = 1`, since `‖p‖ = 0 < 1`), `mollify ρ (ε^4) u 0 = u 0`, and `IsCellSolution` forces $H(0, 0) = c$, so the unique solution is $w(0, t) = u(0) - \varepsilon^{-1} c t$, giving $\varepsilon \lvert w_t \rvert + \lVert Dw \rVert = \lvert c \rvert$.
2. For $n \ge 1$, `hasFDerivAt_hamOfTonelli` (`lean/PDEBase/Control/MinimizerRegularity.lean:371`) guarantees that `Function.uncurry (hamOfTonelli L) = hamF (hamOfTonelli L)` is genuinely Fréchet differentiable everywhere, so `fderiv ℝ (hamF (hamOfTonelli L)) (x, p) (p, 0)` equals $D_x H(x, p) \cdot p$ with no junk value. Comparison with $u^{\varepsilon^4}(x) \pm C_1 t / \varepsilon$ (using $\lVert Du^{\varepsilon^4} \rVert_\infty \le L_u$ and $\varepsilon^4 \lVert D^2 u^{\varepsilon^4} \rVert_\infty \le C_\rho L_u$, where $u$ is $L_u$-Lipschitz by coercivity of $H = \mathrm{hamOfTonelli}\ L$) plus time-translation invariance of `eq:C1` yields the uniform time-derivative bound $\varepsilon \lvert w_t(x, t) \rvert \le C_1$ for all $\varepsilon > 0$ (`chapter-weakkam.tex`, lines 1225–1239).
3. For the spatial gradient bound ($n \ge 1$): for $\varepsilon < n^{-1}$, Tran's Bernstein inequality (`chapter-weakkam.tex`, lines 1240–1258) ends with $\Phi(x_0, Dw(x_0, t_0)) \le C$ at an interior maximum, which with `hΦ : IsCoercivePhi (hamOfTonelli L)` directly closes to yield $\lVert Dw \rVert_\infty \le C_2$ uniformly in $\varepsilon \in (0, n^{-1})$; for $\varepsilon \in [n^{-1}, 1)$, the quadratic bounds $\frac{\theta}{4}\lVert p \rVert^2 - C_0 \le H(x, p) \le \theta^{-1}\lVert p \rVert^2 + C_0$ from `IsPeriodicTonelli L θ` together with uniform parabolic/elliptic blow-up bounds (or `hΦ`) control $\lVert Dw \rVert_\infty$ uniformly on $[n^{-1}, 1)$.

## Comparison checks

- **Source against note:** Faithful. Owner decisions 2 (`c` via `IsCellSolution`) and 8 (`ε ∈ Ioo 0 1`), the 15 December 2026 owner decision (`docs/SPEC_CHANGES.md`), and resolved finding `TRAN-BERNSTEIN-PHI-COERCIVE` are explicitly documented in `## Statement` and `## Fidelity` items 2–3.
- **Note against Lean:** Exact match between `## Statement` and `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:145-157`, including `derivWithin` on `Set.Ioc 0 1` (which is the true derivative on `(0, 1)` and left derivative at `t = 1`).
- **Vacuity and junk values:** Non-vacuous: `Regularized-Cauchy-Existence` (`existsUnique_regularizedCauchySolution`) guarantees existence of `w`; for mechanical Lagrangians $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V \in C^2(\mathbb{T}^n)$ (hence $\theta = 1$), $\Phi(x, p) = \frac12(\frac12\lvert p\rvert^2 + V(x))^2 + DV(x)\cdot p \ge \frac1{32}\lvert p\rvert^4 - \max\lvert DV\rvert\lvert p\rvert \to +\infty$ uniformly in $x$, and for $V = 0$ ($L(x, v) = \frac12\lvert v\rvert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$), $c = 0$, $u = 0$, $w = 0$ gives `C = 0`. No `fderiv` junk value occurs (`hasFDerivAt_hamOfTonelli`); classical regularity in `IsRegularizedCauchySolution` ensures `derivWithin` on `Ioc 0 1` and `gradient` are genuine derivatives with no junk values, and $\varepsilon^4 > 0$ makes `mollify` a genuine integral.
- **Readability and weak targets:** Clear, faithful statement of Lemma 7.25 restricted to $\varepsilon \in (0, 1)$ per owner decision 8.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.regularizedCauchy_gradient_bound` is listed in `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1565 notes, 0 problems` with zero mechanical warnings on `Regularized-Cauchy-Gradient-Bound`.
