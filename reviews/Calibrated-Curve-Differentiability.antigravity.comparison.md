# Fidelity audit: `Calibrated-Curve-Differentiability`

Rechecked on 13 December 2026 against fingerprint `0db61883719b8f5cd65554accf99a2e803b8c788d22d70b6898ad0796f44a45f` (replacing the earlier FAIL at `f751d685`). Commit `de41855ec` resolved both prior defects: `vault/PDEBase/Control/Calibrated-Curve-Differentiability.md` now carries the `project-lemma` tag in its YAML front matter and states plainly in `## Fidelity` item 1 that Tran prints no such statement (`plan.md` section 7, line 547), removes the false claim that calibrated curves exist only at $c = \overline{H}(0)$ (giving a concrete finite-interval example at $c = \frac{1}{2}$), explains that periodicity of $u$ is retained for torus call sites, and reflects the strengthened `IsCalibratedOn` definition (`docs/SPEC_CHANGES.md`, 13 December 2026).

Verdict: PASS

- **Note:** `vault/PDEBase/Control/Calibrated-Curve-Differentiability.md`
- **Challenge declaration:** `PDEBase.Control.differentiableAt_of_isCalibratedOn` (`Challenges/PDEBase/Control/AubryLagrangian.lean:45-53`, config `Challenges/PDEBase/Control/AubryLagrangian.json`)
- **Source checked:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), Theorem 7.6 (`thm: v is differentiable along backward char`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 226–234; proof lines 236–280) and Remark 7.47 (`chapter-weakkam.tex`, lines 2069–2097), with `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decision 6, lines 355–375, 888) and `plan.md` section 7 (line 547)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `0db61883719b8f5cd65554accf99a2e803b8c788d22d70b6898ad0796f44a45f`

## Source comparison (premises first)

Tran (2021) prints Theorem 7.6 (`chapter-weakkam.tex`, lines 226–234) under `eq: H weak KAM` / `eq: L weak KAM` for a solution $v \in \mathrm{Lip}(\mathbb{T}^n)$ of the cell problem $H(x, Dv) = \overline{H}(0)$ and a $C^1$ backward characteristic $\xi : (-\infty, 0] \to \mathbb{T}^n$ calibrated by $v$ for $L + \overline{H}(0)$. Remark 7.47 (`chapter-weakkam.tex`, lines 2087–2097) applies Theorem 7.6 to subsolutions $u \in \mathrm{Lip}(\mathbb{T}^n)$ calibrated on all of $\mathbb{R}$ at level $\overline{H}(0)$. Tran prints no general lemma for an arbitrary subsolution $u$ at an arbitrary real level $c \in \mathbb{R}$ along a curve calibrated on a finite interval $[a, b]$. This note is therefore a **project lemma** with no printed source in Tran, tagged `project-lemma` in front matter and authorized under `plan.md` section 7 (line 547) and owner decision 6 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, line 888).

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.Control.differentiableAt_of_isCalibratedOn` (`Challenges/PDEBase/Control/AubryLagrangian.lean:45-53`), including every field of `IsPeriodicTonelli` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`) and every conjunct of `periodicLipschitzSubsolutions` (`lean/PDEBase/Spec/HamiltonJacobi/AubrySet.lean:43`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, lines 359–363 and 888)` | Dimension $n \ge 0$ of $\mathbb{R}^n$ (project lemma). |
| `{θ : ℝ}` | `standing` | Uniform convexity/boundedness constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex`, lines 24–30). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Lagrangian $L(y, v)$ corresponding to $H$ (`chapter-weakkam.tex`, lines 18–30). |
| `hL.theta_pos : 0 < θ` | `standing` | $\theta > 0$ (`chapter-weakkam.tex`, line 27). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | $\mathbb{Z}^n$-periodicity of $L$ (`chapter-weakkam.tex`, line 27). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex`, line 27). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex`, line 28). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex`, line 28). |
| `{c : ℝ}` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, lines 359–363 and 888)` | Arbitrary real level $c \in \mathbb{R}$, not pinned to $\overline{H}(0)$ (project lemma). |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, lines 359–363 and 888)` | Subsolution $u$ on $\mathbb{R}^n$ (project lemma). |
| `hu` conjunct 1 (`∃ K : NNReal, LipschitzWith K u`) | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, lines 360 and 888)` | $u$ is Lipschitz on $\mathbb{R}^n$ (project lemma). |
| `hu` conjunct 2 (`IsPeriodic u`) | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, lines 360 and 888)` | $\mathbb{Z}^n$-periodicity of $u$, kept for torus call sites (project lemma). |
| `hu` conjunct 3 (`IsStaticViscositySubsolution Set.univ (fun x _ p => hamOfTonelli L x p - c) u`) | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, lines 360 and 888)` | $u$ is a static viscosity subsolution of $H(x, Du) \le c$ on $\mathbb{R}^n$ (project lemma). |
| `{γ : ℝ → EuclideanSpace ℝ (Fin n)}` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, lines 360–361 and 888)` | Curve $\gamma$ on $\mathbb{R}^n$ (project lemma). |
| `{a b t : ℝ}` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, lines 360–362 and 888)` | Interval endpoints $a, b$ and interior time $t$ (project lemma). |
| `hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, lines 361 and 888)` | $\gamma$ is $C^1$ on $[a, b]$ (project lemma). |
| `hcal : IsCalibratedOn L c u γ (Set.Icc a b)` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, lines 361 and 888)` | Calibration identity on $[a, b]$ for $L + c$ (project lemma). |
| `ht : t ∈ Set.Ioo a b` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, lines 362 and 888)` | Interior point $a < t < b$ (project lemma). |

## Constants and witness dependencies

- No existential constants or witnesses appear in the conclusion `DifferentiableAt ℝ u (γ t) ∧ gradient u (γ t) = DvL L (γ t) (deriv γ t)`.

## Proof sketch (project lemma check)

1. For $n = 0$, `EuclideanSpace ℝ (Fin 0)` is a subsingleton (zero-dimensional space), so both `DifferentiableAt` and equality of `gradient` and `DvL` hold trivially. Assume $n \ge 1$.
2. Because $u$ is Lipschitz on $\mathbb{R}^n$ and a viscosity subsolution of $H(x, Du) \le c$ where $H = \mathrm{hamOfTonelli}\ L$ is convex in $p$, mollification and Legendre duality (Tran Lemma 6.14's subsolution inequality) imply that every absolutely continuous curve $\eta : [s_1, s_2] \to \mathbb{R}^n$ satisfies $u(\eta(s_2)) - u(\eta(s_1)) \le \int_{s_1}^{s_2} (L(\eta(s), \eta'(s)) + c)\,ds$.
3. Since `t ∈ Set.Ioo a b`, $[a, b]$ is nondegenerate ($a < t < b$). By `hcal`, equality holds along $\gamma$ on $[a, b]$, so $\gamma$ minimizes the action $\int_a^b L(\eta, \eta')\,ds$ among absolutely continuous curves connecting $\gamma(a)$ to $\gamma(b)$. Under `IsPeriodicTonelli L θ`, any action minimizer on $[a, b]$ is $C^2$ on $[a, b]$ and satisfies the Euler–Lagrange equation (`D_x L(γ(s), γ'(s)) = d/ds (D_v L(γ(s), γ'(s)))`). Moreover `t ∈ Set.Ioo a b` is interior to $[a, b]$, so `deriv γ t` equals the ordinary $C^1$ velocity $\gamma'(t)$ (never a one-sided/extension junk value).
4. Following Tran's proof of Theorem 7.6 (`chapter-weakkam.tex`, lines 236–280), define $\phi(x) = u(\gamma(a)) + \int_a^t (L(\eta_x, \eta_x') + c)\,ds$ using the linear endpoint deformation $\eta_x(s) = \gamma(s) + \frac{s - a}{t - a}(x - \gamma(t))$ on $[a, t]$, and define $\psi(x) = u(\gamma(b)) - \int_t^b (L(\zeta_x, \zeta_x') + c)\,ds$ using $\zeta_x(s) = \gamma(s) + \frac{b - s}{b - t}(x - \gamma(t))$ on $[t, b]$.
5. By the subsolution action inequality, $\psi(x) \le u(x) \le \phi(x)$ for all $x \in \mathbb{R}^n$, with equality at $x = \gamma(t)$ by `hcal`. Differentiation under the integral sign combined with integration by parts using the Euler–Lagrange equation gives $\phi, \psi \in C^1$ near $\gamma(t)$ with $D\phi(\gamma(t)) = D\psi(\gamma(t)) = D_v L(\gamma(t), \gamma'(t))$. Squeezing $u$ between two differentiable barriers touching at $\gamma(t)$ with equal gradients yields `DifferentiableAt ℝ u (γ t)` and `gradient u (γ t) = DvL L (γ t) (deriv γ t)`.

## Comparison checks

- **Project-lemma compliance (`plan.md` section 7, line 547):** Passed. The front matter carries `project-lemma` in `tags`, `## Fidelity` item 1 plainly states "This is a project lemma: the book prints no such statement", item 2 correctly explains both the finite-interval $c > \overline{H}(0)$ example ($c = \frac{1}{2}$, $u(x) = \operatorname{dist}(x, \mathbb{Z})$, $\gamma(s) = \frac{1}{8} + s$ on $[0, \frac{1}{8}]$) and the retention of periodicity of $u$ for torus applications, and `IsCalibratedOn` now enforces $[a, b] \subseteq I$ and absolute continuity (`docs/SPEC_CHANGES.md`, 13 December 2026).
- **Note against Lean:** Exact match between `## Statement` and `Challenges/PDEBase/Control/AubryLagrangian.lean:45-53`.
- **Vacuity and junk values:** Non-vacuous ($L(x, v) = \frac{1}{2} \lVert v \rVert^2$, $c = 0$, $u = 0$, $\gamma$ constant). Because `hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)`, `hcal : IsCalibratedOn L c u γ (Set.Icc a b)` (requiring `AbsolutelyContinuousOnInterval` and `IntervalIntegrable`), and `ht : t ∈ Set.Ioo a b`, neither `deriv γ t` nor the action integral can fall back to Lean junk values.
- **Readability and weak targets:** Clear statement cleanly factoring the shared local differentiability lemma across Theorem 7.6, Theorems 7.12/7.13/7.21, Proposition 7.46, and Remark 7.47 (owner decision 6).
- **Challenge configuration:** `PDEBase.Control.differentiableAt_of_isCalibratedOn` is listed in `Challenges/PDEBase/Control/AubryLagrangian.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1517 notes, 0 problems` with zero mechanical warnings on `Calibrated-Curve-Differentiability`.
