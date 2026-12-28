# Fidelity audit: `Aubry-Calibrated-Line`

Rechecked on 13 December 2026 against fingerprint `d10d45b21036c740c752f4a6e6ccb23eb1dee14338bed4f3c146ec185ee1fc5e`: the note prose and challenge signature (`Challenges/PDEBase/Control/AubryLagrangian.lean:114–128`) are unchanged since `c4baf99f`. The fingerprint refreshed because the dependency `PDEBase.Control.IsCalibratedOn` was strengthened in commit `de41855ec` to include `Set.Icc a b ⊆ I` and `AbsolutelyContinuousOnInterval γ a b`; in the conclusion here `I = Set.univ` and `ContDiff ℝ 1 γ` already implies `AbsolutelyContinuousOnInterval γ a b` for all `a ≤ b`, so the conclusion remains true and faithful to Remark 7.47. `mfg.py coherence` reports `coherence: 1517 notes, 0 problems` with zero mechanical warnings. Every binder row and verdict remains PASS.

- **Note:** `vault/PDEBase/Control/Aubry-Calibrated-Line.md`
- **Lean declaration:** `PDEBase.Control.exists_calibrated_line_aubry`
- **Challenge module:** `Challenges/PDEBase/Control/AubryLagrangian.lean` (lines 114–128)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Remark 7.47 (`remark:two-sided min`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 2069–2097), with display `eq: diff in Aubry 3` from Proposition 7.46 (`chapter-weakkam.tex`, lines 2057–2060), standing Tonelli assumption `eq: L weak KAM` (lines 24–30), and owner decisions 1, 2, and 6 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884, 888).
- **Fingerprint:** `d10d45b21036c740c752f4a6e6ccb23eb1dee14338bed4f3c146ec185ee1fc5e`

## Source statement

Under Chapter 7's standing Tonelli assumption `eq: L weak KAM` ($L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$), Remark 7.47 (`chapter-weakkam.tex`, lines 2069–2097) states that for each $y \in \mathcal{A}$:
1. There is a two-sided minimizer (calibrated curve on $\mathbb{R}$) $\gamma : \mathbb{R} \to \mathbb{T}^n$ with $\gamma(0) = y$ satisfying `eq: diff in Aubry 3`:
   $$S(\gamma(t), y) = -S(y, \gamma(t)) = \int_0^t \bigl(L(\gamma(s), \gamma'(s)) + \overline{H}(0)\bigr)\,ds \qquad (t \in \mathbb{R}).$$
2. For every subsolution $u \in \mathrm{Lip}(\mathbb{T}^n)$ of $H(x, Du) = \overline{H}(0)$ in $\mathbb{T}^n$, $\gamma$ is calibrated by $u$ on $\mathbb{R}$ ($u(\gamma(t)) - u(y) = \int_0^t (L(\gamma, \gamma') + \overline{H}(0))\,ds$ for every $t \in \mathbb{R}$), $u$ is differentiable at $y$, and
   $$Du(y) = DS(y, y) = D_v L(\gamma(0), \gamma'(0)).$$

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `{θ : ℝ}` | `standing` | Uniform convexity/boundedness constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex`, lines 24–30). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Lagrangian $L(y, v)$ corresponding to $H$ (`chapter-weakkam.tex`, lines 18–30). |
| `hL.theta_pos : 0 < θ` | `standing` | $\theta > 0$ (`chapter-weakkam.tex`, line 27). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | $\mathbb{Z}^n$-periodicity expressing $L$ on $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex`, line 27). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex`, line 27). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | Uniform strong convexity $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex`, line 28). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | Uniform Hessian upper bound $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex`, line 28). |
| `{c : ℝ}` | `source` | Critical level $\overline{H}(0)$. |
| `hc : IsCellConstant (hamOfTonelli L) 0 c` (`∃ v, Continuous v ∧ IsPeriodic v ∧ IsCellSolution (hamOfTonelli L) 0 c v`) | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Uniquely pins $c = \overline{H}(0)$ without naming `effectiveHamiltonian` in a challenge; `hamOfTonelli L` is the Legendre transform of $L$ matching $H$ in `eq: H weak KAM`. |
| `{y : EuclideanSpace ℝ (Fin n)}` | `source` | Base point $y \in \mathbb{T}^n$ lifted to $\mathbb{R}^n$ (`chapter-weakkam.tex`, line 2070). |
| `hy : y ∈ projectedAubrySet (hamOfTonelli L) c` | `source` | $y \in \mathcal{A}$ (`chapter-weakkam.tex`, line 2070). |

## Conclusion audit

- **Quantifier order:** `∃ γ : ℝ → EuclideanSpace ℝ (Fin n)` appears BEFORE `∀ t : ℝ` and `∀ u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c`, so a single curve $\gamma$ works simultaneously for all times $t \in \mathbb{R}$ and all Lipschitz periodic subsolutions $u$, matching Remark 7.47.
- **Regularity and initial value:** `ContDiff ℝ 1 γ ∧ γ 0 = y` (`γ ∈ C¹(ℝ, ℝⁿ)` with `γ(0) = y`). Because `γ` is globally $C^1$, `deriv γ` is continuous everywhere and `derivWithin γ Set.univ = deriv γ`, so no almost-everywhere ambiguity or endpoint-derivative junk arises.
- **Action identities for all `t : ℝ`:**
  - `S(γ t, y) = ∫ s in 0..t, (L (γ s) (deriv γ s) + c)` and `S(y, γ t) = -∫ s in 0..t, (L (γ s) (deriv γ s) + c)`.
  - Since Mathlib's `intervalIntegral` satisfies `∫ s in 0..t, f s = -∫ s in t..0, f s` for $t < 0$, this encodes `eq: diff in Aubry 3` faithfully for both $t \ge 0$ and $t < 0$.
- **Subsolution calibration and gradients:** for every $u \in \mathrm{periodicLipschitzSubsolutions}\ (\mathrm{hamOfTonelli}\ L)\ c$:
  - `IsCalibratedOn L c u γ Set.univ` (`u(γ b) - u(γ a) = ∫ s in a..b, (L(γ s, deriv γ s) + c)` with explicit `IntervalIntegrable` check),
  - `DifferentiableAt ℝ u y`,
  - `gradient u y = DvL L y (deriv γ 0)` (note $\gamma(0) = y$),
  - `gradient u y = gradient (fun x => periodicMetricSubsolution (hamOfTonelli L) c x y) y`.
  Exact match to lines 2088–2095 of `chapter-weakkam.tex`.

No existential numerical constants appear in the conclusion.

## Mathematical truth, edge cases, and vacuity

- **Mathematical truth (`C¹` regularity at `t = 0` and subsolution differentiability):**
  - Gluing the backward minimizer $\gamma|_{(-\infty, 0]}$ and forward minimizer $\gamma|_{[0, \infty)}$ obtained from $y \in \mathcal{A}$ satisfies $S(y, \gamma(-1)) + S(\gamma(1), y) = \int_{-1}^1 (L(\gamma, \gamma') + c) \ge S(\gamma(1), \gamma(-1))$, while the triangle inequality gives equality; hence $\gamma|_{[-1, 1]}$ is an action minimizer between $\gamma(-1)$ and $\gamma(1)$ passing through $y$, so by Tonelli $C^2$ minimizer regularity, $\gamma$ is $C^2$ (in particular $C^1$) everywhere including at $t = 0$.
  - For every subsolution $u \in \mathrm{periodicLipschitzSubsolutions}\ (H, c)$, combining `u(y) - u(γ t) ≤ S(y, γ t)` and `u(γ t) - u(y) ≤ S(γ t, y)` with `eq: diff in Aubry 3` forces $u(\gamma(t)) - u(y) = \int_0^t (L(\gamma, \gamma') + c)$ for all $t \in \mathbb{R}$, so $\gamma$ calibrates $u$ on $\mathbb{R}$. Because Remark 7.47's proof cites Theorem 7.6 for solutions when $u$ is only a subsolution, the proof uses the subsolution calibration differentiability lemma (`differentiableAt_of_isCalibratedOn`, owner decision 6 in `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 888), giving $Du(y) = D_v L(y, \gamma'(0)) = D_x S(y, y)$.
- **Edge cases ($n = 0$):** $\mathbb{R}^0 = \{0\}$, `y = 0`, `c = -L 0 0`, $\gamma \equiv 0$ is $C^1$ with $L(0, 0) + c = 0$, and all gradients vanish identically.
- **Non-vacuity:** Witnessed by $L(x, v) = \|v\|^2/2$ ($\theta = 1$, $c = 0$, $\gamma \equiv y$), and non-trivially in $n = 1$ by $L(x, v) = \frac{1}{2}(v - 1)^2 + f'(x) v$ with $f(x) = \sin(2\pi x)$ ($\theta = 1$, $c = 0$, $S(x, y) = f(x) - f(y)$, $\gamma(t) = y + t$).
- **Note consistency:** `vault/PDEBase/Control/Aubry-Calibrated-Line.md` prose, metadata, and `## Fidelity` (including documenting Remark 7.47's invocation of Theorem 7.6 on subsolutions) accurately match the Lean signature and source (minor non-blocking line offset: `## Fidelity` line 38 cites `eq: diff in Aubry 3` at lines `2052–2055`, which sits at lines `2058–2060`).

Verdict: PASS
