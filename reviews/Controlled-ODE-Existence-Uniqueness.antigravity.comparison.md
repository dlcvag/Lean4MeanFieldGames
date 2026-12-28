# Audit comparison: `Controlled-ODE-Existence-Uniqueness`

Verdict: PASS

## Source reconstruction (premises first)

From Hung Vinh Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Chapter 2, §2.1 ("The infinite horizon problem", `chapter2-HJ.tex`, lines 43–79; ODE `\eqref{Lec13ODE}`, integral solution at line 71, and Lemma 2.2(a) `Lipschitz property of the trajectory` at lines 76–79):

- **Standing setting and premises:**
  - Spatial dimension $n \in \mathbb{N}$ (domain $\mathbb{R}^n$).
  - Control set $V$: a compact metric space (line 53), implicitly equipped with its Borel $\sigma$-algebra for measurable controls.
  - Vector field $b : \mathbb{R}^n \times V \to \mathbb{R}^n$ such that, for some $C > 0$:
    1. $b \in C(\mathbb{R}^n \times V)$ (jointly continuous, line 57);
    2. $|b(x, v)| \le C$ for all $(x, v) \in \mathbb{R}^n \times V$ (line 58);
    3. $|b(x_1, v) - b(x_2, v)| \le C |x_1 - x_2|$ for all $x_1, x_2 \in \mathbb{R}^n$ and $v \in V$ (line 59).
  - Control $v : [0, \infty) \to V$: a measurable map (line 63).
  - Initial point $x \in \mathbb{R}^n$ (line 48).
- **Conclusion:**
  - The controlled ODE `\eqref{Lec13ODE}` has a unique solution $y = y_{x, v(\cdot)} : [0, \infty) \to \mathbb{R}^n$ in the integral sense
    $$y(t) = x + \int_0^t b(y(s), v(s))\, ds \qquad \text{for all } t \ge 0$$
    (lines 66–72).
  - By Lemma 2.2(a) (line 79), $|y(t) - y(s)| \le C |t - s|$ for all $t, s \ge 0$.

## Binder table

Both declarations (`PDEBase.Control.controlledODE_exists` and `PDEBase.Control.controlledODE_exists_unique_lipschitz` in `Challenges/PDEBase/Control/ControlledODEExistence.lean:39-65` and `lean/PDEBase/Control/ControlledODEExistence.lean:129-135,224-234`) share the same binders:

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | `source` | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran §2.1 (`chapter2-HJ.tex`, lines 54–62). |
| `{V : Type*}` | `source` | Control set $V$ (line 53). |
| `[MetricSpace V]` | `source` | Metric space structure on $V$ (line 53). |
| `[CompactSpace V]` | `source` | Compactness of the control set $V$ (line 53). |
| `[MeasurableSpace V]` | `typing` | Measurable-space structure needed in Lean to express measurability of $v : \mathbb{R} \to V$. |
| `[BorelSpace V]` | `standing` | Standard Borel $\sigma$-algebra on the compact metric space $V$ for measurable controls (line 63). |
| `{b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}` | `source` | Controlled vector field $b : \mathbb{R}^n \times V \to \mathbb{R}^n$ (line 54). |
| `{C : ℝ}` | `source` | Common uniform bound and spatial Lipschitz constant $C$ for $b$ (lines 58–62; relaxes $C > 0$ to $C \in \mathbb{R}$, where $C \ge 0$ is forced whenever $v$ exists and $C = 0$ adds the valid case $b \equiv 0$). |
| `{v : ℝ → V}` | `source` | Control $v$ (line 63; extended from $[0, \infty)$ to $\mathbb{R}$, with only values on $[0, \infty)$ entering the integral equation). |
| `(hb_cont : Continuous (Function.uncurry b))` | `source` | Joint continuity $b \in C(\mathbb{R}^n \times V)$ (line 57). |
| `(hb_bound : ∀ z a, ‖b z a‖ ≤ C)` | `source` | Uniform bound $|b(z, a)| \le C$ on $\mathbb{R}^n \times V$ (line 58). |
| `(hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)` | `source` | Uniform spatial Lipschitz bound $|b(z_1, a) - b(z_2, a)| \le C |z_1 - z_2|$ (line 59). |
| `(hv : Measurable v)` | `source` | Measurability of the control $v$ (line 63; any measurable control on $[0, \infty)$ extends to a measurable map on $\mathbb{R}$ via $t \mapsto v(\max(t, 0))$ without affecting integrals on $[0, t]$). |
| `(x : EuclideanSpace ℝ (Fin n))` | `source` | Initial point $x \in \mathbb{R}^n$ of `\eqref{Lec13ODE}` (line 48). |

## Fidelity, constants, and sanity checks

- **Source vs. note and note vs. Lean/challenge:**
  - `Challenges/PDEBase/Control/ControlledODEExistence.lean` and `lean/PDEBase/Control/ControlledODEExistence.lean` declare `controlledODE_exists` and `controlledODE_exists_unique_lipschitz` with identical signatures, matching the prose Statement of `vault/PDEBase/Control/Controlled-ODE-Existence-Uniqueness.md` (item 1 in `controlledODE_exists`; items 1–3 in `controlledODE_exists_unique_lipschitz`).
  - Taking $v : \mathbb{R} \to V$ instead of $[0, \infty) \to V$ is equivalent, since only $\tau \in [0, t]$ ($t \ge 0$) appears in the integral equation and any measurable control on $[0, \infty)$ extends measurably to $\mathbb{R}$ by clamping $\max(\cdot, 0)$.
  - Restricting competing solutions $z$ in the uniqueness clause to `ContinuousOn z (Set.Ici 0)` excludes no genuine solution, because any curve satisfying the integral equation with $|b| \le C$ and integrable right-hand side is automatically $C$-Lipschitz, hence continuous, on $[0, \infty)$. Uniqueness is asserted on $[0, \infty)$ (`∀ t, 0 ≤ t → z t = y t`), matching the domain of `\eqref{Lec13ODE}`.
  - The standard Borel measurability hypothesis `Measurable v` matches the project's convention in `PDEBase.Spec.Control.DiscountedValue` (`Discounted-Value-Function` and `Controlled-Trajectory`); note also that any Lebesgue-measurable control into the compact (hence second-countable) metric space $V$ agrees a.e. with a Borel-measurable control, giving the identical integral equation.
- **Constants and witnesses:**
  - The existentially quantified curve `y : ℝ → EuclideanSpace ℝ (Fin n)` depends on the problem data `b, v, x` and is uniquely determined on `[0, ∞)` by item 3 of `controlledODE_exists_unique_lipschitz`.
  - The time-Lipschitz constant in item 2 is the same input constant `C`, matching Tran Lemma 2.2(a) verbatim with no hidden dependence or extra factor.
- **Vacuity and junk values:**
  - Satisfiable, e.g. `V = Unit`, `b = 0`, `C = 0`, `v = fun _ => ()`, `x = 0`, with `y = 0`.
  - No junk integrals: since `V` is a compact metric space with its Borel $\sigma$-algebra (hence second-countable), `Function.uncurry b` is continuous and bounded by `C`, `v` is measurable, and `y` (and any competitor `z`) is continuous on `[0, ∞)`, the integrand `τ ↦ b (y τ) (v τ)` is genuinely `IntervalIntegrable` on `[0, t]` for every `t ≥ 0` (`intervalIntegrable_controlled_rhs`). No division, infimum, supremum, or unguarded derivative appears.
  - For `C < 0`, `0 ≤ ‖b 0 (v 0)‖ ≤ C` is unsatisfiable (and `v 0 : V` also rules out empty `V`), matching the note's Fidelity remark.
- **Mechanical warnings:** `python3 tools/mfg.py coherence` reported `coherence: 1129 notes, 0 problems` and no warnings for `Controlled-ODE-Existence-Uniqueness`.
