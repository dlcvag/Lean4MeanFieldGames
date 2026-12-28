# Audit comparison: `Marcinkiewicz-Interpolation-Theorem`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** Gerald B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed. (1999), Chapter 6, §6.5, Theorem 6.28 (*The Marcinkiewicz Interpolation Theorem*, printed p. 203), with definitions of sublinear, strong type, and weak type on p. 202 and the two explicit constants in the proof on pp. 203–205.
- **Premises in source:**
  - Two arbitrary measure spaces $(X, \mathcal{M}, \mu)$ and $(Y, \mathcal{N}, \nu)$ (no $\sigma$-finiteness assumed).
  - Scalar-valued functions ($\mathbb{C}$ or $\mathbb{R}$, standing in Folland Ch. 6).
  - Exponents $p_0, p_1, q_0, q_1 \in [1, \infty]$ with $p_0 \le q_0$, $p_1 \le q_1$, and $q_0 \neq q_1$.
  - Weak-type constants $C_0, C_1 > 0$.
  - Interpolation parameter $0 < t < 1$, with $p, q \in [1, \infty]$ given by $1/p = (1 - t)/p_0 + t/p_1$ and $1/q = (1 - t)/q_0 + t/q_1$.
  - A map $T$ from $L^{p_0}(\mu) + L^{p_1}(\mu)$ to measurable functions on $Y$ that is sublinear ($|T(f + g)| \le |Tf| + |Tg|$ and $|T(cf)| = c|Tf|$ for $c > 0$) and of weak types $(p_0, q_0)$ and $(p_1, q_1)$ with constants $C_0, C_1$ (where weak type $(p_j, \infty)$ means strong type $(p_j, \infty)$).
- **Conclusions in source:**
  - There exists $B_p$ depending only on $p_0, p_1, q_0, q_1, C_0, C_1$, and $p$ (or $t$ when $p_0 = p_1$) such that $\|Tf\|_{L^q(\nu)} \le B_p \|f\|_{L^p(\mu)}$ for all $f \in L^p(\mu)$, and as $p \to p_j$ ($j = 0, 1$), $B_p |p - p_j|$ remains bounded if $p_j < \infty$, and $B_p$ remains bounded if $p_j = \infty$.
  - Explicit constant for $q_0, q_1 < \infty$ (p. 205): $B = 2 \bigl(q \sum_{j=0}^1 C_j^{q_j} (p_j / p)^{q_j / p_j} |q - q_j|^{-1}\bigr)^{1/q}$.
  - Explicit constant for Case I, $p_1 = q_1 = \infty$ and $p_0 \le q_0 < \infty$ (p. 205): $B = 2 \bigl(q C_0^{q_0} C_1^{q - q_0} (p_0 / p)^{q_0 / p_0} (q - q_0)^{-1}\bigr)^{1/q}$ (without needing positive homogeneity).

## Binder table

Target declarations in `Challenges.AnalysisBase.Lp.MarcinkiewiczFull`:
1. `AnalysisBase.Lp.marcinkiewicz_interpolation_theorem`
2. `AnalysisBase.Lp.marcinkiewicz_interpolation_bound`
3. `AnalysisBase.Lp.marcinkiewicz_interpolation_bound_top`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{p₀ p₁ q₀ q₁ : ℝ≥0∞}` (or `{p₀ q₀ : ℝ≥0∞}` in target 3) | `source` | Endpoint exponents in $[1, \infty]$ in Folland Theorem 6.28 (target 3 substitutes $p_1 = q_1 = \infty$). |
| `(hp₀ : 1 ≤ p₀)`, `(hp₁ : 1 ≤ p₁)` | `source` | $p_0, p_1 \in [1, \infty]$ in Folland Theorem 6.28. |
| `(hpq₀ : p₀ ≤ q₀)`, `(hpq₁ : p₁ ≤ q₁)` | `source` | $p_0 \le q_0$ and $p_1 \le q_1$ in Folland Theorem 6.28 (together with $1 \le p_j$, implies $1 \le q_j$). |
| `(hq₀ : q₀ ≠ ∞)`, `(hq₁ : q₁ ≠ ∞)` (target 2; `hq₀` in target 3) | `source` | Finite-exponent hypotheses for Folland's printed p. 205 constants (finite case and Case I). |
| `(hq₀₁ : q₀ ≠ q₁)` (targets 1, 2) | `source` | $q_0 \neq q_1$ in Folland Theorem 6.28 (automatic in target 3 since $q_0 < \infty = q_1$). |
| `{C₀ C₁ : ℝ≥0}`, `(hC₀ : 0 < C₀)`, `(hC₁ : 0 < C₁)` | `source` | Weak-type constants $C_0, C_1 > 0$ in Folland p. 202–203. |
| `t ∈ Ioo (0 : ℝ) 1` | `source` | Interpolation parameter $0 < t < 1$ in Folland Theorem 6.28. |
| `p q : ℝ≥0∞`, `hp`, `hq` | `source` | Interpolated exponents $1/p = (1-t)/p_0 + t/p_1$ and $1/q = (1-t)/q_0 + t/q_1$ in `ℝ≥0∞` arithmetic. |
| `{𝕜 : Type*}`, `[RCLike 𝕜]` | `standing` | Scalar field $\mathbb{R}$ or $\mathbb{C}$ (standing in Folland Ch. 6). |
| `{X Y : Type*}`, `[MeasurableSpace X]`, `[MeasurableSpace Y]`, `(μ : Measure X)`, `(ν : Measure Y)` | `source` | Arbitrary measure spaces $(X, \mathcal{M}, \mu)$ and $(Y, \mathcal{N}, \nu)$ in Folland Theorem 6.28. |
| `(T : (X → 𝕜) → (Y → 𝕜))` | `typing` | Totalized representation of Folland's operator on $L^{p_0}(\mu) + L^{p_1}(\mu)$; hypotheses are imposed only on $L^{p_0}(\mu) + L^{p_1}(\mu)$. |
| `hT_meas : ∀ ⦃f₀ f₁⦄, MemLp f₀ p₀ μ → MemLp f₁ p₁ μ → AEStronglyMeasurable (T (f₀ + f₁)) ν` | `source` | $T$ maps $L^{p_0}(\mu) + L^{p_1}(\mu)$ to measurable functions on $Y$ (Folland p. 202–203). |
| `hT_add : ∀ ⦃f₀ f₁ g₀ g₁⦄, ... → ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤ ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖` | `source` | First sublinearity axiom (a.e. form, matching Folland's equivalence classes). |
| `hT_smul : ∀ ⦃f₀ f₁⦄, ... → ∀ c : ℝ, 0 < c → ∀ᵐ y ∂ν, ‖T (c • (f₀ + f₁)) y‖ = c * ‖T (f₀ + f₁) y‖` (targets 1, 2) | `source` | Second sublinearity axiom (omitted in target 3, where it is not needed). |
| `hT₀`, `hT₁` (weak-type $(p_j, q_j)$ bounds with constants $C_j$) | `source` | Weak-type $(p_0, q_0)$ and $(p_1, q_1)$ bounds in Folland Theorem 6.28 (using strong type when $q_j = \infty$). |
| `{f : X → 𝕜}`, `(hf : MemLp f p μ)` | `source` | Input function $f \in L^p(\mu)$ in the strong-type $(p, q)$ conclusion. |

## Theorem verdicts (constants and witnesses)

- In `marcinkiewicz_interpolation_theorem`, `∃ B : ℝ → ℝ≥0` is quantified before `t, p, q, 𝕜, X, Y, μ, ν, T, f`, so `B t` depends ONLY on `p₀, p₁, q₀, q₁, C₀, C₁, t`, matching Folland Theorem 6.28 (and using `t` handles $p_0 = p_1$ properly, where `p` is constant while the optimal constant varies with `q`).
- All four endpoint asymptotic bounds as $t \to 0^+$ and $t \to 1^-$ match Folland Theorem 6.28 verbatim (including $p_0 = p_1$, Case I, Case II, and Case III).
- Both explicit constants in `marcinkiewicz_interpolation_bound` and `marcinkiewicz_interpolation_bound_top` were independently re-derived from Folland pp. 203–205 and match Folland's formulas exactly.

## Source vs. note vs. Lean

- **Source against note:** Faithful to Folland Theorem 6.28 and its proof on pp. 203–205 in full generality, with no restrictions.
- **Note against Lean:** All three declarations in `Challenges.AnalysisBase.Lp.MarcinkiewiczFull` match the note's Statement and Fidelity table verbatim.
- **Vacuity and junk values:** Non-vacuous (e.g., identity operator on $X = Y, \mu = \nu$ with $C_j = 1$; off-diagonal rank-one witness on $(0, \infty)$). In `⨆ s : ℝ≥0∞, s * ν {y | s < ‖T g y‖ₑ} ^ (1 / qⱼ.toReal)`, `s = 0` and `s = ∞` both contribute `0` (since `{y | ∞ < ‖T g y‖ₑ} = ∅`), so the supremum equals Folland's `[T g]_{qⱼ}`. Every `toReal` is applied to a finite exponent, and denominators `abs (q.toReal - qⱼ.toReal)` and `q.toReal - q₀.toReal` are strictly positive.

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `Marcinkiewicz-Interpolation-Theorem`.
