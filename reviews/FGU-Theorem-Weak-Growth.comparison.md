# Fidelity Audit: `FGU-Theorem-Weak-Growth`

Rechecked on 27 December 2026; the statement is unchanged (proofs now landed on `main` in `Papers.FerreiraGomesUcer2025.WeakGrowth.Limit`).
Rechecked on 11 December 2026; the statement is unchanged.

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Theorem-Weak-Growth.md`
- **Lean:** `StationaryMFGChallenge.Theorems.InfimalConvolution.thm_main_weak_power_growth_paper`
- **Challenge:** `Challenges.Papers.FerreiraGomesUcer2025.MainTheorems`
- **Source:** Ferreira, Gomes, and Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Theorem `thm:main-weak.power.growth` (line 327), Definition `def:weak` (line 286), Problem `prob.smfg` (line 245), Hypothesis (H1) (`a:regularityH`), Assumptions `onH.monotone` (line 420) and `onH.weakgrowth` (line 477), exponent definitions `eq:gamma` (line 489), and the proof at line 1963.
- **Fingerprint:** `14f52c1dc399e17304e3a104da68500957d744802f9cc01296c3108da9aa87a3`

## Premises first (from the source)

From `FGU-monotone_revised.tex`, prior to reading the note or Lean:

- **Standing setting (`prob.smfg`, Subsection `Notation`):**
  - Dimension $d \in \mathbb{N}$ (standard PDE notation for the $d$-dimensional flat torus $\mathbb{T}^d$).
  - Domain $\mathbb{T}^d$ with unit volume and periodic boundary conditions; Euclidean norm $|\cdot|$ and dot product $\cdot$ on $\mathbb{R}^d$.
  - A Hamiltonian $H \colon \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ with $p$-gradient $D_p H \colon \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}^d$, and a potential $V \colon \mathbb{T}^d \to \mathbb{R}$.
- **Hypotheses of `thm:main-weak.power.growth`:**
  - **Regularity (H1) (`a:regularityH`):** $H$ is measurable on $\mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+$, and for a.e. $x \in \mathbb{T}^d$, $(p, m) \mapsto H(x, p, m)$ and $(p, m) \mapsto D_p H(x, p, m)$ are continuous on $\mathbb{R}^d \times \mathbb{R}^+$.
  - **Monotonicity (`onH.monotone`):** $H$ satisfies (H1), and for a.e. $x \in \mathbb{T}^d$ and all $(p_1, m_1), (p_2, m_2) \in \mathbb{R}^d \times \mathbb{R}^+$,
    $$\big(-H(x, p_1, m_1) + H(x, p_2, m_2)\big)(m_1 - m_2) + \big(m_1 D_p H(x, p_1, m_1) - m_2 D_p H(x, p_2, m_2)\big) \cdot (p_1 - p_2) \ge 0.$$
  - **Weak growth (`onH.weakgrowth`):** $H$ satisfies (H1), and there exist $C > 0$, $\alpha > 1$, $\beta > 0$, and a continuous function $f \colon \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ (uniform in $x$, as required by the proof at line 1963 to obtain $D_p H(x, D\upsilon, \mu) \in L^\infty(\mathbb{T}^d)$ for bounded positive-mass tests, and consistent with the commented alternative at line 482) such that for a.e. $x \in \mathbb{T}^d$ and all $(p, m) \in \mathbb{R}^d \times \mathbb{R}^+$:
    1. $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$,
    2. $|D_p H(x, p, m)| \le f(p, m)$,
    3. $H(x, p, m) \ge \frac{1}{C} |p|^\alpha - C(m^\beta + 1)$.
  - **Exponents (`eq:gamma`):** $\bar\beta = \beta + 1$, $\bar\gamma = \alpha \frac{\beta + 1}{\beta}$, and $\bar\beta' = \frac{\beta + 1}{\beta}$.
  - **Potential:** $V \in L^{\bar\beta'}(\mathbb{T}^d)$.
- **Conclusion of `thm:main-weak.power.growth`:**
  - There exists $(m, u) \in L^{\bar\beta}(\mathbb{T}^d) \times W^{1, \bar\gamma}(\mathbb{T}^d)$ which is a weak solution (`def:weak`): $m \ge 0$ a.e. and for all $(\mu, \upsilon) \in L^\infty(\mathbb{T}^d) \times W^{1, \infty}(\mathbb{T}^d)$ with $\operatorname{ess\,inf} \mu > 0$,
    $$0 \le \int_{\mathbb{T}^d} \Big[ (-\upsilon - H(x, D\upsilon, \mu) + V(x))(\mu - m) + \mu D_p H(x, D\upsilon, \mu) \cdot (D\upsilon - Du) + (\mu - 1)(\upsilon - u) \Big]\,dx.$$

## Table of binders and hypotheses

Every binder of `thm_main_weak_power_growth_paper` and every field of `RegularityH`, `HypothesisMonotone`, and `HypothesisWeakGrowth`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Dimension $d \in \mathbb{N}$ (`prob.smfg`). |
| `[Fact (0 < d)]` | `ruled` | Recorded in `docs/SPEC_CHANGES.md` (11 November 2026: owner's decision adopting the Palomar challenge verbatim with `[Fact (0 < d)]`; matches standard PDE convention $\mathbb{N} = \{1, 2, \dots\}$). |
| `{H : Point d → Point d → ℝ → ℝ}` | `source` | Hamiltonian $H$, totalized in $m$; values at $m \le 0$ are unused. |
| `{DpH : Point d → Point d → ℝ → Point d}` | `source` | Momentum gradient $D_p H$, pinned by `hasFDerivAt_H_p`. |
| `(V : Field d)` | `source` | Potential $V \colon \mathbb{T}^d \to \mathbb{R}$ represented on $\mathbb{R}^d$. |
| `hmon.periodic_H` | `ruled` | `docs/SPEC_CHANGES.md` (11 November 2026: Palomar cube-model representation of $H$ on $\mathbb{T}^d$ as $\mathbb{Z}^d$-periodic in $x$). |
| `hmon.measurable_H` | `ruled` | `docs/SPEC_CHANGES.md` (2 November 2026: owner's decision reading (H1) measurability as Borel measurability first, with Lebesgue deferred to `FGU-LEBESGUE-COROLLARY`). |
| `hmon.continuous_H_pm` | `source` | Assumption (H1) (`a:regularityH`): $(p, m) \mapsto H(x, p, m)$ continuous on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$. |
| `hmon.hasFDerivAt_H_p` | `source` | Assumption (H1) and Notation: $D_p H$ is the Fréchet $p$-gradient of $H$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$. |
| `hmon.continuous_DpH_pm` | `source` | Assumption (H1) (`a:regularityH`): $(p, m) \mapsto D_p H(x, p, m)$ continuous on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$. |
| `hmon.monotone` | `source` | Assumption `onH.monotone` (`hmon`), exact sign and dot product. |
| `hweak.C`, `hweak.α`, `hweak.β` | `source` | Constants $C, \alpha, \beta$ of `onH.weakgrowth`. |
| `hweak.hC : 0 < C`, `hweak.hα : 1 < α`, `hweak.hβ : 0 < β` | `source` | Parameter ranges $C > 0$, $\alpha > 1$, $\beta > 0$ of `onH.weakgrowth`. |
| `hweak.f`, `hweak.hf_continuous` | `source` | Continuous majorant $f \colon \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ in `eq:assH.DpH.upper.weak` (uniform in $x$, matching the proof at line 1963; recorded in `docs/SPEC_CHANGES.md`, 4 November 2026). |
| `hweak.H_zero_momentum_upper` | `source` | Bound `eq:assH.upper.weak`: $H(x, 0, m) \le -m^\beta / C + C$. |
| `hweak.DpH_upper` | `source` | Bound `eq:assH.DpH.upper.weak`: $\|D_p H(x, p, m)\| \le f(p, m)$ (uses sup norm on `Point d`, equivalent to Euclidean norm up to $\sqrt{d}$ by rescaling $f$). |
| `hweak.H_lower` | `source` | Bound `eq:assH.lower.weak` (uses sup norm on `Point d`, equivalent to Euclidean norm up to $\sqrt{d}$ with adjusted $C$). |
| `hV : MemLpPer (ENNReal.ofReal (betaBar' hweak.β)) V` | `source` | $V \in L^{\bar\beta'}(\mathbb{T}^d)$ with $\bar\beta' = (\beta + 1)/\beta$. |
| `hVPer : IsPeriodic V` | `ruled` | `docs/SPEC_CHANGES.md` (11 November 2026: Palomar cube-model representation of $V \colon \mathbb{T}^d \to \mathbb{R}$ as a $\mathbb{Z}^d$-periodic function on $\mathbb{R}^d$). |

No `excess` binders or hypotheses appear.

## Constants and witnesses in the conclusion

The conclusion is purely existential: `∃ m u Du, IsWeakSolution V H DpH Du m u ∧ SolutionRegularity hweak.α hweak.β m u Du`. No quantitative constant appears; the regularity exponents are $\bar\beta = \beta + 1$ and $\bar\gamma = \alpha(\beta + 1)/\beta$, depending only on `hweak.α` and `hweak.β`, matching `thm:main-weak.power.growth` and `eq:gamma` exactly.

## Source against note, and note against Lean

- **Source against note:** The note accurately states `thm:main-weak.power.growth` in the cube model, documents the restored integrability clause in `IsWeakSolution` (`docs/SPEC_CHANGES.md`, 11 November 2026), the pointwise vs. essential lower bound on test densities, the uniform-in-$x$ majorant $f$, and all Palomar representation rulings.
- **Note against Lean:** Every quantifier, exponent, sign, and term in `IsWeakSolution` (`(-υ x - H x (Dυ x) (μ x) + V x) * (μ x - m x) + μ x * (DpH x (Dυ x) (μ x) ⬝ (Dυ x - Du x)) + (μ x - 1) * (υ x - u x)`) and `SolutionRegularity` matches the note and `MainTheorems.lean` verbatim.
- **Test-pair equivalence (`IsWeakSolutionTestPair`):** `density_pos_lower_bound` requires `∃ c > 0, ∀ x, c ≤ μ x` pointwise rather than a.e. This does not weaken `IsWeakSolution`: for any test pair `(Dυ, μ, υ)` with `∃ c > 0, ∀ᵐ x ∂cubeMeasure d, c ≤ μ x`, replacing `μ` by `μ'(x) = max c (μ x)` gives an admissible `IsWeakSolutionTestPair` agreeing with `μ` a.e. on $Q$, with an a.e.-equal variational integrand, hence identical integrability and integral.

## Vacuity, junk values, definitions, readability, weak targets, and known traps

- **Vacuity:** Non-vacuous for every $d \ge 1$. Take $H(x, p, m) = \sum_{i : \text{Fin } d} p_i^2 - m$, $D_p H(x, p, m) = 2 p$, $f(p, m) = 2 \|p\|$, $V(x) = 0$, with $\alpha = 2$, $\beta = 1$, $C = \max(2 d, 2)$. All hypotheses hold and $(m, u, Du) = (1, 1, 0)$ is an explicit weak solution (its variational integrand is nonnegatively integrated by monotonicity).
- **Junk values:**
  - `IsWeakSolution` explicitly conjoins `Integrable integrand (cubeMeasure d)` with `0 ≤ ∫ x, integrand x ∂cubeMeasure d` for every admissible test pair (`docs/SPEC_CHANGES.md`, 11 November 2026), so the inequality cannot pass via Lean's default-0 integral for non-integrable functions.
  - `SolutionRegularity` gives $u \in L^{\bar\gamma}(Q)$ ($\bar\gamma > 1$), and `IsWeakSolutionTestPair` gives $\upsilon \in L^\infty(Q)$, so every `HasWeakDerivPer` identity involves genuinely integrable functions.
  - `SmoothPeriodic.gradient` uses `fderiv` on `ContDiff ℝ ⊤` functions (no junk `fderiv`).
  - Division by $0$ cannot occur since $C > 0$, $\beta > 0$, $\alpha > 1$.
- **Definitions & weak targets:** Full paper theorem `thm:main-weak.power.growth`, not a weakened target.
- **Known traps:** None triggered.

## Mechanical warnings (`mfg.py coherence`)

`python3 tools/mfg.py coherence` reported no warnings for `FGU-Theorem-Weak-Growth` or any declaration in its closure (only the pre-existing out-of-date book/status edition notices on `main`).

Verdict: PASS
