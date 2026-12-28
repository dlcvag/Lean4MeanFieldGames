# Fidelity Audit: `FGU-Theorem-Simple-Power-Growth`

Rechecked on 27 December 2026; the statement is unchanged (proofs now landed on `main` in `Papers.FerreiraGomesUcer2025.SimplePower.Main`).

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Theorem-Simple-Power-Growth.md`
- **Lean:** `StationaryMFGChallenge.Theorems.SimplePower.thm_main_simplePowerGrowth_paper`
- **Challenge:** `Challenges.Papers.FerreiraGomesUcer2025.MainTheorems`
- **Source:** Ferreira, Gomes, and Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Theorem `thm:main-simple.power.growth` (line 314), Definition `def:strong` (line 261), Problem `prob.smfg` (line 245), Hypotheses (H1)–(H3) (`a:regularityH`, `a:Hat0`, `a:mDpHat0`), Assumptions `onH.monotone` (line 420) and `onH.powergrowth` (line 457), and exponent definitions `eq:gamma` (line 489).
- **Fingerprint:** `1bf1dac0e18e015ee066d06eb17e15754df58b288762482aff272ac809149570`

## Premises first (from the source)

From `FGU-monotone_revised.tex`, prior to reading the note or Lean:

- **Standing setting (`prob.smfg`, Subsection `Notation`):**
  - Dimension $d \in \mathbb{N}$ (standard PDE notation for the $d$-dimensional flat torus $\mathbb{T}^d$).
  - Domain $\mathbb{T}^d$ with unit volume and periodic boundary conditions; Euclidean norm $|\cdot|$ and dot product $\cdot$ on $\mathbb{R}^d$.
  - A Hamiltonian $H \colon \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ with $p$-gradient $D_p H \colon \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}^d$, and a potential $V \colon \mathbb{T}^d \to \mathbb{R}$.
- **Hypotheses of `thm:main-simple.power.growth`:**
  - **Regularity (H1) (`a:regularityH`):** $H$ is measurable on $\mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+$, and for a.e. $x \in \mathbb{T}^d$, $(p, m) \mapsto H(x, p, m)$ and $(p, m) \mapsto D_p H(x, p, m)$ are continuous on $\mathbb{R}^d \times \mathbb{R}^+$.
  - **Monotonicity (`onH.monotone`):** $H$ satisfies (H1), and for a.e. $x \in \mathbb{T}^d$ and all $(p_1, m_1), (p_2, m_2) \in \mathbb{R}^d \times \mathbb{R}^+$,
    $$\big(-H(x, p_1, m_1) + H(x, p_2, m_2)\big)(m_1 - m_2) + \big(m_1 D_p H(x, p_1, m_1) - m_2 D_p H(x, p_2, m_2)\big) \cdot (p_1 - p_2) \ge 0.$$
    (By Remark `rmk:cxty`, this implies (H2): $\lim_{m \to 0^+} H(x, p, m) = \sup_{m > 0} H(x, p, m)$ exists in $\mathbb{R} \cup \{+\infty\}$ for a.e. $x$ and all $p$.)
  - **Simple power growth (`onH.powergrowth`):** $H$ satisfies (H1), and there exist $C > 0$, $\alpha > 1$, $\beta > 0$ such that for a.e. $x \in \mathbb{T}^d$ and all $(p, m) \in \mathbb{R}^d \times \mathbb{R}^+$:
    1. $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$,
    2. $|D_p H(x, p, m)| \le C(|p|^{\alpha - 1} + m^{\beta - \beta/\alpha} + 1)$,
    3. $H(x, p, m) \ge \frac{1}{C} |p|^\alpha - C(m^\beta + 1)$.
    (By Remark `rmk:implied-a`, (2) implies (H3) with $J(x, p, 0) = 0$.)
  - **Exponents (`eq:gamma`):** $\bar\beta = \beta + 1$, $\bar\gamma = \alpha \frac{\beta + 1}{\beta}$, and $\bar\beta' = \frac{\beta + 1}{\beta}$.
  - **Potential:** $V \in L^{\bar\beta'}(\mathbb{T}^d)$.
- **Conclusion of `thm:main-simple.power.growth`:**
  - There exists $(m, u) \in L^{\bar\beta}(\mathbb{T}^d) \times W^{1, \bar\gamma}(\mathbb{T}^d)$ which is a strong solution (`def:strong`): $m \ge 0$ a.e., $m D_p H(x, Du, m) \in L^1(\mathbb{T}^d; \mathbb{R}^d)$ (evaluated as $0$ on $\{m = 0\}$), $u + H(x, Du, m) - V(x) \le 0$ a.e. in $\mathbb{T}^d$, $u + H(x, Du, m) - V(x) = 0$ a.e. in $\{m > 0\}$, and $\int_{\mathbb{T}^d} [(m - 1)\varphi + m D_p H(x, Du, m) \cdot D\varphi]\,dx = 0$ for all $\varphi \in C^\infty(\mathbb{T}^d)$.

## Table of binders and hypotheses

Every binder of `thm_main_simplePowerGrowth_paper` and every field of `RegularityH`, `HypothesisMonotone`, and `HypothesisPowerGrowth`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Dimension $d \in \mathbb{N}$ (`prob.smfg`). |
| `[Fact (0 < d)]` | `ruled` | Recorded in `docs/SPEC_CHANGES.md` (11 November 2026: owner's decision adopting the Palomar challenge verbatim with `[Fact (0 < d)]`; matches standard PDE convention $\mathbb{N} = \{1, 2, \dots\}$). |
| `(V : Field d)` | `source` | Potential $V \colon \mathbb{T}^d \to \mathbb{R}$ represented on $\mathbb{R}^d$. |
| `(H : Point d → Point d → ℝ → ℝ)` | `source` | Hamiltonian $H \colon \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$, totalized in $m$ for Lean typing; values at $m \le 0$ are unused. |
| `(DpH : Point d → Point d → ℝ → Point d)` | `source` | Momentum gradient $D_p H$, pinned to the Fréchet derivative by `hasFDerivAt_H_p`. |
| `hmon.periodic_H` | `ruled` | `docs/SPEC_CHANGES.md` (11 November 2026: Palomar cube-model representation of $H$ on $\mathbb{T}^d$ as $\mathbb{Z}^d$-periodic in $x$). |
| `hmon.measurable_H` | `ruled` | `docs/SPEC_CHANGES.md` (2 November 2026: owner's decision reading (H1) measurability as Borel measurability first, with Lebesgue deferred to `FGU-LEBESGUE-COROLLARY`). |
| `hmon.continuous_H_pm` | `source` | Assumption (H1) (`a:regularityH`): $(p, m) \mapsto H(x, p, m)$ continuous on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$. |
| `hmon.hasFDerivAt_H_p` | `source` | Assumption (H1) and Notation: $D_p H(x, p, m)$ is the Fréchet $p$-gradient of $H(x, \cdot, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$. |
| `hmon.continuous_DpH_pm` | `source` | Assumption (H1) (`a:regularityH`): $(p, m) \mapsto D_p H(x, p, m)$ continuous on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$. |
| `hmon.monotone` | `source` | Assumption `onH.monotone` (`hmon`), exact sign and dot product. |
| `hpow.C`, `hpow.α`, `hpow.β` | `source` | Constants $C, \alpha, \beta$ of `onH.powergrowth`. |
| `hpow.hC : 0 < C`, `hpow.hα : 1 < α`, `hpow.hβ : 0 < β` | `source` | Parameter ranges $C > 0$, $\alpha > 1$, $\beta > 0$ of `onH.powergrowth`. |
| `hpow.H_zero_momentum_upper` | `source` | Bound `eq:assH.upper.simple`: $H(x, 0, m) \le -m^\beta / C + C$. |
| `hpow.DpH_upper` | `source` | Bound `eq:assH.DpH.upper.simple` (uses sup norm on `Point d`, equivalent to Euclidean norm up to $\sqrt{d}$ with adjusted $C$; recorded in `docs/SPEC_CHANGES.md`, 11 November 2026). |
| `hpow.H_lower` | `source` | Bound `eq:assH.lower.simple` (uses sup norm on `Point d`, equivalent to Euclidean norm up to $\sqrt{d}$ with adjusted $C$). |
| `hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V` | `source` | $V \in L^{\bar\beta'}(\mathbb{T}^d)$ with $\bar\beta' = (\beta + 1)/\beta$. |
| `hVPer : IsPeriodic V` | `ruled` | `docs/SPEC_CHANGES.md` (11 November 2026: Palomar cube-model representation of $V \colon \mathbb{T}^d \to \mathbb{R}$ as a $\mathbb{Z}^d$-periodic function on $\mathbb{R}^d$). |

No `excess` binders or hypotheses appear.

## Constants and witnesses in the conclusion

The conclusion is purely existential: `∃ m u Du, IsStrongSolution V H (JsimpleExt DpH) Du m u ∧ SolutionRegularity hpow.α hpow.β m u Du`. No quantitative norm bound or auxiliary constant appears; the regularity exponents are $\bar\beta = \beta + 1$ and $\bar\gamma = \alpha(\beta + 1)/\beta$, depending only on `hpow.α` and `hpow.β`, matching `thm:main-simple.power.growth` and `eq:gamma` exactly.

## Source against note, and note against Lean

- **Source against note:** The note accurately states `thm:main-simple.power.growth` in the cube model, documents the Palomar challenge adoption (`[Fact (0 < d)]`, `IsPeriodic V`, Borel measurability, sup norm equivalence, two-part conclusion), and introduces no hidden restriction beyond the recorded rulings.
- **Note against Lean:** Every quantifier, exponent (`betaBar β = β + 1`, `gammaBar α β = α * (β + 1) / β`, `betaBar' β = (β + 1) / β`), sign (`Hext H x (Du x) (m x) ≤ V x - u x` matches `u + H - V ≤ 0`), and predicate (`IsStrongSolution`, `JsimpleExt`, `SolutionRegularity`, `HasSobolevGradient`) matches the note and `MainTheorems.lean` (and `SimplePower/Main.lean`) verbatim.

## Vacuity, junk values, definitions, readability, weak targets, and known traps

- **Vacuity:** Non-vacuous for every $d \ge 1$. Take $H(x, p, m) = \sum_{i : \text{Fin } d} p_i^2 - m$, $D_p H(x, p, m) = 2 p$, $V(x) = 0$. This satisfies `HypothesisMonotone` and `HypothesisPowerGrowth` with $\alpha = 2$, $\beta = 1$, $C = \max(2 d, 2)$ (using $\|p\|_\infty^2 \le \sum_i p_i^2 \le d \|p\|_\infty^2$), and $V = 0$ is periodic and in $L^2(Q)$. An explicit solution is $(m, u, Du) = (1, 1, 0)$.
- **Junk values:**
  - `HasWeakDerivPer` does not itself require `u ∈ L¹`, and `IsStrongSolution_Transport` does not itself require `m ∈ L¹`. However, in this theorem's conclusion, `SolutionRegularity` supplies `m ∈ L^{\bar\beta}(Q)` and `u ∈ L^{\bar\gamma}(Q)` with $\bar\beta > 1$ and $\bar\gamma > 1$ on the finite-measure unit cube $Q$, and `IsStrongSolution_Transport` supplies `Integrable (fun x => JsimpleExt DpH x (Du x) (m x))`. Since smooth periodic tests $\varphi$ and their gradients are bounded and continuous on $Q$, every integrand in both `HasWeakDerivPer` and `IsStrongSolution_Transport` is genuinely integrable; Lean's default-0 integral cannot trigger.
  - `SmoothPeriodic.gradient` uses `fderiv` on `ContDiff ℝ ⊤` functions, so `fderiv` is never a junk value.
  - `Hext` uses `Classical.epsilon` for $m \le 0$. Under `hmon.monotone`, $m \mapsto H(x, p, m)$ is nonincreasing on $(0, \infty)$ for a.e. $x$ and all $p$, so the right limit in `WithTop ℝ` exists and is unique; `SolutionRegularity.density_nonneg` ensures $m \ge 0$ a.e., so $m < 0$ occurs only on a null set.
  - Division by $0$ cannot occur since `0 < C`, `0 < β`, `1 < α`, and `0 < m` in every bound.
- **Definitions & weak targets:** The statement is the full paper theorem `thm:main-simple.power.growth`, not a weakened proxy. Under `onH.powergrowth`, Remark `rmk:implied-a` identifies the (H3) flux with `JsimpleExt` ($0$ at $m = 0$).
- **Known traps:** None triggered.

## Mechanical warnings (`mfg.py coherence`)

`python3 tools/mfg.py coherence` reported no warnings for `FGU-Theorem-Simple-Power-Growth` or any declaration in its closure (only the pre-existing out-of-date book/status edition notices on `main`).

Verdict: PASS
