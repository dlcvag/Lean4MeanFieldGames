# Fidelity Audit: `FGU-Theorem-Congestion-Growth`

Rechecked on 27 December 2026; the statement is unchanged (proofs now landed on `main` in `Papers.FerreiraGomesUcer2025.Congestion.Main`).

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Theorem-Congestion-Growth.md`
- **Lean:** `StationaryMFGChallenge.Theorems.Congestion.thm_main_congestion_growth_paper`
- **Challenge:** `Challenges.Papers.FerreiraGomesUcer2025.MainTheorems`
- **Source:** Ferreira, Gomes, and Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Theorem `thm:main-congestion.growth` (line 320), Definition `def:strong` (line 261), Problem `prob.smfg` (line 245), Hypotheses (H1)–(H3) (`a:regularityH`, `a:Hat0`, `a:mDpHat0`), Assumptions `onH.monotone` (line 420) and `onH.congestiongrowth` (line 468), and exponent definitions `eq:gamma` (line 489).
- **Fingerprint:** `55a2d61488916475e9bdd751c9305adcc39b6d2e16885d36044eb510e34bbe4e`

## Premises first (from the source)

From `FGU-monotone_revised.tex`, prior to reading the note or Lean:

- **Standing setting (`prob.smfg`, Subsection `Notation`):**
  - Dimension $d \in \mathbb{N}$ (standard PDE notation for the $d$-dimensional flat torus $\mathbb{T}^d$).
  - Domain $\mathbb{T}^d$ with unit volume and periodic boundary conditions; Euclidean norm $|\cdot|$ and dot product $\cdot$ on $\mathbb{R}^d$.
  - A Hamiltonian $H \colon \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ with $p$-gradient $D_p H \colon \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}^d$, and a potential $V \colon \mathbb{T}^d \to \mathbb{R}$.
- **Hypotheses of `thm:main-congestion.growth`:**
  - **Regularity (H1) (`a:regularityH`):** $H$ is measurable on $\mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+$, and for a.e. $x \in \mathbb{T}^d$, $(p, m) \mapsto H(x, p, m)$ and $(p, m) \mapsto D_p H(x, p, m)$ are continuous on $\mathbb{R}^d \times \mathbb{R}^+$.
  - **Monotonicity (`onH.monotone`):** $H$ satisfies (H1), and for a.e. $x \in \mathbb{T}^d$ and all $(p_1, m_1), (p_2, m_2) \in \mathbb{R}^d \times \mathbb{R}^+$,
    $$\big(-H(x, p_1, m_1) + H(x, p_2, m_2)\big)(m_1 - m_2) + \big(m_1 D_p H(x, p_1, m_1) - m_2 D_p H(x, p_2, m_2)\big) \cdot (p_1 - p_2) \ge 0.$$
    (By Remark `rmk:cxty`, this implies (H2).)
  - **Limiting flux (H3) (`a:mDpHat0`):** For a.e. $x \in \mathbb{T}^d$ and all $p \in \mathbb{R}^d$, $\lim_{m \to 0^+} m D_p H(x, p, m)$ exists in $\mathbb{R}^d$, and the extended map $J(x, p, m) = m D_p H(x, p, m)$ ($m > 0$), $J(x, p, 0) = \lim_{m \to 0^+} m D_p H(x, p, m)$ ($m = 0$) is continuous in $(p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+_0$ for a.e. $x \in \mathbb{T}^d$.
  - **Congestion growth (`onH.congestiongrowth`):** $H$ satisfies (H1) and (H3), and there exist $C > 0$, $\alpha > 1$, $\beta > 0$, $\tau \in [0, 1]$ such that for a.e. $x \in \mathbb{T}^d$ and all $(p, m) \in \mathbb{R}^d \times \mathbb{R}^+$:
    1. $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$,
    2. $|D_p H(x, p, m)| \le C\left(\frac{1}{m} + \frac{1}{m^\tau}\right) |p|^{\alpha(1 + \tau/\beta) - 1} + C\left(m^{\beta - \beta/\alpha} + \frac{1}{m}\right)$,
    3. $H(x, p, m) \ge \frac{1}{C} \left(\frac{1}{m^\tau + 1}\right) |p|^{\alpha(1 + \tau/\beta)} - C(m^\beta + 1)$.
  - **Exponents (`eq:gamma`):** $\bar\beta = \beta + 1$, $\bar\gamma = \alpha \frac{\beta + 1}{\beta}$, and $\bar\beta' = \frac{\beta + 1}{\beta}$.
  - **Potential:** $V \in L^{\bar\beta'}(\mathbb{T}^d)$.
- **Conclusion of `thm:main-congestion.growth`:**
  - There exists $(m, u) \in L^{\bar\beta}(\mathbb{T}^d) \times W^{1, \bar\gamma}(\mathbb{T}^d)$ which is a strong solution (`def:strong`) using the (H2) extension of $H$ and the (H3) flux $J$: $m \ge 0$ a.e., $J(x, Du, m) \in L^1(\mathbb{T}^d; \mathbb{R}^d)$, $u + H(x, Du, m) - V(x) \le 0$ a.e. in $\mathbb{T}^d$, $u + H(x, Du, m) - V(x) = 0$ a.e. in $\{m > 0\}$, and $\int_{\mathbb{T}^d} [(m - 1)\varphi + J(x, Du, m) \cdot D\varphi]\,dx = 0$ for all $\varphi \in C^\infty(\mathbb{T}^d)$.

## Table of binders and hypotheses

Every binder of `thm_main_congestion_growth_paper` and every field of `RegularityH`, `HypothesisMonotone`, `ContinuousFluxExtension`, and `HypothesisCongestionGrowth`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Dimension $d \in \mathbb{N}$ (`prob.smfg`). |
| `[Fact (0 < d)]` | `ruled` | Recorded in `docs/SPEC_CHANGES.md` (11 November 2026: owner's decision adopting the Palomar challenge verbatim with `[Fact (0 < d)]`; matches standard PDE convention $\mathbb{N} = \{1, 2, \dots\}$). |
| `(V : Field d)` | `source` | Potential $V \colon \mathbb{T}^d \to \mathbb{R}$ represented on $\mathbb{R}^d$. |
| `(H : Point d → Point d → ℝ → ℝ)` | `source` | Hamiltonian $H$, totalized in $m$; values at $m \le 0$ are unused. |
| `(DpH : Point d → Point d → ℝ → Point d)` | `source` | Momentum gradient $D_p H$, pinned by `hasFDerivAt_H_p`. |
| `(J : Point d → Point d → ℝ → Point d)` | `source` | Limiting flux $J$ of (H3) (`a:mDpHat0`), pinned for $m > 0$ and $m = 0$ (a.e. $x$) by `flux_extension`. |
| `hmon.periodic_H` | `ruled` | `docs/SPEC_CHANGES.md` (11 November 2026: Palomar cube-model representation of $H$ on $\mathbb{T}^d$ as $\mathbb{Z}^d$-periodic in $x$). |
| `hmon.measurable_H` | `ruled` | `docs/SPEC_CHANGES.md` (2 November 2026: owner's decision reading (H1) measurability as Borel measurability first, with Lebesgue deferred to `FGU-LEBESGUE-COROLLARY`). |
| `hmon.continuous_H_pm` | `source` | Assumption (H1) (`a:regularityH`): $(p, m) \mapsto H(x, p, m)$ continuous on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$. |
| `hmon.hasFDerivAt_H_p` | `source` | Assumption (H1) and Notation: $D_p H$ is the Fréchet $p$-gradient of $H$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$. |
| `hmon.continuous_DpH_pm` | `source` | Assumption (H1) (`a:regularityH`): $(p, m) \mapsto D_p H(x, p, m)$ continuous on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$. |
| `hmon.monotone` | `source` | Assumption `onH.monotone` (`hmon`), exact sign and dot product. |
| `hcong.C`, `hcong.α`, `hcong.β`, `hcong.τ` | `source` | Constants $C, \alpha, \beta, \tau$ of `onH.congestiongrowth`. |
| `hcong.hC : 0 < C`, `hcong.hα : 1 < α`, `hcong.hβ : 0 < β`, `hcong.hτ : 0 ≤ τ ∧ τ ≤ 1` | `source` | Parameter ranges $C > 0$, $\alpha > 1$, $\beta > 0$, $\tau \in [0, 1]$ of `onH.congestiongrowth`. |
| `hcong.flux_extension.J_of_pos` | `source` | Assumption (H3) (`a:mDpHat0`): $J(x, p, m) = m D_p H(x, p, m)$ for $m > 0$. |
| `hcong.flux_extension.tendsto_at_zero` | `source` | Assumption (H3) (`a:mDpHat0`): $\lim_{m \to 0^+} m D_p H(x, p, m) = J(x, p, 0)$ for a.e. $x$ and all $p$. |
| `hcong.flux_extension.continuous_J` | `source` | Assumption (H3) (`a:mDpHat0`): $(p, m) \mapsto J(x, p, m)$ continuous on $\mathbb{R}^d \times [0, \infty)$ for a.e. $x$. |
| `hcong.H_zero_momentum_upper` | `source` | Bound `eq:assH.upper.congestion`: $H(x, 0, m) \le -m^\beta / C + C$. |
| `hcong.DpH_upper` | `source` | Bound `eq:assH.DpH.upper.congestion` (uses sup norm on `Point d`, equivalent to Euclidean norm up to $\sqrt{d}$ with adjusted $C$; recorded in `docs/SPEC_CHANGES.md`, 11 November 2026). |
| `hcong.H_lower` | `source` | Bound `eq:assH.lower.congestion` (uses sup norm on `Point d`, equivalent to Euclidean norm up to $\sqrt{d}$ with adjusted $C$). |
| `hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V` | `source` | $V \in L^{\bar\beta'}(\mathbb{T}^d)$ with $\bar\beta' = (\beta + 1)/\beta$. |
| `hVPer : IsPeriodic V` | `ruled` | `docs/SPEC_CHANGES.md` (11 November 2026: Palomar cube-model representation of $V \colon \mathbb{T}^d \to \mathbb{R}$ as a $\mathbb{Z}^d$-periodic function on $\mathbb{R}^d$). |

No `excess` binders or hypotheses appear.

## Constants and witnesses in the conclusion

The conclusion is purely existential: `∃ m u Du, IsStrongSolution V H J Du m u ∧ SolutionRegularity hcong.α hcong.β m u Du`. No quantitative constant appears; the regularity exponents are $\bar\beta = \beta + 1$ and $\bar\gamma = \alpha(\beta + 1)/\beta$, depending only on `hcong.α` and `hcong.β` (and independent of $C$ and $\tau$), matching `thm:main-congestion.growth` and `eq:gamma` exactly.

## Source against note, and note against Lean

- **Source against note:** The note accurately states `thm:main-congestion.growth` in the cube model, correctly preserving the full (H3) flux $J$ without requiring $J(x, p, 0) = 0$ or finite $H(x, p, 0)$, and documents all Palomar representation rulings.
- **Note against Lean:** Every quantifier, exponent ($\alpha(1 + \tau/\beta) - 1 > 0$, $\alpha(1 + \tau/\beta) > 1$, $\beta - \beta/\alpha$, $\bar\beta$, $\bar\gamma$, $\bar\beta'$), sign, and predicate matches the note and `MainTheorems.lean` (and `Congestion/Main.lean`) verbatim.

## Vacuity, junk values, definitions, readability, weak targets, and known traps

- **Vacuity:** Non-vacuous for every $d \ge 1$. Take $H(x, p, m) = \sum_{i : \text{Fin } d} p_i^2 - m$, $D_p H(x, p, m) = 2 p$, $J(x, p, m) = 2 m p$, $V(x) = 0$, with $\alpha = 2$, $\beta = 1$, $\tau = 0$, $C = \max(2 d, 2)$. All hypotheses hold and $(m, u, Du) = (1, 1, 0)$ is an explicit strong solution. (Singular examples with $\tau \in (0, 1]$, such as $H(x, p, m) = m^{-\tau} |p|^{\alpha(1+\tau/\beta)} - m^\beta$, are also covered.)
- **Junk values:**
  - `SolutionRegularity` gives $m \in L^{\bar\beta}(Q)$ and $u \in L^{\bar\gamma}(Q)$ ($\bar\beta, \bar\gamma > 1$), and `IsStrongSolution_Transport` gives `Integrable (fun x => J x (Du x) (m x))`. Together with boundedness of smooth periodic tests $\varphi$ and $\varphi.\text{gradient}$, every integral in `HasWeakDerivPer` and `IsStrongSolution_Transport` is genuinely integrable; no junk-zero integral can occur.
  - `SmoothPeriodic.gradient` uses `fderiv` on `ContDiff ℝ ⊤` functions (no junk `fderiv`).
  - `Hext` at $m = 0$ is uniquely determined as a right limit in `WithTop ℝ` by monotonicity, and $m \ge 0$ a.e. avoids $m < 0$.
  - $J(x, p, m)$ for $m < 0$ is unconstrained and never enters because $m \ge 0$ a.e.
  - Division by $0$ cannot occur since $C > 0$, $\beta > 0$, $\alpha > 1$, $m > 0$, and $m^\tau + 1 > 1$.
- **Definitions & weak targets:** Full paper theorem `thm:main-congestion.growth`, not a weakened target.
- **Known traps:** None triggered.

## Mechanical warnings (`mfg.py coherence`)

`python3 tools/mfg.py coherence` reported no warnings for `FGU-Theorem-Congestion-Growth` or any declaration in its closure (only the pre-existing out-of-date book/status edition notices on `main`).

Verdict: PASS
