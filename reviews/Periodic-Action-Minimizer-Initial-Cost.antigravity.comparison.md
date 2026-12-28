# Fidelity audit: `Periodic-Action-Minimizer-Initial-Cost`

- **Note:** `vault/PDEBase/Control/Periodic-Action-Minimizer-Initial-Cost.md`
- **Lean declaration:** `PDEBase.Control.exists_minimizer_initialCost`
- **Challenge:** `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean` (lines 80–93) and `Challenges/PDEBase/Control/PeriodicActionMinimizers.json`
- **Implementation:** `lean/PDEBase/Control/PeriodicActionMinimizers.lean` (lines 230–314), re-exported via `lean/PDEBase/Control/MinimizerRegularity.lean`
- **Fingerprint:** `84cf21b142b748aaf41614f8dc3c43906ca9ef5c1d802ace4b65dce724d5ea46`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix D, Theorem D.1 (`thm: existence of minimizers for the action functional`, `appendix-minimizers.tex`, lines 50–53; variational problem `\eqref{eq: value function u}` at lines 38–43; proof lines 150–157), under standing assumption `\eqref{eq: L Tonelli}` (lines 17–25).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-minimizers.tex` (lines 17–53):
- **Standing assumptions (lines 17–25, 38–43):** Dimension $n$, periodic Tonelli Lagrangian $L : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfying `\eqref{eq: L Tonelli}` ($L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ and $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$), initial cost $g \in \mathrm{Lip}(\mathbb{T}^n)$, fixed $T > 0$, and fixed $x_1 \in \mathbb{T}^n$. Variational problem `\eqref{eq: value function u}`:
  $$u(x_1, T) = \inf\left\{ \int_0^T L(\gamma(s), \gamma'(s))\,ds + g(\gamma(0)) : \gamma \in \mathrm{AC}([0, T], \mathbb{T}^n),\ \gamma(T) = x_1 \right\}.$$
- **Theorem D.1 (lines 50–53):** Assume `\eqref{eq: L Tonelli}`. Then the variational problem `\eqref{eq: value function u}` admits a minimizer $\gamma \in \mathrm{AC}([0, T], \mathbb{T}^n)$ with $\gamma(T) = x_1$.

## Binder and hypothesis audit

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Ambient dimension $n$ (`Euc n := EuclideanSpace ℝ (Fin n)`). |
| `L` | `{L : Euc n → Euc n → ℝ}` | source | Lagrangian $L(y, v)$ lifted to $\mathbb{R}^n \times \mathbb{R}^n$ via $\mathbb{Z}^n$-periodicity in $y$. |
| `θ` | `{θ : ℝ}` | source | Uniform convexity/smoothness parameter $\theta$ in `\eqref{eq: L Tonelli}`. |
| `hL` | `(hL : IsPeriodicTonelli L θ)` | source | Structure bundling the five fields of `\eqref{eq: L Tonelli}` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:41–46`), each audited below. |
| `hL.theta_pos` | `0 < θ` | source | Positivity $\theta > 0$. |
| `hL.periodic` | `∀ v, AnalysisBase.Domains.IsPeriodic (fun y => L y v)` | source | $\mathbb{Z}^n$-periodicity in $y$, encoding $L : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$. |
| `hL.contDiff` | `ContDiff ℝ 2 (Function.uncurry L)` | source | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$. |
| `hL.hess_lower` | `∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | source | Lower Hessian bound $\theta I_n \le D^2_{vv} L(y, v)$; `fderiv` is genuine by `hL.contDiff`. |
| `hL.hess_upper` | `∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | source | Upper Hessian bound $D^2_{vv} L(y, v) \le \theta^{-1} I_n$. |
| `T` | `{T : ℝ}` | source | Fixed time horizon $T$. |
| `hT` | `(hT : 0 < T)` | source | Standing assumption $T > 0$ (line 39). |
| `x₁` | `(x₁ : Euc n)` | source | Fixed terminal point $x_1$, lift in $\mathbb{R}^n$ of $x_1 \in \mathbb{T}^n$ (line 39). |
| `g` | `{g : Euc n → ℝ}` | source | Initial cost $g \in \mathrm{Lip}(\mathbb{T}^n)$ lifted to $\mathbb{R}^n$ (line 38). |
| `Kg` | `{Kg : NNReal}` | source | Lipschitz constant of $g$. |
| `hg` | `(hg : LipschitzWith Kg g)` | source | Global Lipschitz continuity of $g$ (matches $g \in \mathrm{Lip}(\mathbb{T}^n)$ on its periodic lift). |
| `_hgper` | `(_hgper : AnalysisBase.Domains.IsPeriodic g)` | source | $\mathbb{Z}^n$-periodicity of $g$ ($g : \mathbb{T}^n \to \mathbb{R}$, line 38); unused in the $\mathbb{R}^n$ proof (which uses quadratic coercivity of $V$ against linear growth of $g$), and ensures exact equivalence with the torus variational problem `\eqref{eq: value function u}`. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statements

- **Witnesses and dependencies:** The conclusion produces `x₀ : Euc n` and `ω : ℝ → Euc n` (depending on `L`, `T`, `x₁`, `g`) with `Admissible 2 T 0 ω`, `path x₀ 0 ω T = x₁`, and `∀ x ω', Admissible 2 T 0 ω' → path x 0 ω' T = x₁ → lagAction L T x₀ ω + g x₀ ≤ lagAction L T x ω' + g x`. This matches Theorem D.1's quantifiers.
- **Exact correspondence with the torus problem:** Every $\bar\gamma \in \mathrm{AC}([0, T], \mathbb{T}^n)$ ending at $\bar x_1 \in \mathbb{T}^n$ lifts uniquely to a curve $\gamma \in \mathrm{AC}([0, T], \mathbb{R}^n)$ ending at the chosen lift $x_1 \in \mathbb{R}^n$, with arbitrary starting point $x = \gamma(0) \in \mathbb{R}^n$. Because both $L(\cdot, v)$ and $g(\cdot)$ are $\mathbb{Z}^n$-periodic, the objective $\int_0^T L(\gamma, \gamma')\,ds + g(\gamma(0))$ agrees identically with `\eqref{eq: value function u}`.
- **Definitions and junk-value check:** Under `IsPeriodicTonelli L θ`, quadratic coercivity makes finite Lebesgue action equivalent to $\gamma' \in L^2(0, T)$ (`Admissible 2 T 0`), so minimizing over `Admissible 2 T 0` agrees with Tran's $\mathrm{AC}([0, T])$ class and ensures every integral in `path` and `lagAction` is genuinely integrable (never Mathlib's Bochner `0` fallback).

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Satisfiable by $L(y, v) = \frac{1}{2}\|v\|^2$ ($\theta = 1$), $T = 1$, $g \equiv 0$ ($K_g = 0$), where $x_0 = x_1$ and $\omega \equiv 0$ attain the minimum $0$. Non-trivial: dropping coercivity of $L$ (e.g., $L(y, v) = (1 + \|v\|^2)^{-1}$, $g \equiv 0$, $T = 1$) gives infimum $0$ with no minimizer.
- **Challenge/implementation match:** `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean:86–92` matches `lean/PDEBase/Control/PeriodicActionMinimizers.lean:238–243` and `Challenges/PDEBase/Control/PeriodicActionMinimizers.json:9`, re-exported via `MinimizerRegularity`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-minimizers.tex`, lines 38–43, 50–53, 150–157; equivalence of the lifted $\mathbb{R}^n$ problem with the torus problem; unused periodicity in the proof; $L^2$ velocities), and vacuity check accurately match the Lean statement and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Periodic-Action-Minimizer-Initial-Cost` (the note links to `[[Periodic-Lagrangian-Action]]`, `[[Periodic-Tonelli-Lagrangian]]`, `[[Smooth-Periodic-Function]]`, and `[[Velocity-Path]]`).
