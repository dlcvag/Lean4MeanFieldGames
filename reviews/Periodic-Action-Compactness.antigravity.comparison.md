# Fidelity audit: `Periodic-Action-Compactness`

- **Note:** `vault/PDEBase/Control/Periodic-Action-Compactness.md`
- **Lean declaration:** `PDEBase.Control.exists_subseq_lsc`
- **Challenge:** `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean` (lines 47–62) and `Challenges/PDEBase/Control/PeriodicActionMinimizers.json`
- **Implementation:** `lean/PDEBase/Control/PeriodicActionCompactness.lean` (lines 1068–1107), re-exported via `lean/PDEBase/Control/PeriodicActionMinimizers.lean` and `lean/PDEBase/Control/MinimizerRegularity.lean`
- **Fingerprint:** `9fadf4897fa9e1bfb55480e83c46a3ec40c538566df4360de729fbc13d619aa6`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix D, Lemma D.3 (`lem: compactness for minimizers`, `appendix-minimizers.tex`, lines 79–93; proof lines 181–203), under the standing setup of lines 17–39.

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-minimizers.tex` (lines 17–39, 79–93):
- **Standing assumptions (lines 17–25, 39):** Dimension $n$, periodic Lagrangian $L : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfying `\eqref{eq: L Tonelli}`: $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ and there exists $\theta > 0$ such that $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for all $(y, v) \in \mathbb{T}^n \times \mathbb{R}^n$. Fixed $T > 0$ and $x_1 \in \mathbb{T}^n$.
- **Lemma D.3 (lines 79–93):** Let $\{\gamma_k\} \subset \mathrm{AC}([0, T], \mathbb{T}^n)$ with $\gamma_k(T) = x_1$ for all $k \in \mathbb{N}$, and assume there is a constant $C > 0$ such that $\int_0^T L(\gamma_k(s), \gamma_k'(s))\,ds \le C$ for all $k \in \mathbb{N}$. Then there exist a subsequence $\{\gamma_{k_j}\}$ and $\gamma \in \mathrm{AC}([0, T], \mathbb{T}^n)$ (with $\gamma(T) = x_1$) such that $\gamma_{k_j} \to \gamma$ uniformly on $[0, T]$ as $j \to \infty$ and $\int_0^T L(\gamma(s), \gamma'(s))\,ds \le \liminf_{k \to \infty} \int_0^T L(\gamma_k(s), \gamma_k'(s))\,ds$. (Note: by the quadratic coercivity of $L$, an AC curve has finite Lebesgue action integral if and only if $\gamma_k' \in L^2([0, T])$.)

## Binder and hypothesis audit

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb{T}^n$ and $\mathbb{R}^n$ (`Euc n := EuclideanSpace ℝ (Fin n)`). |
| `L` | `{L : Euc n → Euc n → ℝ}` | source | Lagrangian $L(y, v)$ lifted to $\mathbb{R}^n \times \mathbb{R}^n$ via $\mathbb{Z}^n$-periodicity in $y$. |
| `θ` | `{θ : ℝ}` | source | Uniform convexity/smoothness constant $\theta$ in `\eqref{eq: L Tonelli}`. |
| `hL` | `(hL : IsPeriodicTonelli L θ)` | source | Structure bundling the five fields of `\eqref{eq: L Tonelli}` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:41–46`), each audited below. |
| `hL.theta_pos` | `0 < θ` | source | Positivity $\theta > 0$ in `\eqref{eq: L Tonelli}`. |
| `hL.periodic` | `∀ v, AnalysisBase.Domains.IsPeriodic (fun y => L y v)` | source | $\mathbb{Z}^n$-periodicity in $y$, encoding $L : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$. |
| `hL.contDiff` | `ContDiff ℝ 2 (Function.uncurry L)` | source | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$. |
| `hL.hess_lower` | `∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | source | Lower Hessian bound $\theta I_n \le D^2_{vv} L(y, v)$; `fderiv` is genuine by `hL.contDiff`. |
| `hL.hess_upper` | `∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | source | Upper Hessian bound $D^2_{vv} L(y, v) \le \theta^{-1} I_n$. |
| `T` | `{T : ℝ}` | source | Time horizon $T$. |
| `hT` | `(hT : 0 < T)` | source | Standing assumption $T > 0$ (line 39). |
| `C` | `{C : ℝ}` | source | Upper action bound $C$ (slightly more general than Tran's $C > 0$, dropping an unneeded sign condition). |
| `x` | `{x : ℕ → Euc n}` | source | Initial points $x_k = \gamma_k(0)$ of the lifted curves $\gamma_k(s) = \mathrm{path}\,x_k\,0\,\omega_k\,s$ in $\mathbb{R}^n$. |
| `ω` | `{ω : ℕ → ℝ → Euc n}` | source | Velocities $\omega_k = \gamma_k'$ of the curves $\gamma_k$. |
| `x₁` | `{x₁ : Euc n}` | source | Common terminal point $x_1$ (lift in $\mathbb{R}^n$ of $x_1 \in \mathbb{T}^n$). |
| `hω` | `(hω : ∀ k, Admissible 2 T 0 (ω k))` | source | Unfolds (`lean/PDEBase/Spec/Control/Action.lean:34–35`) to `MemLp (ω k) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T))`. Under `hL`, quadratic coercivity implies an AC curve has finite Lebesgue action iff $\gamma_k' \in L^2(0, T)$; requiring $L^2$ admissibility ensures `lagAction` is a genuine Bochner integral rather than Mathlib's `0` fallback on non-integrable functions. |
| `hend` | `(hend : ∀ k, path (x k) 0 (ω k) T = x₁)` | source | Terminal condition $\gamma_k(T) = x_1$ for every $k \in \mathbb{N}$ (each torus AC curve ending at $\bar x_1 \in \mathbb{T}^n$ lifts uniquely to $\mathbb{R}^n$ ending at $x_1$ with the same velocity and action). |
| `hC` | `(hC : ∀ k, lagAction L T (x k) (ω k) ≤ C)` | source | Uniform action bound $\int_0^T L(\gamma_k(s), \gamma_k'(s))\,ds \le C$ for all $k \in \mathbb{N}$. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statements

- **Witnesses and dependencies:** The conclusion produces `φ : ℕ → ℕ` (`StrictMono φ`), `x₀ : Euc n`, and `ω₀ : ℝ → Euc n` depending on `L`, `T`, `x`, `ω`, `x₁` (and `C`), with `Admissible 2 T 0 ω₀`, `path x₀ 0 ω₀ T = x₁`, uniform convergence `TendstoUniformlyOn (fun j => path (x (φ j)) 0 (ω (φ j))) (path x₀ 0 ω₀) atTop (Icc 0 T)`, and `lagAction L T x₀ ω₀ ≤ liminf (fun k => lagAction L T (x k) (ω k)) atTop`. This matches Lemma D.3's quantifiers and yields the stronger whole-sequence `liminf` bound stated by Tran (resolving the proof gap recorded as misprint 25 in `paper_registry/misprints/Tran2021.md`).
- **Definitions in closure:**
  - `path x t ω s = x + ∫ σ in t..s, ω σ` (`lean/PDEBase/Spec/Control/Path.lean:36`): for `Admissible 2 T 0 ω` (which implies $L^1$ on `[0, T]` since $0 < T$), `path x 0 ω` is absolutely continuous on `[0, T]` with a.e. derivative `ω`, and uniform convergence of the lifts in $\mathbb{R}^n$ implies (and, with common endpoint $x_1$, is equivalent to) uniform convergence on $\mathbb{T}^n$.
  - `lagAction L T x ω = ∫ s in (0 : ℝ)..T, L (path x 0 ω s) (ω s)` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:50–51`): under `IsPeriodicTonelli` and `Admissible 2 T 0 ω`, quadratic growth $|L(y, v)| \le \frac{1}{2\theta}\|v\|^2 + K$ implies integrability of the integrand, so `lagAction` is always a true integral.
  - `Filter.liminf (fun k => lagAction L T (x k) (ω k)) atTop` in `ℝ`: bounded above by `C` (`hC`) and below by `-K * T` (from `IsPeriodicTonelli` coercivity and `hω`), so `Filter.liminf` never falls back to a conditionally complete lattice junk value.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Satisfiable by $L(y, v) = \frac{1}{2}\|v\|^2$ ($\theta = 1$), $T = 1$, $x_k = x_1$, $\omega_k = 0$, $C = 0$. The conclusion is non-trivial: dropping the uniform action bound allows oscillatory paths with no uniformly convergent subsequence, and dropping convexity of $L$ in $v$ destroys lower semicontinuity of the action under uniform convergence.
- **Challenge/implementation match:** `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean:53–62` matches `lean/PDEBase/Control/PeriodicActionCompactness.lean:1074–1082` and `Challenges/PDEBase/Control/PeriodicActionMinimizers.json:6`, re-exported through `PeriodicActionMinimizers` and `MinimizerRegularity`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-minimizers.tex`, lines 79–93 and 181–203, misprint 25, $\mathbb{R}^n$ lifts and $L^2$ velocities), and vacuity check accurately match the Lean statement and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Periodic-Action-Compactness` (the note links to `[[Periodic-Tonelli-Lagrangian]]`, `[[Velocity-Path]]`, and `[[Periodic-Lagrangian-Action]]`).
