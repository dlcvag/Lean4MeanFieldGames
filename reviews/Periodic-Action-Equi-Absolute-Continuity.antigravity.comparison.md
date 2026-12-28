# Fidelity audit: `Periodic-Action-Equi-Absolute-Continuity`

- **Note:** `vault/PDEBase/Control/Periodic-Action-Equi-Absolute-Continuity.md`
- **Lean declaration:** `PDEBase.Control.equiAbsolutelyContinuous_of_action_le`
- **Challenge:** `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean` (lines 32–45) and `Challenges/PDEBase/Control/PeriodicActionMinimizers.json`
- **Implementation:** `lean/PDEBase/Control/PeriodicActionCompactness.lean` (lines 506–571), re-exported via `lean/PDEBase/Control/PeriodicActionMinimizers.lean` and `lean/PDEBase/Control/MinimizerRegularity.lean`
- **Fingerprint:** `aa362e90f73bb56102a613230f627213c51c8e6bb017eda433544c0c6e319ad0`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix D, Lemma D.5 (`lem: gam k compact`, `appendix-minimizers.tex`, lines 161–164; proof lines 167–178), referencing the setup of Lemma D.3 (lines 79–84) and standing assumptions `\eqref{eq: L Tonelli}` (lines 17–39).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-minimizers.tex` (lines 17–39, 79–84, 161–178):
- **Standing assumptions (lines 17–25, 39):** Dimension $n$, periodic Tonelli Lagrangian $L : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfying `\eqref{eq: L Tonelli}` ($L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ and $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$), and $T > 0$.
- **Lemma D.5 (lines 161–164, proof lines 167–178):** Under the setting of Lemma D.3 ($\{\gamma_k\} \subset \mathrm{AC}([0, T], \mathbb{T}^n)$, $\gamma_k(T) = x_1$, $\int_0^T L(\gamma_k(s), \gamma_k'(s))\,ds \le C$ for all $k \in \mathbb{N}$), the sequence $\{\gamma_k\}$ is equi-absolutely continuous on $[0, T]$. The proof does not use $\gamma_k(T) = x_1$; it establishes a uniform $L^2$ velocity bound $\int_0^T \lVert \gamma_k'(s) \rVert^2\,ds \le M^2$ and, by Cauchy–Schwarz, $\int_B \lVert \gamma_k'(s) \rVert\,ds \le M \lvert B \rvert^{1/2}$ for every Borel set $B \subset [0, T]$ and every $k \in \mathbb{N}$.

## Binder and hypothesis audit

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Ambient dimension $n$ (`Euc n := EuclideanSpace ℝ (Fin n)`). |
| `L` | `{L : Euc n → Euc n → ℝ}` | source | Lagrangian $L(y, v)$ lifted to $\mathbb{R}^n \times \mathbb{R}^n$ via $\mathbb{Z}^n$-periodicity in $y$. |
| `θ` | `{θ : ℝ}` | source | Uniform convexity/smoothness parameter $\theta$ in `\eqref{eq: L Tonelli}`. |
| `hL` | `(hL : IsPeriodicTonelli L θ)` | source | Structure bundling the five fields of `\eqref{eq: L Tonelli}` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:41–46`), each audited below. |
| `hL.theta_pos` | `0 < θ` | source | Positivity $\theta > 0$. |
| `hL.periodic` | `∀ v, AnalysisBase.Domains.IsPeriodic (fun y => L y v)` | source | $\mathbb{Z}^n$-periodicity in $y$, representing $L : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$. |
| `hL.contDiff` | `ContDiff ℝ 2 (Function.uncurry L)` | source | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$. |
| `hL.hess_lower` | `∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | source | Lower Hessian bound $\theta I_n \le D^2_{vv} L(y, v)$; `fderiv` is genuine by `hL.contDiff`. |
| `hL.hess_upper` | `∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | source | Upper Hessian bound $D^2_{vv} L(y, v) \le \theta^{-1} I_n$. |
| `T` | `{T : ℝ}` | source | Time horizon $T$. |
| `hT` | `(hT : 0 < T)` | source | Standing assumption $T > 0$ (line 39). |
| `C` | `{C : ℝ}` | source | Upper action bound $C$ (drops Tran's unnecessary $C > 0$ restriction). |
| `x` | `{x : ℕ → Euc n}` | source | Starting points $x_k = \gamma_k(0)$ of the lifted paths $\gamma_k(s) = \mathrm{path}\,x_k\,0\,\omega_k\,s$ in $\mathbb{R}^n$. (The unused terminal-point condition $\gamma_k(T) = x_1$ of Lemma D.3 is omitted, strengthening the theorem.) |
| `ω` | `{ω : ℕ → ℝ → Euc n}` | source | Velocities $\omega_k = \gamma_k'$. |
| `hω` | `(hω : ∀ k, Admissible 2 T 0 (ω k))` | source | Unfolds (`lean/PDEBase/Spec/Control/Action.lean:34–35`) to `MemLp (ω k) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T))`. Under `hL`, quadratic coercivity makes finite Lebesgue action equivalent to $\gamma_k' \in L^2(0, T)$, and this ensures `lagAction` is a genuine Bochner integral rather than Mathlib's `0` fallback. |
| `hC` | `(hC : ∀ k, lagAction L T (x k) (ω k) ≤ C)` | source | Uniform action bound $\int_0^T L(\gamma_k(s), \gamma_k'(s))\,ds \le C$ for all $k \in \mathbb{N}$. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statements

- **Constant and dependencies:** The conclusion produces one nonnegative constant `M : ℝ` quantified outside `∀ k`, `∀ B`, `∀ a`, `∀ b` (in the proof, $M = \sqrt{\max(\frac{4}{\theta}(C + KT), 0)}$ depends only on $L, \theta, T, C$). It uniformly bounds:
  1. `∫ s in (0 : ℝ)..T, ‖ω k s‖ ^ 2 ≤ M ^ 2`,
  2. `∫ s in B, ‖ω k s‖ ≤ M * (volume B).toReal ^ (1 / 2 : ℝ)` for every measurable `B ⊆ Ioc 0 T` (covering all Borel subsets of `[0, T]` up to the null point `{0}`),
  3. `‖path (x k) 0 (ω k) b - path (x k) 0 (ω k) a‖ ≤ M * |b - a| ^ (1 / 2 : ℝ)` for all `a, b ∈ Icc 0 T`,
  4. `EquiAbsolutelyContinuousOnInterval (fun k => path (x k) 0 (ω k)) 0 T`.
  This strictly strengthens Tran's conclusion by exposing the quantitative estimates proved at lines 170–175 alongside equi-absolute continuity.
- **Definitions in closure:**
  - `EquiAbsolutelyContinuousOnInterval` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:55–58`): uses Mathlib's `AbsolutelyContinuousOnInterval.disjWithin 0 T` (finite collections of pairwise disjoint half-open subintervals `uIoc` with endpoints in `uIcc 0 T`), asking for a single `δ > 0` for each `ε > 0` independent of `k`. This is the standard $\varepsilon$-$\delta$ definition of equi-absolute continuity on `[0, T]`.
  - `(volume B).toReal` for `B ⊆ Ioc 0 T`: since `0 < T`, `volume B ≤ ENNReal.ofReal T < ⊤`, so `.toReal` is never the `∞.toReal = 0` junk value.
  - All integrals (`lagAction`, `∫ ‖ω k s‖ ^ 2`, `∫ s in B, ‖ω k s‖`, and `path`) are of functions proved integrable from `hω` (`MemLp _ 2` on `Ioc 0 T`) and `hL`, so no Bochner `0` junk value occurs.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Satisfiable by $L(y, v) = \frac{1}{2}\|v\|^2$ ($\theta = 1$), $T = 1$, $x_k = 0$, $\omega_k = 0$, $C = 0$. The conclusion is non-trivial: dropping the uniform action bound `hC` allows sequences of $L^2$ velocities (e.g., $\omega_k(s) = k e_1$ on $[0, 1/k]$ and $0$ otherwise) whose paths are neither uniformly $1/2$-Hölder nor equi-absolutely continuous.
- **Challenge/implementation match:** `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean:35–44` matches `lean/PDEBase/Control/PeriodicActionCompactness.lean:509–518` and `Challenges/PDEBase/Control/PeriodicActionMinimizers.json:5`, re-exported through `PeriodicActionMinimizers` and `MinimizerRegularity`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-minimizers.tex`, lines 161–164 and 167–178, $\mathbb{R}^n$ lifts, $L^2$ velocities, and $\theta/4$ vs shrunk $\theta/2$), and vacuity check accurately match the Lean statement and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Periodic-Action-Equi-Absolute-Continuity` (the note links to `[[Equi-Absolutely-Continuous-Paths]]`, `[[Periodic-Lagrangian-Action]]`, `[[Periodic-Tonelli-Lagrangian]]`, and `[[Velocity-Path]]`).
