# Fidelity audit: `Fixed-Endpoint-Value-Lower-Semicontinuous`

Rechecked on 12 December 2026 against fingerprint `98b4dfa2be8e0b0472eaf8d2d0f87fc579cd1386df1f12dd16843c385cc2402f`: the signature of `PDEBase.Control.lowerSemicontinuous_fixedEndpointValue` (`Challenges/PDEBase/Control/PeriodicActionMinimizers.lean:76-78`, proved in `lean/PDEBase/Control/PeriodicActionMinimizers.lean:202-203`) is unchanged since `3c92f95e`. Commit `979493824` added the missing `[[Velocity-Path]]` link in `## Statement` (resolving the earlier `mfg.py coherence` warning), and commit `e557eff1c` added `IntervalIntegrable` to `fixedEndpointValue` (`PeriodicTonelli.lean:74-77`), which holds automatically under `IsPeriodicTonelli L θ` and `0 < T`. Every binder row and verdict remains PASS.

- **Note:** `vault/PDEBase/Control/Fixed-Endpoint-Value-Lower-Semicontinuous.md`
- **Lean declaration:** `PDEBase.Control.lowerSemicontinuous_fixedEndpointValue`
- **Challenge:** `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean` (lines 76–78) and `Challenges/PDEBase/Control/PeriodicActionMinimizers.json`
- **Implementation:** `lean/PDEBase/Control/PeriodicActionMinimizers.lean` (lines 202–233), re-exported by `PDEBase.Control.MinimizerRegularity`
- **Fingerprint:** `98b4dfa2be8e0b0472eaf8d2d0f87fc579cd1386df1f12dd16843c385cc2402f` (earlier audit at `3c92f95e`: `a7fc2774ee4c19b95e5026ab06302081fc3a2431ef9ae15b0b0315f83c3f5311`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix D, Lemma D.4 (`lem: V ls`, `appendix-minimizers.tex`, lines 121–123, proof lines 126–148), under standing assumption `\eqref{eq: L Tonelli}` (lines 19–25) and the fixed-endpoint value $V(x_0)$ of Lemma D.2 (lines 59–66).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-minimizers.tex` (lines 17–75 and 119–148):
- Standing assumption `\eqref{eq: L Tonelli}` (lines 19–25): $L : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfies $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ and there exists $\theta > 0$ such that $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for all $(y, v) \in \mathbb{T}^n \times \mathbb{R}^n$.
- Fixed $T > 0$ and $x_1 \in \mathbb{T}^n$ (line 39).
- Fixed-endpoint value function (lines 60–64):
  $$V(x_0) = \inf\left\{ \int_0^T L(\gamma(s), \gamma'(s))\,ds : \gamma \in \mathrm{AC}([0, T], \mathbb{T}^n),\ \gamma(0) = x_0,\ \gamma(T) = x_1 \right\}.$$
- **Lemma D.4 (`lem: V ls`, lines 121–123):** The function $V$ is lower semicontinuous in $\mathbb{T}^n$.

## Binder and hypothesis audit

Every binder of `lowerSemicontinuous_fixedEndpointValue` and every field of the project structure `PDEBase.Control.IsPeriodicTonelli` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:41–46`) is listed below:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{T}^n, \mathbb{R}^n$ (explicit Euclidean periodic-lift setting per section 14; includes $n = 0$, where `Euc 0` is a singleton and every function is lower semicontinuous). |
| `L` | `{L : Euc n → Euc n → ℝ}` | source | Lagrangian $L(y, v)$ lifted from $\mathbb{T}^n \times \mathbb{R}^n$ to $\mathbb{R}^n \times \mathbb{R}^n$ (`Euc n = EuclideanSpace ℝ (Fin n)`). |
| `θ` | `{θ : ℝ}` | source | Uniform convexity parameter $\theta$ of `\eqref{eq: L Tonelli}`. |
| `hL.theta_pos` | `0 < θ` | source | Positivity $\theta > 0$ in `\eqref{eq: L Tonelli}`. |
| `hL.periodic` | `∀ v, AnalysisBase.Domains.IsPeriodic (fun y => L y v)` | source | $\mathbb{Z}^n$-periodicity in $y$, encoding $L$ on $\mathbb{T}^n \times \mathbb{R}^n$. |
| `hL.contDiff` | `ContDiff ℝ 2 (Function.uncurry L)` | source | Regularity $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ in `\eqref{eq: L Tonelli}`. |
| `hL.hess_lower` | `∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | source | Lower Hessian bound $\theta I_n \le D^2_{vv} L(y, v)$ in `\eqref{eq: L Tonelli}` (genuine second derivative since `hL.contDiff` gives $C^2$). |
| `hL.hess_upper` | `∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | source | Upper Hessian bound $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ in `\eqref{eq: L Tonelli}`. |
| `T` | `{T : ℝ}` | source | Fixed time horizon $T$ (line 39). |
| `hT` | `(hT : 0 < T)` | source | Positivity $T > 0$ (line 39). |
| `x₁` | `(x₁ : Euc n)` | source | Fixed terminal point $x_1$, lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$ (explicit periodic-lift setting per section 14). |

No `excess` hypotheses appear.

## Constants, witnesses, definitions, and proof sketch for the $\mathbb{R}^n$-lift formulation

- **Constants and witnesses:** None; the conclusion is `LowerSemicontinuous fun x₀ => fixedEndpointValue L T x₀ x₁`.
- **Definitions and junk-value check:**
  - `PDEBase.Control.fixedEndpointValue L T x₀ x₁` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:74–77`) is `⨅ ω : {ω // Admissible 2 T 0 ω ∧ path x₀ 0 ω T = x₁ ∧ IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T}, lagAction L T x₀ ω.1`, where `Admissible 2 T 0 ω` is `MemLp ω 2 (volume.restrict (Ioc 0 T))` (`lean/PDEBase/Spec/Control/Action.lean:34–35`), `path x₀ 0 ω s = x₀ + ∫ σ in 0..s, ω σ` (`lean/PDEBase/Spec/Control/Path.lean:36`), and `lagAction L T x₀ ω = ∫ s in 0..T, L (path x₀ 0 ω s) (ω s)` (`PeriodicTonelli.lean:55–56`).
  - Under `hL : IsPeriodicTonelli L θ` and `hT : 0 < T`:
    1. By Taylor's theorem in $v$ and compactness of $\mathbb{T}^n$, $L$ satisfies uniform quadratic bounds $\frac{\theta}{2}\lVert v \rVert^2 - K_0 \le L(y, v) \le \frac{1}{2\theta}\lVert v \rVert^2 + K_0$.
    2. Hence every $\omega \in L^2((0, T])$ gives a continuous absolutely continuous curve `path x₀ 0 ω` (no junk integral in `path`), `s ↦ L (path x₀ 0 ω s) (ω s)` is integrable on `(0, T]` (no junk integral in `lagAction`), and any $\mathrm{AC}([0, T])$ curve with finite action necessarily has $\gamma' \in L^2((0, T])$, so minimizing over `Admissible 2 T 0` matches Tran's $\mathrm{AC}([0, T])$ class.
    3. The admissible subtype is nonempty (witnessed by constant velocity $\omega(s) = \frac{1}{T}(x_1 - x_0)$) and `lagAction L T x₀ ω ≥ -K_0 T`, so `⨅` is a genuine real infimum (never Lean's junk `0`).
  - Mathlib's `LowerSemicontinuous` is the standard topological definition, equivalent on $\mathbb{R}^n$ to $V(x_0) \le \liminf_{x \to x_0} V(x)$.
- **Independent proof sketch for the $\mathbb{R}^n$-lift version (section 14):**
  - Tran states Lemma D.4 for the torus value $V_{\mathbb{T}^n}([x_0]) = \inf_{k \in \mathbb{Z}^n} V_{\mathbb{R}^n}(x_0 + k, x_1)$; Lean proves lower semicontinuity of $x_0 \mapsto V_{\mathbb{R}^n}(x_0, x_1)$ on $\mathbb{R}^n$, which fixes lifts of both endpoints.
  - Proof of the $\mathbb{R}^n$ form: let $y_k \to x_0$ in $\mathbb{R}^n$ with $V_{\mathbb{R}^n}(y_k, x_1) \le c$. For each $k$, Lemma D.2 yields an $L^2$ velocity $\omega_k$ with $\gamma_k(0) = y_k$, $\gamma_k(T) = x_1$, and $\int_0^T L(\gamma_k, \omega_k)\,ds = V_{\mathbb{R}^n}(y_k, x_1) \le c$. By the quadratic lower bound on $L$, $\int_0^T \lVert \omega_k \rVert^2\,ds$ is uniformly bounded, so $\{\gamma_k\}$ is equi-Hölder-$1/2$ and bounded (since $\gamma_k(T) = x_1$). By Arzelà–Ascoli and weak $L^2$ compactness (reflexivity of $L^2$), a subsequence satisfies $\gamma_{k_j} \to \gamma$ uniformly on $[0, T]$ and $\omega_{k_j} \rightharpoonup \omega = \gamma'$ weakly in $L^2(0, T)$, with $\gamma(0) = x_0$ and $\gamma(T) = x_1$. By convexity of $L$ in $v$ and the linear bound on $D_v L$, $V_{\mathbb{R}^n}(x_0, x_1) \le \int_0^T L(\gamma, \omega)\,ds \le \liminf_{j \to \infty} \int_0^T L(\gamma_{k_j}, \omega_{k_j})\,ds \le c$.
  - Recovery of Tran's torus Lemma D.4: because $V_{\mathbb{R}^n}(y + k, x_1) \ge \frac{\theta}{4T}\lVert x_1 - y - k \rVert^2 - K_0 T \to +\infty$ as $\lVert k \rVert \to \infty$ locally uniformly in $y$, on any unit ball $B(x_0, 1)$ the torus value $V_{\mathbb{T}^n}([y])$ equals the minimum of $V_{\mathbb{R}^n}(y + k, x_1)$ over a finite set of $k \in \mathbb{Z}^n$, hence is lower semicontinuous. (Note: the note's Fidelity prose attributes this implication to lower semicontinuity and periodicity of $L$; quadratic coercivity of $V$ is also what reduces the lattice infimum to a local finite minimum.)

## Vacuity, prose, and coherence checks

- **Non-vacuity:** Satisfied by $L(y, v) = \frac{1}{2}\lVert v \rVert^2$ ($\theta = 1$), where $V(x_0) = \frac{1}{2T}\lVert x_1 - x_0 \rVert^2$.
- **Challenge/implementation match:** `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean:76–77` matches `lean/PDEBase/Control/PeriodicActionMinimizers.lean:202–203` and `Challenges/PDEBase/Control/PeriodicActionMinimizers.json`.
- **Vault note accuracy:** The statement (now linking `[[Velocity-Path]]`), why-it-matters, proof idea, fidelity section (`appendix-minimizers.tex`, lines 121–123, proof lines 126–148; explicit disclosure of the $\mathbb{R}^n$ lift vs torus infimum), and vacuity check accurately match the Lean theorem and Tran (2021).
- **Mechanical `mfg.py coherence` check:** `mfg.py coherence` reports `1336 notes, 0 problems` with zero mechanical warnings for `Fixed-Endpoint-Value-Lower-Semicontinuous` (the earlier missing `[[Velocity-Path]]` wikilink is fixed, and no zero-argument `Prop` appears in its closure).
