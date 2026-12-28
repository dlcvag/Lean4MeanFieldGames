# Fidelity audit: `Periodic-Action-Fixed-Endpoint-Minimizer`

- **Note:** `vault/PDEBase/Control/Periodic-Action-Fixed-Endpoint-Minimizer.md`
- **Lean declaration:** `PDEBase.Control.exists_minimizer_fixedEndpoints`
- **Challenge:** `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean` (lines 64–72) and `Challenges/PDEBase/Control/PeriodicActionMinimizers.json`
- **Implementation:** `lean/PDEBase/Control/PeriodicActionMinimizers.lean` (lines 162–195), re-exported via `lean/PDEBase/Control/MinimizerRegularity.lean`
- **Fingerprint:** `b878d6baf93792f9f5eeb1ecc5ca73f020a0b749664fed1ce69e45c2e5a47362`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix D, Lemma D.2 (`lem: existence of minimizers with fixed endpoints`, `appendix-minimizers.tex`, lines 59–66; proof lines 100–117), under the standing setup of lines 17–39.

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-minimizers.tex` (lines 17–39, 59–66):
- **Standing assumptions (lines 17–25, 39):** Dimension $n$, periodic Tonelli Lagrangian $L : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfying `\eqref{eq: L Tonelli}` ($L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ and $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$), fixed $T > 0$, and fixed $x_1 \in \mathbb{T}^n$ (used without re-introduction in Lemma D.2; `paper_registry/misprints/Tran2021.md`, no. 20).
- **Lemma D.2 (lines 59–66):** Fix $x_0 \in \mathbb{T}^n$ and define
  $$V(x_0) = \inf\left\{ \int_0^T L(\gamma(s), \gamma'(s))\,ds : \gamma \in \mathrm{AC}([0, T], \mathbb{T}^n),\ \gamma(0) = x_0,\ \gamma(T) = x_1 \right\}.$$
  Then there is a minimizer for $V(x_0)$: an absolutely continuous path $\gamma$ from $x_0$ to $x_1$ in time $T$ whose action attains the infimum $V(x_0)$.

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
| `T` | `{T : ℝ}` | source | Fixed time horizon $T$. |
| `hT` | `(hT : 0 < T)` | source | Standing assumption $T > 0$ (line 39). |
| `x₀` | `(x₀ : Euc n)` | source | Fixed initial endpoint $x_0$, lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$. |
| `x₁` | `(x₁ : Euc n)` | source | Fixed terminal endpoint $x_1$ (standing at line 39, implicit in Lemma D.2, misprint 20), lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statements

- **Witness and dependencies:** The conclusion produces `ω : ℝ → Euc n` (depending on `L`, `T`, `x₀`, `x₁`) such that `Admissible 2 T 0 ω`, `path x₀ 0 ω T = x₁`, and `∀ ω', Admissible 2 T 0 ω' → path x₀ 0 ω' T = x₁ → lagAction L T x₀ ω ≤ lagAction L T x₀ ω'`. This matches Lemma D.2's quantifiers and immediately gives attainment of `fixedEndpointValue L T x₀ x₁`.
- **Definitions and $\mathbb{R}^n$-lift vs torus comparison:**
  - `Admissible 2 T 0 ω` (`lean/PDEBase/Spec/Control/Action.lean:34–35`) requires `MemLp ω 2 (volume.restrict (Ioc 0 T))`. Under `IsPeriodicTonelli L θ`, quadratic coercivity makes finite Lebesgue action equivalent to $\gamma' \in L^2(0, T)$, so minimizing over `Admissible 2 T 0` agrees with minimizing over $\mathrm{AC}([0, T])$ and guarantees genuine integrability in `path` and `lagAction` (no Bochner `0` junk value).
  - Fixing lifts $x_0, x_1 \in \mathbb{R}^n$ minimizes in a single homotopy class (winding number) of paths on $\mathbb{T}^n$. The torus value is $V_{\mathbb{T}^n}([x_0]) = \inf_{k \in \mathbb{Z}^n} V_{\mathbb{R}^n}(x_0 + k, x_1)$; by quadratic coercivity $V_{\mathbb{R}^n}(x_0 + k, x_1) \ge \frac{\theta}{4T}\lVert x_1 - x_0 - k \rVert^2 - K T \to +\infty$ as $\lVert k \rVert \to \infty$, only finitely many lattice shifts $k \in \mathbb{Z}^n$ compete, so minimizing over those shifts and applying `exists_minimizer_fixedEndpoints` immediately yields a torus minimizer, while Theorem D.1 (`exists_minimizer_initialCost`) minimizes over all starting points $x_0 \in \mathbb{R}^n$ directly.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Satisfiable by $L(y, v) = \frac{1}{2}\|v\|^2$ ($\theta = 1$), $T = 1$, where the constant velocity $\omega(s) = x_1 - x_0$ minimizes the action. Non-trivial: dropping coercivity (e.g., $L(y, v) = (1 + \|v\|^2)^{-1}$ with $T = 1$, $x_0 = x_1 = 0$) gives infimum action $0$ with no minimizer, and dropping convexity in $v$ (e.g., $L(y, v) = (\|v\|^2 - 1)^2 + \sin^2(\pi y_1)$ with $T = 1$, $x_0 = x_1 = 0$) likewise fails attainment.
- **Challenge/implementation match:** `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean:67–72` matches `lean/PDEBase/Control/PeriodicActionMinimizers.lean:165–169` and `Challenges/PDEBase/Control/PeriodicActionMinimizers.json:7`, re-exported via `MinimizerRegularity`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-minimizers.tex`, lines 59–66 and 100–117, misprint 20, $\mathbb{R}^n$-lift vs torus comparison, $L^2$ velocities), and vacuity check accurately match the Lean statement and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Periodic-Action-Fixed-Endpoint-Minimizer` (the note links to `[[Periodic-Tonelli-Lagrangian]]`, `[[Velocity-Path]]`, `[[Periodic-Lagrangian-Action]]`, and `[[Fixed-Endpoint-Value]]`).
