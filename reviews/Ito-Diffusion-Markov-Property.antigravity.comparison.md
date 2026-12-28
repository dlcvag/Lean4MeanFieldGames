Verdict: PASS

# Fidelity Audit: `Ito-Diffusion-Markov-Property`

- **Note:** `vault/AnalysisBase/Stochastic/Ito-Diffusion-Markov-Property.md`
- **Lean declarations:** `AnalysisBase.Stochastic.measurable_integral_comp_of_isSDESolution`, `AnalysisBase.Stochastic.condExp_comp_ae_eq_of_isSDESolution`, `AnalysisBase.Stochastic.condExp_natural_comp_ae_eq_of_isSDESolution`, `AnalysisBase.Stochastic.condExp_iSup_comap_comp_ae_eq_of_isSDESolution`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/DiffusionMarkovProperty.lean`
- **Specs:** `lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean`, `lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean`, `lean/AnalysisBase/Spec/Stochastic/StochasticDifferentialEquation.lean`
- **Source:** MR2001996 — B. Øksendal, *Stochastic Differential Equations* (6th ed., 2003), Definition 7.1.1, (7.1.4)–(7.1.5), Theorem 7.1.2, (7.1.8), and Remark, printed pp. 116–118.

## Premises first (from the source)

Before comparing the note or the Lean declarations, the source states:

- **Time-homogeneous Itô diffusion (Definition 7.1.1, p. 116):** $X_t(\omega) : [0, \infty) \times \Omega \to \mathbb{R}^n$ solves
  $$dX_t = b(X_t)\,dt + \sigma(X_t)\,dB_t, \qquad X_0 = x \in \mathbb{R}^n,$$
  where $B$ is an $m$-dimensional Brownian motion (jointly measurable with continuous paths from p. 15 on), and $b : \mathbb{R}^n \to \mathbb{R}^n$, $\sigma : \mathbb{R}^n \to \mathbb{R}^{n \times m}$ satisfy the Lipschitz condition (7.1.5):
  $$\lvert b(x) - b(y) \rvert + \lvert \sigma(x) - \sigma(y) \rvert \le D \lvert x - y \rvert, \qquad x, y \in \mathbb{R}^n,$$
  with Frobenius norm $\lvert \sigma \rvert^2 = \sum_{i,j} \lvert \sigma_{ij} \rvert^2$. (Measurability and linear growth follow from (7.1.5).)
- **Theorem 7.1.2 (p. 117):** Let $f : \mathbb{R}^n \to \mathbb{R}$ be a bounded Borel function. For all $t, h \ge 0$,
  $$E^x\bigl[f(X_{t+h}) \mid \mathcal{F}_t^{(m)}\bigr](\omega) = E^{X_t(\omega)}[f(X_h)] \qquad \text{a.s.}, \tag{7.1.8}$$
  where $\mathcal{F}_t^{(m)} = \sigma(B_r : r \le t)$ and $E^y[f(X_h)]$ means $E[f(X_h^y)]$ for the diffusion $X^y$ started at $y$, evaluated at $y = X_t(\omega)$.
- **Remark (p. 118):** Since $\mathcal{M}_t = \sigma(X_r : r \le t) \subseteq \mathcal{F}_t^{(m)}$ and $y \mapsto E^y[f(X_h)]$ is Borel measurable (used tacitly by the source so that $E^{X_t}[f(X_h)]$ is $\mathcal{M}_t$-measurable), (7.1.8) also holds with $\mathcal{M}_t$ in place of $\mathcal{F}_t^{(m)}$.

## Binder and hypothesis table

Covers all four declarations: (1) `measurable_integral_comp_of_isSDESolution`, (2) `condExp_comp_ae_eq_of_isSDESolution`, (3) `condExp_natural_comp_ae_eq_of_isSDESolution`, and (4) `condExp_iSup_comap_comp_ae_eq_of_isSDESolution`.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `{Ω' : Type*}` | typing | Universe-polymorphic sample space carrier types (`Ω'` in all four; `Ω` in (2)–(4)). |
| `{mΩ : MeasurableSpace Ω}`, `{mΩ' : MeasurableSpace Ω'}` | standing | Ambient $\sigma$-algebras on the probability spaces (`mΩ'` in all four; `mΩ` in (2)–(4)). |
| `{n m : ℕ}` | source | State dimension $n$ and Brownian motion dimension $m$ (all four). |
| `{b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}` | source | Time-homogeneous drift coefficient $b : \mathbb{R}^n \to \mathbb{R}^n$ (all four). |
| `{σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}` | source | Time-homogeneous diffusion coefficient $\sigma : \mathbb{R}^n \to \mathbb{R}^{n \times m}$ (all four). |
| `{D : ℝ}` | source | Lipschitz constant in (7.1.5) (all four). |
| `(hD : ∀ x y, ‖b x - b y‖ + Real.sqrt (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) ≤ D * ‖x - y‖)` | source | Global Lipschitz condition (7.1.5) with Frobenius norm on $\sigma$ (all four). |
| `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}` | source | Driving $m$-dimensional Brownian motion for $X$ ((2)–(4)). |
| `{ℱ : Filtration ℝ≥0 mΩ}` | standing | Ambient filtration for $B$ and $X$ ((2) and (4); specialized to `Filtration.natural B hBs` in (3)). |
| `{P : Measure Ω}` | standing | Probability measure for $X$ (`IsPreBrownianMotion.iIndepFun_coord` forces `IsProbabilityMeasure P`; (2)–(4)). |
| `(hB : IsFilteredPreBrownianMotion B ℱ P)` | source | $B$ is an $m$-dimensional Brownian motion for $\mathcal{F}$ started at $0$ ((2) and (4)); fields expanded below. |
| `(hB : IsPreBrownianMotion B 0 P)` | source | $B$ is an $m$-dimensional pre-Brownian motion started at $0$ ((3)); fields expanded below. |
| `(hBs : ∀ t, StronglyMeasurable (B t))` | typing | Required to form `Filtration.natural B hBs` ((3)). |
| `(hBm : Measurable (Function.uncurry B))` | standing | Joint measurability of $B$ from p. 15 on ((2)–(4)). |
| `(hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)` | standing | Almost surely continuous paths of $B$ from p. 15 on ((2)–(4)). |
| `{T : ℝ≥0}` | ruled (plan.md, section 14) | Finite horizon $T \ge 0$ with $t + h \le T$ ((2)–(4)), weakening the source's $[0, \infty)$ assumption; proof sketch: any global solution restricts directly to $[0, T]$. |
| `{x : EuclideanSpace ℝ (Fin n)}` | source | Initial state $X_0 = x \in \mathbb{R}^n$ ((2)–(4)). |
| `{X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}` | source | Diffusion process $X$ ((2)–(4)). |
| `(hX : IsSDESolution X (fun _ ↦ b) (fun _ ↦ σ) (fun _ ↦ x) B ... P T)` | source | $X$ solves (7.1.4) on $[0, T]$ from $x$ ((2)–(4)); fields expanded below. |
| `{B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)}` | source | Driving $m$-dimensional Brownian motion for the auxiliary family $Y^y$ (all four). |
| `{ℱ' : Filtration ℝ≥0 mΩ'}` | standing | Ambient filtration for $B'$ and $Y^y$ (all four). |
| `{P' : Measure Ω'}` | standing | Probability measure for $Y^y$ (forced by `hB'.iIndepFun_coord`; all four). |
| `(hB' : IsFilteredPreBrownianMotion B' ℱ' P')` | source | $B'$ is an $m$-dimensional Brownian motion for $\mathcal{F}'$ started at $0$ (all four); fields expanded below. |
| `(hBm' : Measurable (Function.uncurry B'))` | standing | Joint measurability of $B'$ ((2)–(4); omitted in (1) as unused). |
| `(hBc' : ∀ᵐ ω ∂P', Continuous fun t ↦ B' t ω)` | standing | Almost surely continuous paths of $B'$ ((2)–(4); omitted in (1) as unused). |
| `{T' : ℝ≥0}` | ruled (plan.md, section 14) | Finite horizon $T' \ge 0$ with $h \le T'$ (all four), weakening the source's $[0, \infty)$ assumption; any global family restricts to $[0, T']$. |
| `{Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}` | source | Family of solutions $Y^y$ started at $y \in \mathbb{R}^n$, expressing $E^y[f(X_h)] = E'[f(Y^y_h)]$ (all four). |
| `(hY : ∀ y, IsSDESolution (Y y) (fun _ ↦ b) (fun _ ↦ σ) (fun _ ↦ y) B' ℱ' P' T')` | source | Each $Y^y$ solves (7.1.4) on $[0, T']$ started at $y$ (all four); fields expanded below. |
| `{f : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Test function $f : \mathbb{R}^n \to \mathbb{R}$ (all four). |
| `(hf : Measurable f)` | source | $f$ is Borel measurable (all four). |
| `(hfb : ∃ M, ∀ y, abs(f y) ≤ M)` | source | $f$ is bounded (all four). |
| `{t : ℝ≥0}` | source | Conditioning time $t \ge 0$ ((2)–(4)). |
| `{h : ℝ≥0}` | source | Time increment $h \ge 0$ (all four). |
| `(ht : t + h ≤ T)` | ruled (plan.md, section 14) | Ensures $X_t$ and $X_{t+h}$ lie in the solution horizon $[0, T]$ ((2)–(4)). |
| `(hh : h ≤ T')` | ruled (plan.md, section 14) | Ensures $Y^y_h$ lies in the solution horizon $[0, T']$ (all four). |
| `IsPreBrownianMotion.isPreBrownianReal_coord` | source | Each coordinate of $B$ (or $B'$) is a real pre-Brownian motion started at $0$ (Definition 2.2.1 in form (2.2.15)). |
| `IsPreBrownianMotion.iIndepFun_coord` | source | Coordinate processes are independent (also forces `IsProbabilityMeasure`). |
| `IsFilteredPreBrownianMotion.adapted` | standing | $B$ (or $B'$) is adapted to $\mathcal{F}$ (or $\mathcal{F}'$). |
| `IsFilteredPreBrownianMotion.indep_sub` | source | Increments $B_t - B_s$ ($s \le t$) are independent of $\mathcal{F}_s$ (or $\mathcal{F}'_s$). |
| `IsSDESolution.measurable` | standing | Joint measurability of $(s, \omega) \mapsto X_s(\omega)$ (or $Y^y_s(\omega)$). |
| `IsSDESolution.adapted` | source | Adaptedness to the filtration, matching (5.2.4). |
| `IsSDESolution.ae_continuousOn` | standing | Almost every path is continuous on $[0, T]$ (or $[0, T']$). |
| `IsSDESolution.lintegral_sq_lt_top` | source | Square integrability $E \int_0^T \lvert X_s \rvert^2\,ds < \infty$, matching (5.2.5). |
| `IsSDESolution.measurable_drift` | standing | Joint measurability of each drift coordinate $b_i(X_s(\omega))$, required for the drift integral. |
| `IsSDESolution.adapted_drift` | standing | Adaptedness of each drift coordinate $b_i(X_s)$. |
| `IsSDESolution.ae_lintegral_drift_lt_top` | standing | Almost sure finiteness of $\int_0^T \lvert b_i(X_s) \rvert\,ds$ so the Bochner drift integral takes no junk value. |
| `IsSDESolution.mem_itoClassW` | standing | Each $\sigma_{ij}(X_s)$ lies in $\mathcal{W}(0, T)$ (Definition 3.3.2) so `itoIntegralW` takes no junk value. |
| `IsSDESolution.ae_eq` | source | Integrated SDE (5.2.3) holds almost surely for each $s \le T$ and each coordinate $i$. |

## Detailed comparison

1. **All four statements:**
   - `measurable_integral_comp_of_isSDESolution` proves Borel measurability of `y ↦ ∫ ω', f (Y y h ω') ∂P'`, which the source implicitly uses in the Remark on p. 118. It properly omits the unused `hBm'` and `hBc'`.
   - `condExp_comp_ae_eq_of_isSDESolution` states (7.1.8) for any filtration $\mathcal{F}$ for which $B$ is a Brownian motion, without adding null sets.
   - `condExp_natural_comp_ae_eq_of_isSDESolution` specializes $\mathcal{F}$ to `Filtration.natural B hBs`, which is the source's $\mathcal{F}_t^{(m)} = \sigma(B_r : r \le t)$.
   - `condExp_iSup_comap_comp_ae_eq_of_isSDESolution` replaces $\mathcal{F}_t$ by `⨆ r ≤ t, MeasurableSpace.comap (X r) inferInstance`, which is precisely $\mathcal{M}_t = \sigma(X_r : r \le t)$ from the Remark on p. 118.
2. **Edge cases and junk values:**
   - `D < 0`: if `n > 0`, `hD` is unsatisfiable (LHS $\ge 0 > D \|x - y\|$ for `x ≠ y`); if `n = 0`, `hD` holds trivially for all `D` and the conclusion holds trivially.
   - `m = 0`: `iIndepFun_coord` still implies `IsProbabilityMeasure P` and `IsProbabilityMeasure P'` (via Mathlib's `iIndepFun.isProbabilityMeasure`), so both theorems hold for deterministic ODEs.
   - `t = 0`, `h = 0`, `T = 0`, `T' = 0`: `Y y 0 =ᵐ[P'] y` gives `∫ ω', f (Y y 0 ω') ∂P' = f y` (measurable), and `P[f ∘ X_t | 𝒢_t] =ᵐ[P] f ∘ X_t` since `f ∘ X_t` is measurable for both `ℱ t` and `M_t`.
   - Boundedness and measurability of `f`, together with `IsProbabilityMeasure P` and `IsProbabilityMeasure P'`, ensure `f (Y y h ·)` and `f (X (t + h) ·)` are integrable, so neither the Bochner integral nor the conditional expectation takes a junk value.
   - Inside `IsSDESolution`, `ae_lintegral_drift_lt_top` and `mem_itoClassW` prevent junk values in the drift and stochastic integrals.
   - No `Classical.choose` is used to pick a law $Q^y$; the statement quantifies universally over any family `Y` of solutions on any space `(Ω', P')` (including `(Ω, P)` itself).
3. **Constants and witnesses:**
   - No existential constants or witnesses appear in any conclusion; each conclusion is an exact measurability assertion or a.e. equality.
4. **Coherence / Fidelity:**
   - All differences recorded in the vault note's `## Fidelity` section (explicit family `Y` instead of chosen laws $Q^y$, finite horizons `[0, T]` and `[0, T']`, general filtration and natural filtration without null sets, explicit measurability statement (1), deriving growth/measurability from (7.1.5)) accurately match the Lean statements. No `excess` hypotheses, no weakening of conclusions, no vacuity.
