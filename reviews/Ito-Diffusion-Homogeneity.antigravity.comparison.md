Verdict: PASS

# Fidelity audit: `Ito-Diffusion-Homogeneity`

**Note:** `vault/AnalysisBase/Stochastic/Ito-Diffusion-Homogeneity.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoDiffusion`
**Declarations:** `AnalysisBase.Stochastic.exists_isItoDiffusion`, `AnalysisBase.Stochastic.ae_eq_of_isItoDiffusion`, `AnalysisBase.Stochastic.exists_isItoDiffusion_shift`, `AnalysisBase.Stochastic.map_eq_map_of_isItoDiffusion`, `AnalysisBase.Stochastic.condExp_comp_ae_eq_of_isItoDiffusion`
**Source:** Øksendal (6th edition, `MR2001996`), Section 7.1, (7.1.5)–(7.1.8), Theorem 7.1.2, printed pp. 115–117.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Section 7.1 (after Definition 7.1.1, printed pp. 115–117):

- Time-independent coefficients `b : ℝ^n → ℝ^n` and `σ : ℝ^n → ℝ^{n×m}` satisfying the Lipschitz condition (7.1.5): `‖b(x) - b(y)‖ + ‖σ(x) - σ(y)‖ ≤ D ‖x - y‖`.
- `B` is an `m`-dimensional Brownian motion (jointly measurable, a.s. continuous paths) on a probability space `(Ω, ℱ, P)`.
- For every `s ≥ 0` and `x ∈ ℝ^n`, there is a unique solution `X^{s,x}` of `dX_t = b(X_t) dt + σ(X_t) dB_t`, `t ≥ s`, `X_s = x` (referring to Theorem 5.2.1).
- **(7.1.6):** `v ↦ X^{s,x}_{s+v}` solves the same equation started at `x` at time `0` driven by `B̃_v = B_{s+v} - B_s`.
- **Time-homogeneity:** `{X^{s,x}_{s+h}}_{h ≥ 0}` and `{X^{s',x}_{s'+h}}_{h ≥ 0}` have the same finite-dimensional distributions (equivalently the same law on the path space `ℝ≥0 → ℝ^n` with the product σ-algebra).
- **Theorem 7.1.2 (7.1.8):** For bounded Borel `f` and `t, h ≥ 0`, `E[f(X_{t+h}) | ℱ_t](ω) = E^{X_t(ω)}[f(X_h)]` a.s.

## Lean signatures reviewed

All 5 declarations in `Challenges/AnalysisBase/Stochastic/ItoDiffusion.lean`:

- `exists_isItoDiffusion`: given `hD`, `hB : IsFilteredPreBrownianMotion B ℱ P`, `hBm`, `hBc`, `s : ℝ≥0`, `x : EuclideanSpace ℝ (Fin n)`, concludes `∃ X, IsItoDiffusion X b σ s x B ℱ P`.
- `ae_eq_of_isItoDiffusion`: given `hX`, `hX'` for the same `b, σ, s, x, B, ℱ, P`, concludes `∀ᵐ ω ∂P, ∀ t ≥ s, X t ω = X' t ω`.
- `exists_isItoDiffusion_shift`: given `hX : IsItoDiffusion X b σ s x B ℱ P`, concludes `∃ 𝒢, (∀ v, 𝒢 v = ℱ (s + v)) ∧ IsItoDiffusion (fun v ω ↦ X (s + v) ω) b σ 0 x (fun v ω ↦ B (s + v) ω - B s ω) 𝒢 P`.
- `map_eq_map_of_isItoDiffusion`: given `hX` (at `s`, on `Ω, P`) and `hX'` (at `s'`, on `Ω', P'`) with the same `b, σ, x`, concludes `P.map (fun ω h ↦ X (s + h) ω) = P'.map (fun ω h ↦ X' (s' + h) ω)`.
- `condExp_comp_ae_eq_of_isItoDiffusion`: given `hX` (at `0`, `x`), `hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P'`, `hf : Measurable f`, `hfb : ∃ M, ∀ y, |f y| ≤ M`, `t h : ℝ≥0`, concludes `P[fun ω ↦ f (X (t + h) ω) | ℱ t] =ᵐ[P] fun ω ↦ ∫ ω', f (Y (X t ω) h ω') ∂P'`.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω Ω' : Type*} {mΩ mΩ' : MeasurableSpace Ω}` | typing | Ambient sample spaces and σ-algebras. |
| `{n m : ℕ}` | source | State dimension `n` and Brownian dimension `m`. |
| `{b}`, `{σ}` | source | Drift and diffusion coefficients. |
| `{D : ℝ}` `(hD : ∀ x y, ‖b x - b y‖ + √(...) ≤ D * ‖x - y‖)` (thm 1) | source | Lipschitz condition (7.1.5). |
| `{B}`, `{B'}` | source | `m`-dimensional Brownian motions. |
| `{ℱ}`, `{ℱ'}` | ruled (docs/SPEC_CHANGES.md) | Any filtrations for which `B`, `B'` are Brownian motions and the diffusions are adapted. |
| `{P}`, `{P'}` | source | Probability measures (carried by `hB` / `hX.brownian` / `(hY y).brownian`). |
| `hB : IsFilteredPreBrownianMotion B ℱ P` (`toIsPreBrownianMotion`, `adapted`, `indep_sub`) (thm 1) | ruled (docs/SPEC_CHANGES.md) | Standard specification in `lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean`. |
| `hBm : Measurable (Function.uncurry B)` (thm 1) | standing | Joint measurability of `B` (Øksendal p. 15). |
| `hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω` (thm 1) | ruled (docs/SPEC_CHANGES.md) | Almost-sure path continuity of `B` (Øksendal p. 15; ST4). |
| `s`, `s' : ℝ≥0`, `x : EuclideanSpace ℝ (Fin n)` | source | Starting times and starting point. |
| `hX`, `hX'`, `hY` (`IsItoDiffusion`: `exists_lipschitz`, `brownian`, `measurable_brownian`, `ae_continuous_brownian`, `measurable`, `adapted`, `ae_continuousOn`, `lintegral_sq_lt_top`, `ae_eq`) | ruled (docs/SPEC_CHANGES.md) | Standard specification in `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean` for (7.1.4)–(7.1.5) and (5.2.4)–(5.2.5). |
| `hf : Measurable f`, `hfb : ∃ M, ∀ y, abs (f y) ≤ M`, `t h : ℝ≥0` (thm 5) | source | Bounded Borel function `f` and times `t, h ≥ 0` in (7.1.8). |

## Conclusion, edge cases, and junk values

- **Existence and uniqueness (thms 1–2):** Extend Theorem 5.2.1 from `[0, N]` to `[s, ∞)`. Note `hD` allows any real `D`; when `n = 0` or `b, σ` are constant, `D = 0` works; if `D < 0` and `x ≠ y` exist then `hD` is vacuously unsatisfiable. Uniqueness is pathwise for all `t ≥ s` simultaneously, almost surely.
- **Shift (thm 3):** Uses `∃ 𝒢, (∀ v, 𝒢 v = ℱ (s + v)) ∧ ...` because a filtration is determined by its σ-algebras and no separate spec definition is needed.
- **Time-homogeneity (thm 4):** Generalizes the book's `s' = 0` on one space to arbitrary `s, s'` on possibly different probability spaces. The law on `ℝ≥0 → ℝ^n` with the product σ-algebra is uniquely determined by finite-dimensional distributions.
- **Markov property (thm 5):** `E^y[f(X_h)]` is written out using any family `Y y` on `(Ω', P')` (which exists by thm 1). Boundedness and measurability of `f` ensure no Bochner or `condExp` junk values.
- **Witness dependence:** `X` in thm 1 depends on `b, σ, s, x, B, ℱ, P`. `𝒢` in thm 3 is uniquely fixed by `∀ v, 𝒢 v = ℱ (s + v)`.

## Fidelity section check

The note's Fidelity section accurately documents the `[s, ∞)` domain, the existential naming `𝒢` in thm 3, the generalization to `s, s'` on two spaces in thm 4, the `Y^y` encoding of `E^y` in thm 5, and the omission of the `Q^x`/`E^x` notation.

## Verdict

PASS. All five theorems faithfully formalize Øksendal's Section 7.1 results.
