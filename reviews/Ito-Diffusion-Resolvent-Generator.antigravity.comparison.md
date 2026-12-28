Verdict: PASS

# Fidelity audit: `Ito-Diffusion-Resolvent-Generator`

**Note:** `vault/AnalysisBase/Stochastic/Ito-Diffusion-Resolvent-Generator.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.DiffusionResolvent`
**Declarations:** `AnalysisBase.Stochastic.continuous_diffusionResolvent`, `AnalysisBase.Stochastic.diffusionResolvent_mul_sub_diffusionOperator`, `AnalysisBase.Stochastic.hasGeneratorAt_diffusionResolvent`
**Source:** Øksendal (6th edition, `MR2001996`), Lemma 8.1.3 (printed p. 143) and Theorem 8.1.5 (printed p. 144).
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Section 8.1 (printed pp. 143–144):

- `X` is a time-homogeneous Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` in `ℝ^n` with generator `A` (`A f = L f` on `C_0^2(ℝ^n)` by Theorem 7.3.3).
- `α > 0`, and `R_α g(x) = E^x[∫_0^∞ e^{-αt} g(X_t) dt]` (Definition 8.1.2, (8.1.7)).
- **Lemma 8.1.3:** For `g ∈ C_b(ℝ^n)` (with `|g| ≤ M`), `R_α g` is continuous and bounded (by `M / α`).
- **Theorem 8.1.5 a):** For `f ∈ C_0^2(ℝ^n)` and `α > 0`, `R_α (α - A) f = f`.
- **Theorem 8.1.5 b):** For `g ∈ C_b(ℝ^n)` and `α > 0`, `R_α g ∈ D_A` and `(α - A) R_α g = g`, i.e., `A (R_α g)(x) = α R_α g(x) - g(x)` for all `x`.

## Lean signatures reviewed

```lean
theorem continuous_diffusionResolvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M) {α : ℝ} (hα : 0 < α) :
    Continuous (diffusionResolvent X P α g) ∧ ∀ x, |diffusionResolvent X P α g x| ≤ M / α

theorem diffusionResolvent_mul_sub_diffusionOperator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {α : ℝ} (hα : 0 < α) :
    diffusionResolvent X P α (fun y ↦ α * f y - diffusionOperator b σ f y) = f

theorem hasGeneratorAt_diffusionResolvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : ∃ M, ∀ y, |g y| ≤ M) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGeneratorAt (X x) P (diffusionResolvent X P α g) x
      (α * diffusionResolvent X P α g x - g x)
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{n m : ℕ}` | source | State dimension `n` and Brownian dimension `m`. |
| `{b}`, `{σ}`, `{B}` | source | Drift, diffusion coefficient, and `m`-dimensional Brownian motion. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `B` is Brownian motion and each `X y` is adapted. |
| `{P : Measure Ω}` | source | Probability measure (carried by `(hX y).brownian`). |
| `{X}`, `hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P` (`exists_lipschitz`, `brownian`, `measurable_brownian`, `ae_continuous_brownian`, `measurable`, `adapted`, `ae_continuousOn`, `lintegral_sq_lt_top`, `ae_eq`) | ruled (docs/SPEC_CHANGES.md) | Family of Itô diffusions started at each `y ∈ ℝ^n` on one space (`lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean`). |
| `{g}` `(hg : Continuous g)` `(hgM : ∀ y, abs (g y) ≤ M)` / `(hgb : ∃ M, ∀ y, abs (g y) ≤ M)` (thms 1, 3) | source | Bounded continuous `g ∈ C_b(ℝ^n)`. |
| `{M : ℝ}` (thm 1) | source | Bound on `g`; automatically `0 ≤ M` since `0 ∈ EuclideanSpace ℝ (Fin n)`. |
| `{f}` `(hf : ContDiff ℝ 2 f)` `(hfc : HasCompactSupport f)` (thm 2) | source | `f ∈ C_0^2(ℝ^n)`. |
| `{α : ℝ}` `(hα : 0 < α)` | source | Discount rate `α > 0`. |
| `(x : EuclideanSpace ℝ (Fin n))` (thm 3) | source | Evaluation point `x ∈ ℝ^n`. |

## Conclusion, edge cases, and junk values

- **Integrability of `diffusionResolvent`:** For `α > 0` and bounded continuous `g` (`|g| ≤ M`), `t ↦ e^{-αt} g(X x t.toNNReal ω)` is continuous a.s. and bounded by `M e^{-αt}`, which is integrable on `(0, ∞)` with integral `M / α`. So both the inner and outer Bochner integrals are genuine integrals with no junk values.
- **Left inverse (thm 2):** Since `b` and `σ` are Lipschitz (hence continuous) and `f ∈ C_0^2`, `α * f - diffusionOperator b σ f` is continuous and compactly supported, hence bounded. So `diffusionResolvent` takes no junk value, and equality holds everywhere as functions (`= f`).
- **Right inverse (thm 3):** By thm 1, `diffusionResolvent X P α g` is continuous and bounded by `M / α`, so `HasGeneratorAt.eventually_integrable` holds for every `t > 0`. The conclusion matches `(α - A) R_α g = g` pointwise at every `x`.
- **Witness dependence:** No existential witnesses in conclusions.

## Fidelity section check

The note's Fidelity section accurately documents the explicit bound `M / α`, the use of `diffusionOperator b σ f`, `HasGeneratorAt`, and the common probability space for `X^y`.

## Verdict

PASS. All three theorems faithfully formalize Øksendal's Lemma 8.1.3 and Theorem 8.1.5.
