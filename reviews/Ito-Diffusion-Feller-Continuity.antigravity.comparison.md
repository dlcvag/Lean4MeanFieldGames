Verdict: PASS

# Fidelity audit: `Ito-Diffusion-Feller-Continuity`

**Note:** `vault/AnalysisBase/Stochastic/Ito-Diffusion-Feller-Continuity.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.FellerContinuity`
**Declarations:** `AnalysisBase.Stochastic.lowerSemicontinuous_lintegral_comp_of_isItoDiffusion`, `AnalysisBase.Stochastic.continuous_integral_comp_apply_of_isItoDiffusion`
**Source:** Øksendal (6th edition, `MR2001996`), Lemma 8.1.4, printed p. 143.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Lemma 8.1.4 (printed p. 143):

- `X^y` (`y ∈ ℝ^n`) are time-homogeneous Itô diffusions `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `y` at time `0`, with Lipschitz coefficients `b`, `σ` and `m`-dimensional Brownian motion `B`.
- Fix `t ≥ 0` and let `u(x) = E^x[g(X_t)]`.
- Part a): if `g` is lower bounded and lower semicontinuous, then `u` is lower semicontinuous (with values in `(-∞, ∞]`).
- Part b): if `g` is bounded and continuous, then `u` is continuous (Feller continuity).

## Lean signatures reviewed

```lean
theorem lowerSemicontinuous_lintegral_comp_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hg : LowerSemicontinuous g) (t : ℝ≥0) :
    LowerSemicontinuous fun x ↦ ∫⁻ ω, g (X x t ω) ∂P

theorem continuous_integral_comp_apply_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : ∃ M, ∀ y, |g y| ≤ M) (t : ℝ≥0) :
    Continuous fun x ↦ ∫ ω, g (X x t ω) ∂P
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{n m : ℕ}` | source | State dimension `n` and Brownian dimension `m`. |
| `{b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}` | source | Drift coefficient `b`. |
| `{σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}` | source | Diffusion coefficient `σ`. |
| `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}` | source | `m`-dimensional Brownian motion. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `B` is Brownian motion and each `X y` is adapted. |
| `{P : Measure Ω}` | source | Probability measure (carried by `(hX y).brownian`). |
| `{X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}` | source | Family of diffusions `X^y` started at `y` at time `0` on one space (as in Øksendal's proof). |
| `IsItoDiffusion.exists_lipschitz` | source | (7.1.5): Lipschitz condition on `b` and `σ`. |
| `IsItoDiffusion.brownian`, `measurable_brownian`, `ae_continuous_brownian` | ruled (docs/SPEC_CHANGES.md) | Standard specification fields for `B` in `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean`. |
| `IsItoDiffusion.measurable`, `adapted`, `ae_continuousOn`, `lintegral_sq_lt_top` | standing | (5.2.4)–(5.2.5) and a.s. path continuity on `[0, ∞)`. |
| `IsItoDiffusion.ae_eq` | source | Integrated SDE (7.1.4) started at `y` at time `0`. |
| `{g : ... → ℝ≥0∞}` `(hg : LowerSemicontinuous g)` (thm 1) | source | Nonnegative lower semicontinuous `g` (which is automatically Borel measurable; real `g ≥ -C` reduces to `g + C ≥ 0`). |
| `{g : ... → ℝ}` `(hg : Continuous g)` `(hgb : ∃ M, ∀ y, abs (g y) ≤ M)` (thm 2) | source | Bounded continuous `g : ℝ^n → ℝ`. |
| `(t : ℝ≥0)` | source | Fixed time `t ≥ 0`. |

## Conclusion, edge cases, and junk values

- **Nonnegative `ℝ≥0∞` in thm 1:** Lower semicontinuity implies Borel measurability, so `ω ↦ g (X x t ω)` is measurable. Using `∫⁻` handles infinite expectations natively with no Bochner junk values. Any lower-bounded real `g ≥ -C` shifts by `+C` to a nonnegative lower semicontinuous function.
- **Bounded continuous `g` in thm 2:** `g (X x t ω)` is measurable and bounded by `M`, hence integrable for every `x` (no Bochner junk value).
- **Edge case `t = 0`:** `X x 0 =ᵐ x`, so `u(x) = g(x)`, which is lower semicontinuous / continuous by hypothesis.
- **Dimension `n = 0`:** Domain is subsingleton, so both conclusions hold trivially.
- **Witness dependence:** No existential witnesses or constants appear.

## Fidelity section check

The note's Fidelity section accurately explains the `ℝ≥0∞` formulation of part 1, the common probability space for `X^y`, and the convergence-in-distribution proof route for part 2.

## Verdict

PASS. Both theorems faithfully formalize Øksendal's Lemma 8.1.4.
