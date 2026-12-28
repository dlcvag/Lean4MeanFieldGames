Verdict: PASS

# Fidelity audit: `Feynman-Kac-Formula`

**Note:** `vault/AnalysisBase/Stochastic/Feynman-Kac-Formula.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.FeynmanKac`
**Declarations:** `AnalysisBase.Stochastic.feynman_kac_of_isItoDiffusion`
**Source:** Øksendal (6th edition, `MR2001996`), Theorem 8.2.1 a), (8.2.1)–(8.2.3).
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Theorem 8.2.1 a) (The Feynman–Kac formula):

- `X` is a time-homogeneous Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` in `ℝ^n` started at any `y ∈ ℝ^n` at time `0`, with Lipschitz coefficients `b`, `σ`, `m`-dimensional Brownian motion `B`, and generator `A` (which agrees with `L = diffusionOperator b σ` on `C_0^2(ℝ^n)` by Theorem 7.3.3).
- `f ∈ C_0^2(ℝ^n)` (`C^2` with compact support).
- `q ∈ C(ℝ^n)` is continuous and bounded below (`∃ C ∈ ℝ, ∀ y, C ≤ q(y)`).
- Define `v(t, y) = E^y[exp(-∫_0^t q(X_s) ds) f(X_t)]` (8.2.1).
- Conclusion of part a):
  - `v(0, x) = f(x)` for all `x ∈ ℝ^n` (8.2.3).
  - For all `t > 0` and `x ∈ ℝ^n` (and right-hand derivative at `t = 0`), `v(t, ·) ∈ D_A(x)` and `∂v/∂t = A v - q v` at `(t, x)` (8.2.2).
- Part b) (uniqueness for bounded `C^{1,2}` solutions of (8.2.2)–(8.2.3)) is outside the scope of this challenge and is explicitly disclosed in the note's Fidelity section.

## Lean signature reviewed

```lean
theorem feynman_kac_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : Continuous q) (hqb : ∃ C, ∀ y, C ≤ q y) {v : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ t y, v t y =
      ∫ ω, Real.exp (-∫ s, q (X y s ω) ∂(timeVolume 0 t)) * f (X y t ω) ∂P) :
    (∀ x, v 0 x = f x) ∧ ∀ t x, ∃ a : ℝ,
      a - q x * v t x = ∫ ω, Real.exp (-∫ s, q (X x s ω) ∂(timeVolume 0 t)) *
          (diffusionOperator b σ f (X x t ω) - q (X x t ω) * f (X x t ω)) ∂P ∧
        HasGeneratorAt (X x) P (v t) x a ∧
        HasDerivWithinAt (fun s : ℝ ↦ v s.toNNReal x) (a - q x * v t x) (Set.Ici 0) t
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{n m : ℕ}` | source | State dimension `n` and Brownian dimension `m`. |
| `{b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}` | source | Drift coefficient of the Itô diffusion. |
| `{σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}` | source | Diffusion coefficient of the Itô diffusion. |
| `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}` | source | `m`-dimensional Brownian motion driving the diffusion. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `B` is Brownian motion and each `X y` is adapted. |
| `{P : Measure Ω}` | source | Probability measure (carried by `(hX y).brownian`). |
| `{X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}` | source | Family of diffusions `X^y` started at each `y ∈ ℝ^n` at time `0`. |
| `hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P` (`exists_lipschitz`) | source | (7.1.5): Lipschitz condition on `b` and `σ`. |
| `IsItoDiffusion.brownian`, `measurable_brownian`, `ae_continuous_brownian` | ruled (docs/SPEC_CHANGES.md) | Standard specification fields for `B` in `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean`. |
| `IsItoDiffusion.measurable`, `adapted`, `ae_continuousOn`, `lintegral_sq_lt_top` | standing | (5.2.4)–(5.2.5) and a.s. path continuity on `[0, ∞)`. |
| `IsItoDiffusion.ae_eq` | source | Integrated SDE (7.1.4) started at `y` at time `0`. |
| `{f : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Initial datum `f`. |
| `(hf : ContDiff ℝ 2 f)` | source | `f ∈ C^2(ℝ^n)`. |
| `(hfc : HasCompactSupport f)` | source | Compact support condition `f ∈ C_0^2(ℝ^n)`. |
| `{q : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Potential/killing rate `q`. |
| `(hq : Continuous q)` | source | `q ∈ C(ℝ^n)`. |
| `(hqb : ∃ C, ∀ y, C ≤ q y)` | source | `q` is bounded below. |
| `{v : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Function `v(t, y)` defined in (8.2.1). |
| `(hv : ∀ t y, v t y = ...)` | source | Definition (8.2.1) of `v(t, y)`. |

## Conclusion, edge cases, and junk values

- **Inner time integral:** For a.e. `ω`, `s ↦ X y s ω` is continuous on `[0, t]`, and `q` is continuous, so `s ↦ q (X y s ω)` is continuous on compact `[0, t]` and therefore integrable against `timeVolume 0 t` (no junk value).
- **Outer expectation:** Since `q ≥ C`, `0 ≤ exp(-∫_0^t q(X_s) ds) ≤ exp(-C t)`. Together with compact support (hence boundedness) of `f`, `q * f`, and `diffusionOperator b σ f` (since `b`, `σ` are continuous), both `v(t, y)` and the expectation of `exp(-∫_0^t q(X_s) ds) (L f - q f)(X_t)` are Bochner integrals of integrable functions (no junk values).
- **Time derivative:** `HasDerivWithinAt (fun s : ℝ ↦ v s.toNNReal x) (a - q x * v t x) (Set.Ici 0) t` gives the usual two-sided derivative for `t > 0` and the right-hand derivative at `t = 0`.
- **Generator:** `HasGeneratorAt (X x) P (v t) x a` explicitly includes `eventually_integrable` and the right-hand limit `(E[v(t, X_r)] - v(t, x)) / r → a` as `r ↓ 0`, so no junk-value limit occurs.
- **Initial condition:** At `t = 0`, `timeVolume 0 0 = 0`, `exp 0 = 1`, and `X 0 x =ᵐ x`, so `v 0 x = f x` holds (8.2.3).
- **Witness dependence:** The existential `∃ a : ℝ` depends on `t` and `x` and is uniquely determined by `HasGeneratorAt (X x) P (v t) x a`. The equality `a - q x * v t x = E^x[exp(-∫_0^t q(X_s) ds)(L f(X_t) - q(X_t) f(X_t))]` matches the book's proof and prevents trivializing `a`.

## Fidelity section check

The note's Fidelity section accurately documents the omission of part b), the use of `IsItoDiffusion`, `diffusionOperator`, `HasGeneratorAt`, and `HasDerivWithinAt` on `[0, ∞)`.

## Verdict

PASS. `feynman_kac_of_isItoDiffusion` faithfully formalizes Øksendal's Theorem 8.2.1 a).
