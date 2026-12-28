Verdict: PASS
Rechecked on 20 December 2026; both targets now assume `hτ : ∀ y ∈ D, ∀ᵐ ω ∂P, firstExitTime D 0 (fun t ↦ X y t ω) ≠ ⊤` (restoring the book's universal hypothesis per ST10, `docs/SPEC_CHANGES.md`, 20 Dec 2026, eliminating `untopA` at `⊤` on `D`), with `{x}` moved after `hτ`. Target 2's `HasCharacteristicOperatorAt` conclusion also includes ST8 (`lintegral_firstExitTime_pos`) and ST10 (`ae_firstExitTime_ne_top`).

# Fidelity audit: `Ito-Diffusion-Harmonic-Extension`

**Note:** `vault/AnalysisBase/Stochastic/Ito-Diffusion-Harmonic-Extension.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.HarmonicExtension`
**Declarations:** `AnalysisBase.Stochastic.integral_harmonicExtension_comp_firstExitTime`, `AnalysisBase.Stochastic.hasCharacteristicOperatorAt_harmonicExtension`
**Source:** Øksendal (6th edition, `MR2001996`), Example 7.5.6, printed p. 131.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Example 7.5.6 (printed p. 131):

- `X` is a time-homogeneous Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` in `ℝ^n`.
- `D ⊂ ℝ^n` is open with `τ_D < ∞` a.s. `Q^x` (for the starting point `x ∈ D`).
- `φ` is a bounded measurable function on `∂D` (equivalently extended by `0` to a bounded Borel function on `ℝ^n`, since exits from open `D` lie on `∂D`).
- `φ̃(y) = E^y[φ(X_{τ_D})]` for `y ∈ D`.
- Conclusions:
  1. For every open `U` with `x ∈ U` and `U ⊂⊂ D` (here `closure U ⊆ D`), `E^x[φ̃(X_{τ_U})] = φ̃(x)`.
  2. `𝒜 φ̃(x) = 0` for `x ∈ D`, without assuming continuity of `φ̃`.

## Lean signatures reviewed

```lean
theorem integral_harmonicExtension_comp_firstExitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Measurable φ) (hφb : ∃ M, ∀ y, |φ y| ≤ M)
    {φ' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ' : ∀ y ∈ D, φ' y = ∫ ω, φ (X y (firstExitTime D 0 fun t ↦ X y t ω).untopA ω) ∂P)
    (hτ : ∀ y ∈ D, ∀ᵐ ω ∂P, firstExitTime D 0 (fun t ↦ X y t ω) ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUD : closure U ⊆ D) (hx : x ∈ U) :
    Integrable (fun ω ↦ φ' (X x (firstExitTime U 0 fun t ↦ X x t ω).untopA ω)) P ∧
      ∫ ω, φ' (X x (firstExitTime U 0 fun t ↦ X x t ω).untopA ω) ∂P = φ' x

theorem hasCharacteristicOperatorAt_harmonicExtension {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Measurable φ) (hφb : ∃ M, ∀ y, |φ y| ≤ M)
    {φ' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ' : ∀ y ∈ D, φ' y = ∫ ω, φ (X y (firstExitTime D 0 fun t ↦ X y t ω).untopA ω) ∂P)
    (hτ : ∀ y ∈ D, ∀ᵐ ω ∂P, firstExitTime D 0 (fun t ↦ X y t ω) ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    HasCharacteristicOperatorAt (X x) P φ' x 0
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{n m : ℕ}` | source | State dimension `n` and Brownian dimension `m`. |
| `{b}`, `{σ}`, `{B}` | source | Drift, diffusion coefficient, and `m`-dimensional Brownian motion. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `B` is Brownian motion and each `X y` is adapted. |
| `{P : Measure Ω}` | source | Probability measure (carried by `(hX y).brownian`). |
| `{X}`, `hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P` (`exists_lipschitz`, `brownian`, `measurable_brownian`, `ae_continuous_brownian`, `measurable`, `adapted`, `ae_continuousOn`, `lintegral_sq_lt_top`, `ae_eq`) | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST6) | Family of Itô diffusions started at each `y ∈ ℝ^n` on one space (`lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean`; `measurable_brownian` ruled under ST6). |
| `{D : Set (EuclideanSpace ℝ (Fin n))}` `(hD : IsOpen D)` | source | Open domain `D`. |
| `{φ}` `(hφ : Measurable φ)` `(hφb : ∃ M, ∀ y, abs (φ y) ≤ M)` | source | Bounded Borel function on `ℝ^n` (extending any bounded Borel function on `∂D`). |
| `{φ'}` `(hφ' : ∀ y ∈ D, φ' y = ...)` | source | The `X`-harmonic extension `φ̃` on `D`; values outside `D` are unconstrained and unused. |
| `(hτ : ∀ y ∈ D, ∀ᵐ ω ∂P, firstExitTime D 0 (fun t ↦ X y t ω) ≠ ⊤)` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST10) | `τ_D < ∞` a.s. under `Q^y` for every `y ∈ D`, matching Øksendal Example 7.5.6 and eliminating the `untopA` fallback at `⊤` on `D`. |
| `{x : EuclideanSpace ℝ (Fin n)}` | source | Starting point `x` (moved after `hτ`). |
| `{U}` `(hU : IsOpen U)` `(hUD : closure U ⊆ D)` `(hx : x ∈ U)` (thm 1) | source | Open `U` with `x ∈ U` and `closure U ⊆ D` (slightly weaker than compactly contained `U ⊂⊂ D`). |
| `(hx : x ∈ D)` (thm 2) | source | Point `x ∈ D`. |

## Conclusion, edge cases, and junk values

- **Exit location and integrability (thm 1):** Since `x ∈ U`, `U ⊆ closure U ⊆ D`, and `X x` has a.s. continuous paths, `τ_U ≤ τ_D < ∞` a.s., and `X x (τ_U) ∈ frontier U ⊆ closure U ⊆ D` a.s. So `φ' (X x (τ_U))` evaluates `φ'` on `D` a.s., is bounded by `M`, and by universal measurability of the exit functional (via the mean value property / analytic sets) is `AEStronglyMeasurable`, hence `Integrable`.
- **Characteristic operator (thm 2):** Since `D` is open and `x ∈ D`, there is a ball `B(x, r)` with `closure (B(x, r)) ⊆ D`. Every open `U` with `x ∈ U ⊆ B(x, r)` satisfies `closure U ⊆ D`, so thm 1 gives `Integrable (φ' (X x (τ_U)))` and numerator `E[φ'(X x (τ_U))] - φ'(x) = 0`. Thus `eventually_integrable` and `tendsto` (with limit `0`) hold; `eq_zero` holds trivially (`0 = 0`); and the strengthened ST8/ST10 fields (`lintegral_firstExitTime_pos` and `ae_firstExitTime_ne_top`) hold because `X x` is an Itô diffusion with `τ_U ≤ τ_D < ∞` a.s.
- **No junk values:** `hτ` ensures `τ_D < ∞` a.s. for `X y` at every `y ∈ D`, so `φ' y` never uses the `untopA` fallback at `⊤` anywhere on `D`, and `τ_U ≤ τ_D < ∞` a.s. for every open `U ⊆ D`.
- **Witness dependence:** No existential witnesses in conclusions.

## Fidelity section check

The note's Fidelity section accurately documents the extension of `φ` to `ℝ^n`, the unconstrained values of `φ'` off `D`, the universal `τ_D < ∞` hypothesis over `y ∈ D` (ST10), `closure U ⊆ D` instead of compact containment, the pointwise reading of `φ̃ ∈ D_𝒜` on `D`, the proved measurability of `φ̃`, the common probability space for `X^y`, and the omission of Example 9.2.1.

## Verdict

PASS. Both theorems faithfully formalize Øksendal's Example 7.5.6.
