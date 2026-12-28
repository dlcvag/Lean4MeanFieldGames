Verdict: PASS

# Fidelity audit: `Dynkin-Formula`

**Note:** `vault/AnalysisBase/Stochastic/Dynkin-Formula.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.DynkinFormula`
**Declarations:** `AnalysisBase.Stochastic.integral_comp_stoppedValue_eq_of_isItoDiffusion`, `AnalysisBase.Stochastic.integral_comp_firstExitTime_eq_of_isBounded`
**Source:** Øksendal (6th edition, `MR2001996`), Section 7.4, Theorem 7.4.1 and Remark (i), printed p. 127 (with `A f = L f` from Theorem 7.3.3).
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Section 7.4 (printed p. 127):

- `X` is a time-homogeneous Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` in `ℝ^n` started at `x ∈ ℝ^n` at time `0`, with Lipschitz coefficients `b`, `σ` and `m`-dimensional Brownian motion `B`.
- **Theorem 7.4.1 (Dynkin's formula):** Let `f ∈ C_0^2(ℝ^n)` (`C^2` with compact support). Suppose `τ` is a stopping time (with respect to the filtration) with `E^x[τ] < ∞`. Then
  `E^x[f(X_τ)] = f(x) + E^x[∫_0^τ A f(X_s) ds]` (7.4.1),
  where on `C_0^2(ℝ^n)`, `A f = L f` by Theorem 7.3.3.
- **Remark (i):** If `τ` is the first exit time `τ_G` from a bounded (Borel) set `G ⊂ ℝ^n` with `E^x[τ_G] < ∞`, then (7.4.1) holds for any `f ∈ C^2(ℝ^n)` (with `L f` on the right-hand side).

## Lean signatures reviewed

```lean
theorem integral_comp_stoppedValue_eq_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    ∫ ω, f (stoppedValue X τ ω) ∂P = f x +
      ∫ ω, ∫ s, diffusionOperator b σ f (X s ω) ∂(timeVolume 0 (τ ω).untopA) ∂P

theorem integral_comp_firstExitTime_eq_of_isBounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : MeasurableSet G) (hGb : Bornology.IsBounded G)
    (hτi : ∫⁻ ω, (firstExitTime G 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∫ ω, f (X (firstExitTime G 0 fun t ↦ X t ω).untopA ω) ∂P = f x +
      ∫ ω, ∫ s, diffusionOperator b σ f (X s ω)
        ∂(timeVolume 0 (firstExitTime G 0 fun t ↦ X t ω).untopA) ∂P
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{n m : ℕ}` | source | State dimension `n` and Brownian dimension `m`. |
| `{b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}` | source | Drift coefficient `b` of the Itô diffusion. |
| `{σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}` | source | Diffusion coefficient `σ` of the Itô diffusion. |
| `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}` | source | `m`-dimensional Brownian motion driving the diffusion. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `B` is Brownian motion and `X` is adapted (generalizes the canonical filtration). |
| `{P : Measure Ω}` | source | Probability measure (carried by `hX.brownian`). |
| `{x : EuclideanSpace ℝ (Fin n)}` | source | Starting point `x` at time `0`. |
| `{X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}` | source | Diffusion process `X`. |
| `IsItoDiffusion.exists_lipschitz` | source | (7.1.5): Lipschitz condition on `b` and `σ`. |
| `IsItoDiffusion.brownian`, `measurable_brownian`, `ae_continuous_brownian` | ruled (docs/SPEC_CHANGES.md) | Standard specification fields for `B` in `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean`. |
| `IsItoDiffusion.measurable`, `adapted`, `ae_continuousOn`, `lintegral_sq_lt_top` | standing | (5.2.4)–(5.2.5) and a.s. path continuity on `[0, ∞)`. |
| `IsItoDiffusion.ae_eq` | source | Integrated SDE (7.1.4) started at `x` at time `0`. |
| `{f : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Test function `f`. |
| `(hf : ContDiff ℝ 2 f)` | source | `f ∈ C^2(ℝ^n)`. |
| `(hfc : HasCompactSupport f)` (thm 1) | source | Compact support condition `f ∈ C_0^2(ℝ^n)` in Theorem 7.4.1. |
| `{τ : Ω → WithTop ℝ≥0}` (thm 1) | source | Stopping time taking values in `[0, ∞]`. |
| `(hτ : IsStoppingTime ℱ τ)` (thm 1) | source | `τ` is a stopping time with respect to `ℱ`. |
| `(hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞)` (thm 1) | source | `E^x[τ] < ∞`. |
| `{G : Set (EuclideanSpace ℝ (Fin n))}` (thm 2) | source | Bounded set `G` in Remark (i). |
| `(hG : MeasurableSet G)` (thm 2) | source | Borel measurability of `G` (Example 7.2.2 notes `τ_G` is a stopping time for any Borel set `G` under the augmented filtration). |
| `(hGb : Bornology.IsBounded G)` (thm 2) | source | `G` is bounded (Remark (i)). |
| `(hτi : ∫⁻ ω, (firstExitTime G 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞)` (thm 2) | source | `E^x[τ_G] < ∞`. |

## Conclusion, edge cases, and junk values

- **Use of `untopA`:** `hτi` ensures `τ < ∞` `P`-a.s. (and `τ_G < ∞` `P`-a.s. in theorem 2), so `(τ ω).untopA` recovers the exact finite value of `τ ω` almost surely, and the Bochner integrals ignore the null set where `τ ω = ⊤`.
- **Integrability of both sides:** In theorem 1, `f` and `L f = diffusionOperator b σ f` are continuous and compactly supported (since `b` and `σ` are continuous by Lipschitz continuity), hence bounded; with `E[τ] < ∞` both `f(X_τ)` and `∫_0^τ L f(X_s) ds` are integrable, so no Bochner junk values occur.
- **Remark (i) edge cases (theorem 2):**
  - If `x ∉ closure G`, then a.s. continuous paths satisfy `X_t ∉ G` on some `(0, δ)`, so `τ_G = 0` a.s. and both sides equal `f x`.
  - If `x ∈ closure G`, then for a.e. `ω`, `X_s ω ∈ closure G` for all `s ∈ [0, τ_G ω]` (since `X_0 = x ∈ closure G`, `X_s ∈ G` for `0 < s < τ_G`, and paths are continuous). Since `G` is bounded, `closure G` is compact, so `f` can be modified outside a compact neighborhood of `closure G` to a `C_0^2` function agreeing with `f`, `∇f`, and `D^2 f` on `closure G`. Thus both integrands are bounded on the visited set and integrable since `E[τ_G] < ∞`.
  - Omitting `IsStoppingTime ℱ τ_G` is valid: under the usual augmentation of `ℱ`, `B` remains a Brownian motion, `X` remains an Itô diffusion, and `τ_G` is a stopping time for any Borel set `G` (Debut theorem / Øksendal Example 7.2.2).
- **Operator identification:** `diffusionOperator b σ f` equals `A f` on `C_0^2` (Theorem 7.3.3) and gives the exact expression `L f` needed in Theorem 7.5.4 and Example 7.4.2.
- **Witness dependence:** No existential witnesses in conclusions.

## Fidelity section check

The note's Fidelity section faithfully documents the use of `diffusionOperator b σ f`, `timeVolume`, `untopA`, the Borel hypothesis on `G` in Remark (i), and the omission of Remark (ii).

## Verdict

PASS. Both theorems faithfully formalize Øksendal's Theorem 7.4.1 and Remark (i).
