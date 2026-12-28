Verdict: PASS
Rechecked on 20 December 2026; Lean definition `diffusionResolvent` is unchanged, and the note was updated under owner ruling ST9 (`docs/SPEC_CHANGES.md`, 20 Dec 2026) to state the exact domain (`α > 0`, bounded measurable `g`, jointly measurable `X^y`) and the Bochner `0` junk value outside it.

# Fidelity audit: `Ito-Diffusion-Resolvent`

**Note:** `vault/AnalysisBase/Stochastic/Ito-Diffusion-Resolvent.md`
**Definition file:** `lean/AnalysisBase/Spec/Stochastic/DiffusionResolvent.lean`
**Declarations:** `AnalysisBase.Stochastic.diffusionResolvent`
**Source:** Øksendal (6th edition, `MR2001996`), Definition 8.1.2, (8.1.7), printed p. 143.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Definition 8.1.2 (printed p. 143):

- For `α > 0` and `g ∈ C_b(ℝ^n)`, the resolvent operator `R_α` of a time-homogeneous Itô diffusion `X` is defined by
  `R_α g(x) = E^x[∫_0^∞ e^{-αt} g(X_t) dt]` (8.1.7).

## Lean definition reviewed

```lean
noncomputable def diffusionResolvent {Ω E : Type*} {mΩ : MeasurableSpace Ω} (X : E → ℝ≥0 → Ω → E)
    (P : Measure Ω) (α : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  ∫ ω, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * g (X x t.toNNReal ω)) ∂P
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{E : Type*}` | ruled (plan.md section 14) | Generalizes `ℝ^n` to any type `E`. Proof sketch: the Bochner integrals of `e^{-αt} g(X_t)` use only `g : E → ℝ` and no structure on `E`. |
| `(X : E → ℝ≥0 → Ω → E)` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST9) | Family of processes `X^y` started at each `y ∈ E`, on one space (joint measurability is required by the theorems via `IsItoDiffusion`, not the total definition). |
| `(P : Measure Ω)` | source | Underlying measure of the probability space. |
| `(α : ℝ)` | source | Discount rate (`α > 0` is imposed as a hypothesis in theorems). |
| `(g : E → ℝ)` | source | Test function (`g ∈ C_b` is imposed as a hypothesis in theorems). |
| `(x : E)` | source | Starting point where `R_α g(x)` is evaluated. |

## Definition audit (five separate verdicts)

1. **Body:** `∫ ω, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * g (X x t.toNNReal ω)) ∂P` computes `E^x[∫_0^∞ e^{-αt} g(X_t) dt]` directly; `{0}` has Lebesgue measure `0`, so integrating over `Set.Ioi 0` equals integrating over `[0, ∞)`. **PASS.**
2. **Carrier and type:** Real-valued function on `E`, generalizing `ℝ^n` to any `E` and placing `α > 0` and `g ∈ C_b` as theorem hypotheses (standard Lean idiom for total definitions). **PASS.**
3. **Representative independence:** Direct formula with no quotient or representative choice. **PASS.**
4. **Characterization:** Exact transcription of (8.1.7) on the intended domain (`α > 0`, bounded measurable `g`, and jointly measurable `X^y`), as clarified under ruling ST9 (`docs/SPEC_CHANGES.md`, 20 Dec 2026). **PASS.**
5. **Arbitrary choice and junk values:** Both integrals are Bochner integrals, returning `0` when the integrand is not integrable (e.g., for `α ≤ 0`, unbounded `g`, or non-jointly-measurable `X^y`). Per ST9, this exact domain and the `0` fallback outside it are explicitly disclosed in the note's Statement, Behaviour, and Fidelity sections, and theorems supply `0 < α`, boundedness/continuity, and `IsItoDiffusion`. **PASS.**

## Fidelity section check

The note's Statement, Behaviour, and Fidelity sections accurately disclose the single-space family `X`, the omission of `α > 0`, `g ∈ C_b`, and joint measurability of `X^y` from the total definition (ST9), the generalization to any type `E`, and the Bochner `0` junk-value behavior outside the domain.

## Verdict

PASS. `diffusionResolvent` faithfully formalizes Øksendal's Definition 8.1.2.
