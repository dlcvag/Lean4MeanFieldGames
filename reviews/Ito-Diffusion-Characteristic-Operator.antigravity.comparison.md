Verdict: PASS
Rechecked on 20 December 2026; `HasCharacteristicOperatorAt` now includes `lintegral_firstExitTime_pos` (ST8) and `ae_firstExitTime_ne_top` (ST10) per `docs/SPEC_CHANGES.md` (20 Dec 2026), eliminating both the `0 / 0 = 0` division and the `untopA` fallback at `⊤`. `IsTrap` is unchanged.

# Fidelity audit: `Ito-Diffusion-Characteristic-Operator`

**Note:** `vault/AnalysisBase/Stochastic/Ito-Diffusion-Characteristic-Operator.md`
**Definition file:** `lean/AnalysisBase/Spec/Stochastic/CharacteristicOperator.lean`
**Declarations:** `AnalysisBase.Stochastic.HasCharacteristicOperatorAt`, `AnalysisBase.Stochastic.HasCharacteristicOperatorAt.mk`, `AnalysisBase.Stochastic.IsTrap`
**Source:** Øksendal (6th edition, `MR2001996`), Section 7.5, Definitions 7.5.1 and 7.5.2, printed p. 129.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Section 7.5 (printed p. 129):

- **Definition 7.5.1:** For a diffusion `X_t` started at `x`, `𝒜 f(x) = lim_{U ↓ x} (E^x[f(X_{τ_U})] - f(x)) / E^x[τ_U]` (7.5.1), where `τ_U = inf {t > 0 ; X_t ∉ U}`. If `E^x[τ_U] = ∞` for every open `U ∋ x`, then `𝒜 f(x) = 0` by definition. The printed text asks for open `U_k` decreasing with `⋂_k U_k = {x}`, which is a misprint for open sets shrinking to `x` (row 7 of `paper_registry/misprints/Oksendal2003.md`).
- **Definition 7.5.2:** A point `x ∈ ℝ^n` is a trap for `X` if `Q^x({X_t = x for all t}) = 1`.

## Lean definitions reviewed

```lean
structure HasCharacteristicOperatorAt {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
    (X : ℝ≥0 → Ω → E) (P : Measure Ω) (f : E → ℝ) (x : E) (a : ℝ) : Prop where
  lintegral_firstExitTime_pos : ∀ U, IsOpen U → x ∈ U →
    0 < ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P
  ae_firstExitTime_ne_top :
    (∃ U, IsOpen U ∧ x ∈ U ∧ ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞) →
      ∀ᶠ U in (𝓝 x).smallSets ⊓ 𝓟 {U | IsOpen U ∧ x ∈ U},
        ∀ᵐ ω ∂P, firstExitTime U 0 (fun t ↦ X t ω) ≠ ⊤
  eventually_integrable :
    (∃ U, IsOpen U ∧ x ∈ U ∧ ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞) →
      ∀ᶠ U in (𝓝 x).smallSets ⊓ 𝓟 {U | IsOpen U ∧ x ∈ U},
        Integrable (fun ω ↦ f (X (firstExitTime U 0 fun t ↦ X t ω).untopA ω)) P
  tendsto :
    (∃ U, IsOpen U ∧ x ∈ U ∧ ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞) →
      Tendsto (fun U ↦ (∫ ω, f (X (firstExitTime U 0 fun t ↦ X t ω).untopA ω) ∂P - f x) /
          (∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P).toReal)
        ((𝓝 x).smallSets ⊓ 𝓟 {U | IsOpen U ∧ x ∈ U}) (𝓝 a)
  eq_zero : (∀ U, IsOpen U → x ∈ U →
    ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P = ∞) → a = 0

def IsTrap {Ω E : Type*} {mΩ : MeasurableSpace Ω} (X : ℝ≥0 → Ω → E) (P : Measure Ω) (x : E) :
    Prop :=
  ∀ᵐ ω ∂P, ∀ t, X t ω = x
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{E : Type*} [TopologicalSpace E]` | ruled (plan.md section 14) | Generalizes `ℝ^n` to any topological space (for `HasCharacteristicOperatorAt`) or any type (for `IsTrap`). Proof sketch: open sets shrinking to `x` need only a topology, and `IsTrap` needs only equality. |
| `(X : ℝ≥0 → Ω → E)` | source | Stochastic process started at `x` (the initial condition `X_0 = x` is passed as a hypothesis of theorems). |
| `(P : Measure Ω)` | source | Underlying measure of the probability space. |
| `(f : E → ℝ)` | source | Real-valued test function in (7.5.1). |
| `(x : E)` | source | Point at which `𝒜 f(x)` or the trap property is evaluated. |
| `(a : ℝ)` | source | Candidate value `a = 𝒜 f(x)`. |
| `HasCharacteristicOperatorAt.lintegral_firstExitTime_pos` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST8) | Requires `0 < ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P` for every open `U ∋ x`, eliminating Lean's `0 / 0 = 0` junk value (automatically satisfied by a.s. continuous diffusions). |
| `HasCharacteristicOperatorAt.ae_firstExitTime_ne_top` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST10) | In case 1, requires `∀ᶠ U in (𝓝 x).smallSets ⊓ 𝓟 {U \mid IsOpen U ∧ x ∈ U}, ∀ᵐ ω ∂P, firstExitTime U 0 (fun t ↦ X t ω) ≠ ⊤`, eliminating the arbitrary `untopA` fallback at `⊤` even when `τ_U` is non-measurable. |
| `HasCharacteristicOperatorAt.eventually_integrable` | standing | Ensures `E[f(X_{τ_U})]` exists for all small open `U ∋ x`, preventing Bochner junk value `0`. |
| `HasCharacteristicOperatorAt.tendsto` | source | Limit (7.5.1) along the shrinking-open-sets filter `(𝓝 x).smallSets ⊓ 𝓟 {U : IsOpen U ∧ x ∈ U}` (fixing row 7 of `paper_registry/misprints/Oksendal2003.md`). |
| `HasCharacteristicOperatorAt.eq_zero` | source | Definition 7.5.1 convention `𝒜 f(x) = 0` when `E^x[τ_U] = ∞` for every open `U ∋ x`. |

## Definition audit (five separate verdicts)

### `HasCharacteristicOperatorAt` (and constructor `HasCharacteristicOperatorAt.mk`)

1. **Body:** Requires `lintegral_firstExitTime_pos` (`E[τ_U] > 0` for every open `U ∋ x`), then splits cleanly into the two mutually exclusive and exhaustive cases (`∃ U, E[τ_U] < ∞` vs `∀ U, E[τ_U] = ∞`). In the first case it requires `ae_firstExitTime_ne_top`, `eventually_integrable`, and convergence of `(E[f(X_{τ_U})] - f(x)) / (E[τ_U]).toReal` along `(𝓝 x).smallSets ⊓ 𝓟 {U | IsOpen U ∧ x ∈ U}`; in the second case it enforces `a = 0`. **PASS.**
2. **Carrier and type:** `Prop`-valued predicate on any `[TopologicalSpace E]` and process `X : ℝ≥0 → Ω → E`. Omitting `X_0 = x` from the predicate is clean and matches `HasGeneratorAt`. **PASS.**
3. **Representative independence:** Direct predicate with no quotient or representative choice. **PASS.**
4. **Characterization:** Faithfully characterizes Definition 7.5.1 with the shrinking-sets misprint fix (`paper_registry/misprints/Oksendal2003.md`, row 7). On first-countable spaces like `ℝ^n`, convergence along this filter is equivalent to convergence along all sequences of open `U_k ∋ x` eventually contained in every neighborhood of `x`. **PASS.**
5. **Arbitrary choice and junk values:** `lintegral_firstExitTime_pos` (ST8) eliminates `0 / 0 = 0` for processes that leave every neighborhood immediately. In case 1, `ae_firstExitTime_ne_top` (ST10) eliminates the arbitrary `untopA` fallback at `⊤` even for non-measurable `τ_U` where a finite lower integral alone would not imply a.s. finiteness. `eventually_integrable` blocks the Bochner `0` junk value, and monotonicity gives `E[τ_U] ≤ E[τ_{U₀}] < ∞` for all open `U ⊆ U₀`, so `.toReal` is exact. **PASS.**

### `IsTrap`

1. **Body:** `∀ᵐ ω ∂P, ∀ t, X t ω = x` matches `Q^x({X_t = x for all t}) = 1`. **PASS.**
2. **Carrier and type:** `Prop`-valued predicate for any type `E` and process `X : ℝ≥0 → Ω → E`. **PASS.**
3. **Representative independence:** Direct predicate on `(X, P, x)`. **PASS.**
4. **Characterization:** Exact transcription of Definition 7.5.2 (for a process started at `x`). **PASS.**
5. **Arbitrary choice and junk values:** None. **PASS.**

## Fidelity section check

The note's Behaviour and Fidelity sections accurately disclose the shrinking-sets misprint fix (row 7), `eventually_integrable`, the separation of `X_0 = x` into theorem hypotheses, the generalization to arbitrary topological spaces, the positivity field `lintegral_firstExitTime_pos` (ST8), and the a.s. finiteness field `ae_firstExitTime_ne_top` (ST10).

## Verdict

PASS. `HasCharacteristicOperatorAt`, `HasCharacteristicOperatorAt.mk`, and `IsTrap` faithfully formalize Øksendal's Definitions 7.5.1 and 7.5.2.
