Verdict: PASS

# Fidelity audit: `Ito-Diffusion-Generator`

**Note:** `vault/AnalysisBase/Stochastic/Ito-Diffusion-Generator.md`
**Definition file:** `lean/AnalysisBase/Spec/Stochastic/Generator.lean`
**Declarations:** `AnalysisBase.Stochastic.HasGeneratorAt`, `AnalysisBase.Stochastic.HasGeneratorAt.mk`, `AnalysisBase.Stochastic.diffusionOperator`
**Source:** Øksendal (6th edition, `MR2001996`), Definition 7.3.1 (printed p. 124), (7.3.3), and p. 127.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Section 7.3 (printed pp. 124 and 127):

- **Definition 7.3.1:** For a time-homogeneous Itô diffusion `X_t` in `ℝ^n`, the infinitesimal generator `A` is `A f(x) = lim_{t ↓ 0} (E^x[f(X_t)] - f(x)) / t` (`x ∈ ℝ^n`). `D_A(x)` is the set of `f : ℝ^n → ℝ` for which the limit exists at `x`, and `D_A` those for which it exists at every `x`.
- **Differential operator `L = L_X` (p. 127, right side of (7.3.3)):** `L f(x) = ∑_i b_i(x) ∂_i f(x) + (1/2) ∑_{i,j} (σ σ^T)_{ij}(x) ∂_{ij} f(x)`.

## Lean definitions reviewed

```lean
structure HasGeneratorAt {Ω E : Type*} {mΩ : MeasurableSpace Ω} (X : ℝ≥0 → Ω → E)
    (P : Measure Ω) (f : E → ℝ) (x : E) (a : ℝ) : Prop where
  eventually_integrable : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), Integrable (fun ω ↦ f (X t ω)) P
  tendsto : Tendsto (fun t : ℝ≥0 ↦ (∫ ω, f (X t ω) ∂P - f x) / t) (𝓝[>] 0) (𝓝 a)

noncomputable def diffusionOperator {n m : ℕ}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, b x i * fderiv ℝ f x (EuclideanSpace.single i 1) +
    (∑ i, ∑ j, (∑ l, σ x i l * σ x j l) *
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1)) / 2
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{E : Type*}` (`HasGeneratorAt`) | ruled (plan.md section 14) | Generalizes `ℝ^n` to any type `E`. Proof sketch: integrability and the right-hand limit of `(E[f(X_t)] - f(x)) / t` use only `f : E → ℝ` and no structure on `E`. |
| `(X : ℝ≥0 → Ω → E)` | source | Process started at `x` (initial condition `X_0 = x` supplied by theorems). |
| `(P : Measure Ω)` | source | Measure of the probability space. |
| `(f : E → ℝ)` | source | Test function `f`. |
| `(x : E)` | source | Point `x` where `A f(x)` is evaluated. |
| `(a : ℝ)` | source | Value `a = A f(x)`. |
| `HasGeneratorAt.eventually_integrable` | standing | Ensures `E[f(X_t)]` exists for small `t > 0`, preventing Bochner junk value `0`. |
| `HasGeneratorAt.tendsto` | source | Limit `lim_{t ↓ 0} (E[f(X_t)] - f(x)) / t = a` along `𝓝[>] (0 : ℝ≥0)`. |
| `{n m : ℕ}` (`diffusionOperator`) | source | State dimension `n` and Brownian dimension `m`. |
| `(b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))` | source | Drift coefficient `b`. |
| `(σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ)` | source | Diffusion coefficient `σ`. |
| `(f : EuclideanSpace ℝ (Fin n) → ℝ)` (`diffusionOperator`) | source | Function on `ℝ^n`. |
| `(x : EuclideanSpace ℝ (Fin n))` (`diffusionOperator`) | source | Point in `ℝ^n`. |

## Definition audit (five separate verdicts)

### `HasGeneratorAt` (and constructor `HasGeneratorAt.mk`)

1. **Body:** Requires `Integrable (fun ω ↦ f (X t ω)) P` eventually in `𝓝[>] (0 : ℝ≥0)` and `(∫ ω, f (X t ω) ∂P - f x) / t → a` along `𝓝[>] (0 : ℝ≥0)`. **PASS.**
2. **Carrier and type:** `Prop`-valued predicate on any type `E`, matching `HasDerivAt` idiom; cleanly separates `X_0 = x` into theorem hypotheses. **PASS.**
3. **Representative independence:** Direct predicate with no quotient or representative choice. **PASS.**
4. **Characterization:** Exact pointwise characterization of Øksendal's Definition 7.3.1 (`f ∈ D_A(x)` is `∃ a, HasGeneratorAt X P f x a`). **PASS.**
5. **Arbitrary choice and junk values:** `eventually_integrable` blocks the Bochner `0` junk value; `𝓝[>] 0` keeps `t > 0`, avoiding division by `0`. **PASS.**

### `diffusionOperator`

1. **Body:** `∑ i, b x i * fderiv ℝ f x (single i 1) + (∑ i, ∑ j, (∑ l, σ x i l * σ x j l) * fderiv ℝ (fun y ↦ fderiv ℝ f y (single i 1)) x (single j 1)) / 2` computes `∑ b_i ∂_i f + (1/2) ∑ (σ σ^T)_{ij} ∂_{ij} f`. **PASS.**
2. **Carrier and type:** Real-valued function on `EuclideanSpace ℝ (Fin n)`. **PASS.**
3. **Representative independence:** Direct expression with no quotient or representative choice. **PASS.**
4. **Characterization:** Exact match to the right-hand side of (7.3.3) whenever `f` is `C^2` (where directional Fréchet derivatives equal partial derivatives). **PASS.**
5. **Arbitrary choice and junk values:** `fderiv` returns `0` where `f` (or `∂_i f`) is not differentiable; this is standard in Mathlib and explicitly disclosed in the note's Behaviour section. **PASS.**

## Fidelity section check

The note's Behaviour and Fidelity sections accurately disclose `eventually_integrable`, the separation of `X_0 = x`, the generalization to arbitrary `E`, the pointwise vs norm-limit distinction, and the `fderiv` behavior on non-differentiable functions.

## Verdict

PASS. `HasGeneratorAt`, `HasGeneratorAt.mk`, and `diffusionOperator` faithfully formalize Øksendal's Definition 7.3.1 and (7.3.3).
