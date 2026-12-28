Verdict: PASS
Rechecked on 20 December 2026; challenge text is unchanged, and `HasCharacteristicOperatorAt` now includes `lintegral_firstExitTime_pos` (ST8) and `ae_firstExitTime_ne_top` (ST10) per `docs/SPEC_CHANGES.md` (20 Dec 2026), strengthening the conclusion of `hasCharacteristicOperatorAt_of_isItoDiffusion` and adding those fields to `h`, `h'` in `HasCharacteristicOperatorAt.unique`.

# Fidelity audit: `Ito-Diffusion-Characteristic-Operator-Formula`

**Note:** `vault/AnalysisBase/Stochastic/Ito-Diffusion-Characteristic-Operator-Formula.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.CharacteristicOperator`
**Declarations:** `AnalysisBase.Stochastic.HasCharacteristicOperatorAt.unique`, `AnalysisBase.Stochastic.isTrap_iff_ae_firstExitTime_singleton_eq_top`, `AnalysisBase.Stochastic.isTrap_of_isItoDiffusion`, `AnalysisBase.Stochastic.exists_lintegral_firstExitTime_lt_top_of_not_isTrap`, `AnalysisBase.Stochastic.hasCharacteristicOperatorAt_of_isItoDiffusion`
**Source:** Øksendal (6th edition, `MR2001996`), Section 7.5, Definitions 7.5.1–7.5.2, Lemma 7.5.3, Theorem 7.5.4, (7.5.2), printed p. 129.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Section 7.5 (printed p. 129):

1. **Definition 7.5.1 (well-definedness):** The characteristic operator `𝒜 f(x)` is defined as `lim_{U ↓ x} (E^x[f(X_{τ_U})] - f(x)) / E^x[τ_U]` when `E^x[τ_U] < ∞` for some open `U ∋ x`, and `0` when `E^x[τ_U] = ∞` for all open `U ∋ x`. Here `U ↓ x` means open sets shrinking to `x` (correcting the printed decreasing-with-intersection-`{x}` condition, row 7 of `paper_registry/misprints/Oksendal2003.md`). Hence `𝒜 f(x)` is unique if it exists.
2. **After Definition 7.5.2:** A point `x` is a trap for `X` (started at `x`, `X_0 = x` a.s.) iff `τ_{x} = ∞` a.s.
3. **Example after Definition 7.5.2:** For an Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, if `b(x) = 0` and `σ(x) = 0`, then `x` is a trap for `X`.
4. **Lemma 7.5.3:** If `x` is not a trap for the Itô diffusion `X`, then there exists an open set `U ∋ x` with `E^x[τ_U] < ∞`.
5. **Theorem 7.5.4:** For every `f ∈ C^2(ℝ^n)` and Itô diffusion `X` started at `x`, `f ∈ D_𝒜` and `𝒜 f(x) = ∑_i b_i(x) ∂_i f(x) + (1/2) ∑_{i,j} (σ σ^T)_{ij}(x) ∂_{ij} f(x)` (7.5.2).

## Lean signatures reviewed

```lean
theorem HasCharacteristicOperatorAt.unique {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] {X : ℝ≥0 → Ω → E} {P : Measure Ω} {f : E → ℝ} {x : E} {a a' : ℝ}
    (h : HasCharacteristicOperatorAt X P f x a) (h' : HasCharacteristicOperatorAt X P f x a') :
    a = a'

theorem isTrap_iff_ae_firstExitTime_singleton_eq_top {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → E} {P : Measure Ω} {x : E} (hX : ∀ᵐ ω ∂P, X 0 ω = x) :
    IsTrap X P x ↔ ∀ᵐ ω ∂P, firstExitTime {x} 0 (fun t ↦ X t ω) = ⊤

theorem isTrap_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) (hb : b x = 0) (hσ : ∀ i j, σ x i j = 0) :
    IsTrap X P x

theorem exists_lintegral_firstExitTime_lt_top_of_not_isTrap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) (hx : ¬ IsTrap X P x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞

theorem hasCharacteristicOperatorAt_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) : HasCharacteristicOperatorAt X P f x (diffusionOperator b σ f x)
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{E : Type*} [TopologicalSpace E]` (thms 1, 2) | ruled (plan.md section 14) | Generalizes `ℝ^n` to any topological space (thm 1) or any type (thm 2). Proof sketch: thm 1 needs only `NeBot` of `(𝓝 x).smallSets ⊓ 𝓟 {U : IsOpen U ∧ x ∈ U}` and Hausdorffness of `ℝ`; thm 2 is purely set-theoretic (`firstExitTime {x} 0 w = ⊤ ↔ ∀ t > 0, w t = x`). |
| `{n m : ℕ}` (thms 3–5) | source | State dimension `n` and Brownian dimension `m`. |
| `{b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}` (thms 3–5) | source | Drift coefficient `b`. |
| `{σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}` (thms 3–5) | source | Diffusion coefficient `σ`. |
| `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}` (thms 3–5) | source | `m`-dimensional Brownian motion. |
| `{ℱ : Filtration ℝ≥0 mΩ}` (thms 3–5) | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `B` is Brownian motion and `X` is adapted. |
| `{P : Measure Ω}` | source | Measure of the probability space (carried by `hX.brownian` in thms 3–5). |
| `{x : ...}` | source | Starting point `x`. |
| `{X : ℝ≥0 → Ω → ...}` | source | Stochastic process / Itô diffusion `X`. |
| `{f : ... → ℝ}` (thms 1, 5) | source | Test function `f`. |
| `{a a' : ℝ}` (thm 1) | source | Candidate values of `𝒜 f(x)`. |
| `(h h' : HasCharacteristicOperatorAt X P f x ...)` (`lintegral_firstExitTime_pos`, `ae_firstExitTime_ne_top`, `eventually_integrable`, `tendsto`, `eq_zero`) (thm 1) | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST8, ST10) | Definition 7.5.1 with shrinking-sets fix (`paper_registry/misprints/Oksendal2003.md`, row 7), plus `lintegral_firstExitTime_pos` (ST8) and `ae_firstExitTime_ne_top` (ST10). |
| `(hX : ∀ᵐ ω ∂P, X 0 ω = x)` (thm 2) | source | Process started at `x` (`Q^x`). |
| `IsItoDiffusion.exists_lipschitz` (thms 3–5) | source | (7.1.5): Lipschitz condition on `b` and `σ`. |
| `IsItoDiffusion.brownian`, `measurable_brownian`, `ae_continuous_brownian` (thms 3–5) | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST6) | Standard specification fields for `B` in `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean` (joint measurability `measurable_brownian` ruled under ST6). |
| `IsItoDiffusion.measurable`, `adapted`, `ae_continuousOn`, `lintegral_sq_lt_top` (thms 3–5) | standing | (5.2.4)–(5.2.5) and a.s. path continuity on `[0, ∞)`. |
| `IsItoDiffusion.ae_eq` (thms 3–5) | source | Integrated SDE (7.1.4) started at `x` at time `0`. |
| `(hb : b x = 0)` `(hσ : ∀ i j, σ x i j = 0)` (thm 3) | source | Vanishing drift and diffusion at `x`. |
| `(hx : ¬ IsTrap X P x)` (thm 4) | source | Hypothesis of Lemma 7.5.3. |
| `(hf : ContDiff ℝ 2 f)` (thm 5) | source | `f ∈ C^2(ℝ^n)` in Theorem 7.5.4. |

## Conclusion, edge cases, and junk values

- **Filter `NeBot` in thm 1:** For every topological space `E` and `x : E`, every open neighborhood `U` of `x` satisfies `U ∈ 𝓝 x` and `IsOpen U ∧ x ∈ U`, so `(𝓝 x).smallSets ⊓ 𝓟 {U : IsOpen U ∧ x ∈ U}` is always `NeBot`. The two branches (`∃ U, E[τ_U] < ∞` vs `∀ U, E[τ_U] = ∞`) are mutually exclusive and exhaustive, so `a = a'` follows unconditionally (by `tendsto_nhds_unique` in the first case, and `eq_zero` in the second).
- **Trap equivalence in thm 2:** `firstExitTime {x} 0 w = ⊤` holds iff `{t > 0 ; w t ≠ x} = ∅`, i.e., `∀ t > 0, w t = x`. Combined with `X 0 =ᵐ x`, this is equivalent to `∀ᵐ ω ∂P, ∀ t, X t ω = x` (`IsTrap X P x`).
- **Trap criterion in thm 3:** Constant process `t ↦ x` solves the SDE started at `x` when `b x = 0` and `σ x = 0`; strong uniqueness gives `IsTrap X P x`.
- **Lemma 7.5.3 in thm 4:** Contrapositive via Dynkin's formula applied to `g(y) = y_i` and `g(y) = (y_i - x_i)^2` recovers `b(x) = 0` and `σ(x) = 0`, hence trap by thm 3.
- **Theorem 7.5.4 in thm 5:** In the case `∀ U, E[τ_U] = ∞`, `diffusionOperator b σ f x = 0` by the same test functions. In the case `∃ U, E[τ_U] < ∞`, Dynkin's formula (Remark (i)) applies on small bounded open `U ∋ x` and yields `|(E[f(X_{τ_U})] - f(x)) / E[τ_U] - Lf(x)| ≤ sup_{y ∈ closure U} |Lf(y) - Lf(x)| → 0` as `U` shrinks to `x`. Under ST8 and ST10 (`docs/SPEC_CHANGES.md`, 20 Dec 2026), the strengthened `HasCharacteristicOperatorAt` conclusion also requires `E[τ_U] > 0` for every open `U ∋ x` and `τ_U < ∞` a.s. for small open `U` in case 1, both of which hold for Itô diffusions and eliminate `0 / 0 = 0` and `untopA` at `⊤`.
- **Misprint fix:** The shrinking-sets limit resolves Øksendal's printed Definition 7.5.1 misprint (row 7 of `paper_registry/misprints/Oksendal2003.md`).
- **Witness dependence:** In thm 4, `U` depends on `X, b, σ, x`. No hidden dependencies in the other theorems.

## Fidelity section check

The note's Fidelity section accurately documents the shrinking-sets fix, the per-point formulation, the `E[τ_U] = ∞` branch, the arbitrary filtration, the explicit uniqueness statement, and the omission of `D_A ⊆ D_𝒜`.

## Verdict

PASS. All five theorems faithfully formalize Øksendal's Section 7.5 results.
