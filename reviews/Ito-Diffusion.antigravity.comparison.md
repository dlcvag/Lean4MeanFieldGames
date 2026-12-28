Verdict: PASS
Rechecked on 20 December 2026; Lean definition `IsItoDiffusion` is unchanged, and the note was updated under owner ruling ST6 (`docs/SPEC_CHANGES.md`, 20 Dec 2026) to document that `measurable_brownian` restricts to jointly measurable `B` (restricting nothing essential on Øksendal's complete probability space).

# Fidelity audit: `Ito-Diffusion`

**Note:** `vault/AnalysisBase/Stochastic/Ito-Diffusion.md`
**Definition file:** `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean`
**Declarations:** `AnalysisBase.Stochastic.IsItoDiffusion`, `AnalysisBase.Stochastic.IsItoDiffusion.mk`
**Source:** Øksendal (6th edition, `MR2001996`), Definition 7.1.1, (7.1.4)–(7.1.5), printed p. 116 (with Theorem 5.2.1 conditions (5.2.4)–(5.2.5)).
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Definition 7.1.1 (printed p. 116):

- A (time-homogeneous) Itô diffusion is a process `X_t(ω) : [s, ∞) × Ω → ℝ^n` solving `dX_t = b(X_t) dt + σ(X_t) dB_t`, `t ≥ s`, `X_s = x` (7.1.4), where `B` is an `m`-dimensional Brownian motion (jointly measurable, a.s. continuous paths, p. 15) and `b : ℝ^n → ℝ^n`, `σ : ℝ^n → ℝ^{n×m}` satisfy (7.1.5): `‖b(y) - b(z)‖ + ‖σ(y) - σ(z)‖ ≤ D ‖y - z‖` for some constant `D`, with `‖σ‖ = √(∑_{i,j} σ_{ij}^2)`.
- Solution conditions from Theorem 5.2.1 (for all `t ≥ s`): jointly measurable, adapted, a.s. continuous paths on `[s, ∞)`, `E ∫_s^T ‖X_t‖^2 dt < ∞` for every `T`, and the integrated SDE holds a.s. for each `t ≥ s` and coordinate `i`.

## Lean definition reviewed

```lean
structure IsItoDiffusion {n m : ℕ} (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ) (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin n))
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    Prop where
  exists_lipschitz : ∃ D : ℝ, ∀ y z,
    ‖b y - b z‖ + Real.sqrt (∑ i, ∑ j, (σ y i j - σ z i j) ^ 2) ≤ D * ‖y - z‖
  brownian : IsFilteredPreBrownianMotion B ℱ P
  measurable_brownian : Measurable (Function.uncurry B)
  ae_continuous_brownian : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω
  measurable : Measurable (Function.uncurry X)
  adapted : Adapted ℱ X
  ae_continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Ici s)
  lintegral_sq_lt_top : ∀ T, ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume s T) ∂P < ∞
  ae_eq : ∀ t ≥ s, ∀ i, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦
    x i + ∫ r, b (X r ω) i ∂(timeVolume s t) +
      ∑ j, itoIntegralW (fun r ω ↦ B r ω j) ℱ P s t (fun r ω ↦ σ (X r ω) i j) ω
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{n m : ℕ}` | source | State dimension `n` and Brownian dimension `m`. |
| `(X)`, `(b)`, `(σ)`, `(s)`, `(x)`, `(B)`, `(P)` | source | Process, coefficients, starting time, starting point, Brownian motion, measure. |
| `(ℱ : Filtration ℝ≥0 mΩ)` | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `B` is Brownian motion and `X` is adapted (generalizes `ℱ_t^(m)`). |
| `IsItoDiffusion.exists_lipschitz` | source | (7.1.5): Lipschitz condition on `b` and `σ`. |
| `IsItoDiffusion.brownian` | ruled (docs/SPEC_CHANGES.md) | `IsFilteredPreBrownianMotion` specification (carries probability measure, `B 0 =ᵐ 0`, independent coordinates, adaptedness, independent increments). |
| `IsItoDiffusion.measurable_brownian` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST6) | Joint measurability of `B` (not stated in Definition 7.1.1 itself; accepted as restricting nothing essential on Øksendal's complete probability space per ST6). |
| `IsItoDiffusion.ae_continuous_brownian` | ruled (docs/SPEC_CHANGES.md) | Almost-sure path continuity of `B` (Øksendal p. 15; ST4). |
| `IsItoDiffusion.measurable` | standing | Joint measurability of `X` (required by Theorem 5.2.1 / ST3). |
| `IsItoDiffusion.adapted` | source | (5.2.4): `X` is adapted to `ℱ`. |
| `IsItoDiffusion.ae_continuousOn` | standing | Almost-sure path continuity of `X` on `[s, ∞)` (ST4). |
| `IsItoDiffusion.lintegral_sq_lt_top` | source | (5.2.5): `E ∫_s^T ‖X_t‖^2 dt < ∞` for every `T`. |
| `IsItoDiffusion.ae_eq` | source | (7.1.4) in integrated form, almost surely for each `t ≥ s` and coordinate `i`. |

## Definition audit (five separate verdicts)

1. **Body:** Combines all 9 conditions faithfully: Lipschitz coefficients (7.1.5), filtered Brownian motion with joint measurability (ruled per ST6) and a.s. continuous paths, jointly measurable adapted process with a.s. continuous paths on `[s, ∞)` and finite `L^2` energy on every `[s, T]`, and integrated SDE (7.1.4) coordinate by coordinate. **PASS.**
2. **Carrier and type:** `Prop`-valued structure on `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)`. Extending `X` to `[0, ∞)` with values before `s` only constrained by `measurable` and `adapted` avoids subtype boilerplate while preserving the exact meaning on `[s, ∞)`. **PASS.**
3. **Representative independence:** Each coordinate SDE is stated with `=ᵐ[P]`, and `lintegral_sq_lt_top` uses `∫⁻`; the predicate is invariant under modifying `X` on `P`-null sets at fixed times (while preserving measurability, adaptedness, and path continuity). **PASS.**
4. **Characterization:** Exact formalization of Definition 7.1.1 (with Theorem 5.2.1's conditions extended to all `t ≥ s`), restricted to jointly measurable `B` per ruling ST6 (`docs/SPEC_CHANGES.md`, 20 Dec 2026). At `t = s`, `ae_eq` yields `X s =ᵐ x` automatically. **PASS.**
5. **Arbitrary choice and junk values:** Crucially, `exists_lipschitz` guarantees `b` and `σ` are continuous with linear growth. Together with `lintegral_sq_lt_top` and `P` being a probability measure (from `brownian`), `b(X) ∈ L^2([s, t] × Ω)` (hence `b(X) ∈ L^1([s, t])` a.s., so the Bochner integral in `ae_eq` takes no junk value) and `σ(X) ∈ itoClass ⊆ itoClassW` (so `itoIntegralW` takes no junk value). For `t < s`, `timeVolume s t = 0`. **PASS.**

## Fidelity section check

The note's Behaviour and Fidelity sections accurately document every design choice (total domain `[0, ∞)`, parameter filtration `ℱ`, joint measurability of `B` as a ST6-ruled restriction on incomplete spaces that restricts nothing essential on Øksendal's complete space, a.s. continuity of `B`, Frobenius norm of `σ`, and inclusion of coefficient/Brownian fields in the structure).

## Verdict

PASS. `IsItoDiffusion` and `IsItoDiffusion.mk` faithfully formalize Øksendal's Definition 7.1.1.
