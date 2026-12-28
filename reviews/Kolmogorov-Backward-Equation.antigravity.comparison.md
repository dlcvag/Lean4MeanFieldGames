Verdict: PASS

# Fidelity audit: `Kolmogorov-Backward-Equation`

**Note:** `vault/AnalysisBase/Stochastic/Kolmogorov-Backward-Equation.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.KolmogorovBackward`
**Declarations:** `AnalysisBase.Stochastic.hasDerivWithinAt_integral_comp_of_isItoDiffusion`, `AnalysisBase.Stochastic.kolmogorov_backward_of_isItoDiffusion`
**Source:** Øksendal (6th edition, `MR2001996`), (8.1.1)–(8.1.4) and Theorem 8.1.1 a), printed pp. 141–142.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Section 8.1 (printed pp. 141–142):

- `X` (respectively `X^y`, `y ∈ ℝ^n`) is a time-homogeneous Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x` (resp. `y`) at time `0`, with generator `A` (`A f = L f` on `C_0^2(ℝ^n)` by Theorem 7.3.3).
- `f ∈ C_0^2(ℝ^n)`.
- **(8.1.1):** `t ↦ E^x[f(X_t)]` is differentiable in `t` with `d/dt E^x[f(X_t)] = E^x[A f(X_t)]`.
- **Theorem 8.1.1 a):** Let `u(t, y) = E^y[f(X_t)]` (8.1.2). Then `u(0, x) = f(x)` (8.1.4), and for every `t > 0` (here also `t = 0` with right derivative) and `x ∈ ℝ^n`, `u(t, ·) ∈ D_A(x)` and `∂u/∂t(t, x) = A(u(t, ·))(x)` (8.1.3).

## Lean signatures reviewed

```lean
theorem hasDerivWithinAt_integral_comp_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ ω, f (X s.toNNReal ω) ∂P)
      (∫ ω, diffusionOperator b σ f (X t ω) ∂P) (Set.Ici 0) t

theorem kolmogorov_backward_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ t y, u t y = ∫ ω, f (X y t ω) ∂P) :
    (∀ x, u 0 x = f x) ∧ ∀ t x,
      HasDerivWithinAt (fun s : ℝ ↦ u s.toNNReal x)
          (∫ ω, diffusionOperator b σ f (X x t ω) ∂P) (Set.Ici 0) t ∧
        HasGeneratorAt (X x) P (u t) x (∫ ω, diffusionOperator b σ f (X x t ω) ∂P)
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `{n m : ℕ}` | source | State dimension `n` and Brownian dimension `m`. |
| `{b}`, `{σ}`, `{B}`, `{x}` | source | Drift, diffusion coefficient, Brownian motion, starting point. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | ruled (docs/SPEC_CHANGES.md) | Any filtration for which `B` is Brownian motion and the diffusion(s) are adapted. |
| `{P : Measure Ω}` | source | Probability measure (carried by `hX.brownian` / `(hX y).brownian`). |
| `hX` (`IsItoDiffusion`: `exists_lipschitz`, `brownian`, `measurable_brownian`, `ae_continuous_brownian`, `measurable`, `adapted`, `ae_continuousOn`, `lintegral_sq_lt_top`, `ae_eq`) | ruled (docs/SPEC_CHANGES.md) | Standard specification in `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean`. |
| `{f}`, `hf : ContDiff ℝ 2 f`, `hfc : HasCompactSupport f` | source | `f ∈ C_0^2(ℝ^n)`. |
| `t : ℝ≥0` (thm 1) | source | Evaluation time `t ≥ 0`. |
| `{u}`, `hu : ∀ t y, u t y = ∫ ω, f (X y t ω) ∂P` (thm 2) | source | Definition (8.1.2) of `u(t, y)`. |

## Conclusion, edge cases, and junk values

- **Time derivative:** `HasDerivWithinAt` on `Set.Ici 0` gives the standard two-sided derivative for `t > 0` and the right-hand derivative at `t = 0`.
- **Integrability:** `f` and `diffusionOperator b σ f` are continuous and compactly supported (since `b`, `σ` are continuous by Lipschitz continuity), hence bounded; `u(t, ·)` is bounded by `sup |f|` and Borel measurable (by Markov property / Feller continuity). So all Bochner integrals and `HasGeneratorAt.eventually_integrable` are genuine with no junk values.
- **Witness dependence:** No existential witnesses in conclusions; the common value `E^x[L f(X_t)]` is stated explicitly.

## Fidelity section check

The note's Fidelity section accurately documents the omission of part b) (separate note `Kolmogorov-Backward-Equation-Uniqueness`), the inclusion of `t = 0`, `Set.Ici 0` derivative, the explicit common value `E^x[A f(X_t)]`, and the single probability space for `X^y`.

## Verdict

PASS. Both theorems faithfully formalize Øksendal's (8.1.1) and Theorem 8.1.1 a).
