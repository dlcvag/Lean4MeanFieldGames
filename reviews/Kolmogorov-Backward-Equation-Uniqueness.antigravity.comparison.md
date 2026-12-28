Verdict: PASS

# Fidelity audit: `Kolmogorov-Backward-Equation-Uniqueness`

**Note:** `vault/AnalysisBase/Stochastic/Kolmogorov-Backward-Equation-Uniqueness.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.KolmogorovBackwardUniqueness`
**Declarations:** `AnalysisBase.Stochastic.hasGeneratorAt_of_isItoDiffusion_of_bounded`, `AnalysisBase.Stochastic.eq_integral_comp_of_kolmogorov_backward`
**Source:** Øksendal (6th edition, `MR2001996`), Theorem 8.1.1 b), (8.1.3)–(8.1.4), printed p. 142.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Theorem 8.1.1 b) (printed p. 142):

- `X^y` (`y ∈ ℝ^n`) are time-homogeneous Itô diffusions `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `y` at time `0`, with generator `A` (`L f` = right side of (7.3.3)).
- First, for bounded `f ∈ C^2(ℝ^n)` (without compact support), `f ∈ D_A(x)` and `A f(x) = L f(x)` for all `x` (needed to turn `A w` into `L w` in the proof).
- Second, if `w ∈ C^{1,2}(ℝ × ℝ^n)` is bounded and solves `∂w/∂t = A w` for `t > 0` (8.1.3) and `w(0, y) = f(y)` (8.1.4), then `w(t, x) = E^x[f(X_t)]` for all `t ≥ 0` and `x ∈ ℝ^n`.

## Lean signatures reviewed

```lean
theorem hasGeneratorAt_of_isItoDiffusion_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfb : ∃ M, ∀ y, |f y| ≤ M) :
    HasGeneratorAt X P f x (diffusionOperator b σ f x)

theorem eq_integral_comp_of_kolmogorov_backward {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hwc : ContinuousOn (Function.uncurry w) (Set.Ici 0 ×ˢ Set.univ))
    (hw₂ : ∀ t > 0, ContDiff ℝ 2 (w t))
    (hw₁ : ∀ t > 0, ∀ y, DifferentiableAt ℝ (fun s ↦ w s y) t)
    (hwt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ deriv (fun s ↦ w s p.2) p.1)
      (Set.Ioi 0 ×ˢ Set.univ))
    (hwb : ∃ M, ∀ t ≥ 0, ∀ y, |w t y| ≤ M)
    (hwA : ∀ t > 0, ∀ y, HasGeneratorAt (X y) P (w t) y (deriv (fun s ↦ w s y) t))
    (hw0 : ∀ y, w 0 y = f y) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    w t x = ∫ ω, f (X x t ω) ∂P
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
| `{f}`, `hf : ContDiff ℝ 2 f`, `hfb : ∃ M, ∀ y, abs (f y) ≤ M` (thm 1) | source | Bounded `C^2` function `f` (extending Theorem 7.3.3). |
| `{w}`, `hwc`, `hw₂`, `hw₁`, `hwt` (thm 2) | source | Strictly weaker regularity than `w ∈ C^{1,2}(ℝ × ℝ^n)` (only asking what the proof uses). |
| `hwb : ∃ M, ∀ t ≥ 0, ∀ y, abs (w t y) ≤ M` (thm 2) | source | Boundedness of `w` on `[0, ∞) × ℝ^n`. |
| `hwA` (thm 2) | source | PDE `∂w/∂t = A w` for `t > 0`, `y ∈ ℝ^n` (8.1.3). |
| `hw0 : ∀ y, w 0 y = f y` (thm 2) | source | Initial condition (8.1.4); `f` is automatically continuous and bounded from `hwc`, `hwb`. |
| `t : ℝ≥0`, `x : EuclideanSpace ℝ (Fin n)` (thm 2) | source | Evaluation point `(t, x)`. |

## Conclusion, edge cases, and junk values

- **Thm 1 without bounded derivatives:** Using a smooth compactly supported cutoff `χ ∈ [0, 1]` equal to `1` near `x`, Theorem 7.3.3 applies to `f χ` and `χ`, and `|E[f(1 - χ)(X_t)]| ≤ M (1 - E[χ(X_t)]) = o(t)` since `L χ(x) = 0`. So boundedness of `f` alone suffices.
- **No junk values in thm 2:** `hw₁` guarantees `deriv (fun s ↦ w s y) t` is a genuine derivative for all `t > 0`. `hwc` and `hwb` guarantee `f = w 0` is continuous and bounded, so `f (X x t ω)` is integrable (no Bochner junk value).
- **Edge case `t = 0`:** `w 0 x = f x = ∫ f (X x 0 ω) ∂P` since `X x 0 =ᵐ x`.
- **Witness dependence:** No existential witnesses in conclusions.

## Fidelity section check

The note's Fidelity section accurately documents the minimal regularity on `w`, removing `f ∈ C_0^2`, the need for thm 1 (`A w = L w` on bounded `C^2`), and the proof route without applying Dynkin's formula to a `C^{1,2}` function.

## Verdict

PASS. Both theorems faithfully formalize Øksendal's Theorem 8.1.1 b).
