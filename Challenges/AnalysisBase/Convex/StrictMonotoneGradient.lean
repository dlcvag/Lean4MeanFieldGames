/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Strict Convexity and Strictly Monotone Gradients

Target statements for `AnalysisBase.Convex.StrictMonotoneGradient`:

* `AnalysisBase.Convex.fderiv_strictMono_of_strictConvexOn`
* `AnalysisBase.Convex.strictConvexOn_of_fderiv_strictMono`
* `AnalysisBase.Convex.gradient_strictMono_inner_of_strictConvexOn`
* `AnalysisBase.Convex.strictConvexOn_of_gradient_strictMono_inner`
* `AnalysisBase.Convex.gradient_strictMono_dotProduct_of_strictConvexOn`
* `AnalysisBase.Convex.strictConvexOn_of_gradient_strictMono_dotProduct`
-/

open scoped BigOperators

namespace AnalysisBase.Convex

/-- If `f : E → ℝ` is strictly convex on `s` and has Fréchet derivatives `fp` at `p ∈ s` and `fq`
at `q ∈ s` with `p ≠ q`, then `0 < (fp - fq) (p - q)`. -/
theorem fderiv_strictMono_of_strictConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f)
    {p q : E} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q)
    {fp fq : E →L[ℝ] ℝ} (hfp : HasFDerivAt f fp p) (hfq : HasFDerivAt f fq q) :
    0 < (fp - fq) (p - q) := by
  sorry

/-- If `f : E → ℝ` has Fréchet derivative `df x` at every point `x` of a convex set `s` and `df`
is strictly monotone on `s`, then `f` is strictly convex on `s`. -/
theorem strictConvexOn_of_fderiv_strictMono {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {df : E → E →L[ℝ] ℝ}
    (hf : ∀ x ∈ s, HasFDerivAt f (df x) x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < (df x - df y) (x - y)) :
    StrictConvexOn ℝ s f := by
  sorry

/-- On a real inner product space, the gradient of a strictly convex function is strictly monotone:
for distinct `p, q ∈ s`, `0 < inner ℝ (gp - gq) (p - q)`. -/
theorem gradient_strictMono_inner_of_strictConvexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f)
    {p q : E} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q)
    {gp gq : E} (hgp : HasFDerivAt f (innerSL ℝ gp) p)
    (hgq : HasFDerivAt f (innerSL ℝ gq) q) :
    0 < inner ℝ (gp - gq) (p - q) := by
  sorry

/-- Conversely, on a real inner product space, a function whose gradient is strictly monotone on a
convex set `s` is strictly convex on `s`. -/
theorem strictConvexOn_of_gradient_strictMono_inner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {g : E → E}
    (hf : ∀ x ∈ s, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < inner ℝ (g x - g y) (x - y)) :
    StrictConvexOn ℝ s f := by
  sorry

/-- On coordinate space `Fin d → ℝ`, the gradient of a strictly convex function (expressed via the
coordinate functional `(∑ i, g i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)`) is strictly
monotone with respect to `dotProduct`: for distinct `p, q ∈ s`,
`0 < dotProduct (gp - gq) (p - q)`. -/
theorem gradient_strictMono_dotProduct_of_strictConvexOn {d : ℕ}
    {s : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} (hf : StrictConvexOn ℝ s f)
    {p q : Fin d → ℝ} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q)
    {gp gq : Fin d → ℝ}
    (hgp : HasFDerivAt f (∑ i : Fin d, gp i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) p)
    (hgq : HasFDerivAt f (∑ i : Fin d, gq i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) q) :
    0 < dotProduct (gp - gq) (p - q) := by
  sorry

/-- Conversely, on `Fin d → ℝ`, if `f` has gradient `g x` (via
`(∑ i, g x i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)`) on a convex set `s` and
`0 < dotProduct (g x - g y) (x - y)` for distinct `x, y ∈ s`, then `f` is strictly convex on `s`. -/
theorem strictConvexOn_of_gradient_strictMono_dotProduct {d : ℕ}
    {s : Set (Fin d → ℝ)} (hs : Convex ℝ s) {f : (Fin d → ℝ) → ℝ}
    {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf : ∀ x ∈ s,
      HasFDerivAt f (∑ i : Fin d, g x i • ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < dotProduct (g x - g y) (x - y)) :
    StrictConvexOn ℝ s f := by
  sorry

end AnalysisBase.Convex
