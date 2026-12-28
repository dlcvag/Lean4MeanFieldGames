/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Envelope Theorems

This module collects envelope-type results.

* **A** (touching lemma): if `φ ≤ ψ` near `x` with equality at `x`, and both are differentiable at
  `x`, their derivatives agree.
* **B** (Danskin): for a compact family `f k r`, `q r = ⨆ k, f k r` has derivative `∂ᵣf (k₀, r₀)`
  at `r₀` when `k₀` is the unique maximizer; and the envelope identity for a differentiable
  maximizer without compactness.
* **C** (Legendre transform with a parameter): for `H : E → E → ℝ` (position `x`, momentum `p`),
  convex and differentiable in `p` with the lower growth `‖p‖^q / C - C ≤ H x p`, the transform
  `legendre H x v = ⨆ p, (-⟪p, v⟫ - H x p)` is finite, and satisfies the duality
  `v = -∇ₚH x p ↔ p = -∇ᵥL x v` with the envelope identity `∇ₓL x v = -∇ₓH x p`, and the
  tangent inequality.

* **D** (closed form): `max_x (a x^θ - ρ x) = (1 - θ) a (θ a / ρ)^(θ/(1-θ))`, its derivative in
  `ρ`, and monotonicity of the maximizer.

Sources: Danskin (1966); Rockafellar, *Convex Analysis*, Theorem 23.5; Evans, *Partial Differential Equations*,
2nd ed., §3.3.1; Clarke, *Optimization and Nonsmooth Analysis*, Theorem 2.8.2.
-/

open Set Filter Topology

namespace AnalysisBase.Convex

/-! ### A. The touching lemma -/

section Touching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Touching lemma.** If `φ ≤ ψ` near `x`, `φ x = ψ x`, and both have Fréchet derivatives at
`x`, then the derivatives are equal. -/
theorem hasFDerivAt_eq_of_le_of_eq {φ ψ : E → ℝ} {φ' ψ' : E →L[ℝ] ℝ} {x : E}
    (hle : ∀ᶠ y in 𝓝 x, φ y ≤ ψ y) (heq : φ x = ψ x) (hφ : HasFDerivAt φ φ' x)
    (hψ : HasFDerivAt ψ ψ' x) : φ' = ψ' := by
  have hmin : IsLocalMin (fun y => ψ y - φ y) x := by
    filter_upwards [hle] with y hy
    simp only [heq, sub_self]
    linarith
  have := hmin.hasFDerivAt_eq_zero (hψ.sub hφ)
  exact (sub_eq_zero.mp this).symm

end Touching

/-! ### C. The Legendre transform with a parameter -/

section Legendre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Legendre transform with a parameter `x`, with the sign convention
`L x v = ⨆ p, (-⟪p, v⟫ - H x p)`, that is `L x v = H(x, ·)^*(-v)`. -/
noncomputable def legendre (H : E → E → ℝ) (x v : E) : ℝ :=
  ⨆ p, (-inner ℝ p v - H x p)

/-- A convex function differentiable at `v` lies above its tangent at `v`. -/
theorem tangent_inequality {f : E → ℝ} (hc : ConvexOn ℝ univ f) {v : E}
    (hd : DifferentiableAt ℝ f v) (w : E) :
    f v + inner ℝ (gradient f v) (w - v) ≤ f w := by
  set φ : ℝ → ℝ := fun t => f (v + t • (w - v)) with hφ
  have hconv : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    have hmem := hc.2 (mem_univ (v + s • (w - v))) (mem_univ (v + t • (w - v))) ha hb hab
    have heq : v + (a • s + b • t) • (w - v) =
        a • (v + s • (w - v)) + b • (v + t • (w - v)) := by
      calc
        v + (a • s + b • t) • (w - v)
          = (a + b) • v + (a * s + b * t) • (w - v) := by
              rw [hab, one_smul]
              simp only [smul_eq_mul]
        _ = a • (v + s • (w - v)) + b • (v + t • (w - v)) := by module
    simpa only [hφ, heq] using hmem
  have h1 : HasDerivAt (fun t : ℝ => v + t • (w - v)) (w - v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - v)).const_add v
  have hf0 : HasFDerivAt f (fderiv ℝ f v) (v + (0 : ℝ) • (w - v)) := by
    simpa using hd.hasFDerivAt
  have hφd : HasDerivAt φ (fderiv ℝ f v (w - v)) 0 := hf0.comp_hasDerivAt (0 : ℝ) h1
  have hsl := hconv.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one hφd
  rw [slope_def_field] at hsl
  have hu1 : v + (1 : ℝ) • (w - v) = w := by module
  have hu0 : v + (0 : ℝ) • (w - v) = v := by module
  simp only [hφ, hu1, hu0] at hsl
  rw [inner_gradient_left]
  linarith

/-- Helper: the gradient of a sum. -/
private theorem gradient_add' {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
  refine ext_inner_right ℝ fun y => ?_
  rw [inner_add_left, inner_gradient_left, inner_gradient_left, inner_gradient_left,
    fderiv_fun_add hf hg]
  rfl

/-- Helper (first-order condition): if `g y + ⟪w, y⟫ + c` has a local minimum at `x`, where `g` is
differentiable at `x`, then `∇g x = -w`. -/
theorem gradient_eq_neg_of_isLocalMin {g : E → ℝ} {x w : E} {c : ℝ}
    (hg : DifferentiableAt ℝ g x) (hmin : IsLocalMin (fun y => g y + inner ℝ w y + c) x) :
    gradient g x = -w := by
  have hd : HasFDerivAt (fun y => g y + inner ℝ w y + c)
      (fderiv ℝ g x + innerSL ℝ w) x :=
    (hg.hasFDerivAt.add ((innerSL ℝ w).hasFDerivAt)).add_const c
  have h0 := hmin.hasFDerivAt_eq_zero hd
  refine ext_inner_right ℝ fun y => ?_
  rw [inner_gradient_left, inner_neg_left]
  have := congrArg (fun L : E →L[ℝ] ℝ => L y) h0
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, innerSL_apply_apply]
    at this
  linarith

section Growth

variable {Hx : E → ℝ} {q C : ℝ}

/-- Helper: `t ‖v‖ - t^q / C` is bounded above for `t ≥ 0`, `q > 1`, `C > 0`. -/
private theorem exists_bound_power (hq : 1 < q) (hC : 0 < C) (a : ℝ) (ha : 0 ≤ a) :
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → t * a - t ^ q / C ≤ M := by
  set T0 : ℝ := (C * (a + 1)) ^ (1 / (q - 1)) with hT0
  have hq1 : 0 < q - 1 := by linarith
  have hT0pos : 0 ≤ T0 := Real.rpow_nonneg (by positivity) _
  refine ⟨T0 * a, fun t ht => ?_⟩
  by_cases h : t ≤ T0
  · have : 0 ≤ t ^ q / C := by positivity
    nlinarith
  · push Not at h
    have hpow : C * (a + 1) ≤ t ^ (q - 1) := by
      have h1 : T0 ^ (q - 1) = C * (a + 1) := by
        rw [hT0, ← Real.rpow_mul (by positivity), one_div_mul_cancel hq1.ne', Real.rpow_one]
      rw [← h1]
      exact Real.rpow_le_rpow hT0pos h.le hq1.le
    have htpos : 0 < t := lt_of_le_of_lt hT0pos h
    have h2 : t ^ q = t * t ^ (q - 1) := by
      rw [← Real.rpow_one_add' htpos.le (by linarith)]
      ring_nf
    have h3 : t * (C * (a + 1)) ≤ t ^ q := by
      rw [h2]; exact mul_le_mul_of_nonneg_left hpow htpos.le
    have h4 : t * (a + 1) ≤ t ^ q / C := by
      rw [le_div_iff₀ hC]; linarith
    nlinarith [mul_nonneg hT0pos ha]

/-- The set of values defining the Legendre transform is bounded above. -/
theorem bddAbove_legendre_range (hq : 1 < q) (hC : 0 < C)
    (hlow : ∀ p, ‖p‖ ^ q / C - C ≤ Hx p) (v : E) :
    BddAbove (range fun p => -inner ℝ p v - Hx p) := by
  obtain ⟨M, hM⟩ := exists_bound_power hq hC ‖v‖ (norm_nonneg _)
  refine ⟨M + C, ?_⟩
  rintro _ ⟨p, rfl⟩
  have h1 : -inner ℝ p v ≤ ‖p‖ * ‖v‖ := by
    have := real_inner_le_norm (-p) v
    simpa [inner_neg_left] using this.trans (by rw [norm_neg])
  have := hM ‖p‖ (norm_nonneg _)
  linarith [hlow p]

end Growth

variable {H : E → E → ℝ} {q C : ℝ}

/-- Each value is bounded by the transform. -/
theorem le_legendre (hq : 1 < q) (hC : 0 < C) (hlow : ∀ x p, ‖p‖ ^ q / C - C ≤ H x p)
    (x p v : E) : -inner ℝ p v - H x p ≤ legendre H x v :=
  le_ciSup (bddAbove_legendre_range hq hC (hlow x) v) p

/-- **Fenchel–Young inequality** for the parametrized transform. -/
theorem fenchel_young_legendre (hq : 1 < q) (hC : 0 < C)
    (hlow : ∀ x p, ‖p‖ ^ q / C - C ≤ H x p) (x p v : E) :
    0 ≤ legendre H x v + inner ℝ p v + H x p := by
  have := le_legendre hq hC hlow x p v
  linarith

theorem legendre_le_of_forall {x v : E} {b : ℝ} (h : ∀ p, -inner ℝ p v - H x p ≤ b) :
    legendre H x v ≤ b :=
  ciSup_le h

/-- The transform is convex in `v`. -/
theorem convexOn_legendre (hq : 1 < q) (hC : 0 < C) (hlow : ∀ x p, ‖p‖ ^ q / C - C ≤ H x p)
    (x : E) : ConvexOn ℝ univ (legendre H x) := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab => ?_⟩
  refine legendre_le_of_forall fun p => ?_
  have h1 := le_legendre hq hC hlow x p v
  have h2 := le_legendre hq hC hlow x p w
  have e : -inner ℝ p (a • v + b • w) - H x p =
      a * (-inner ℝ p v - H x p) + b * (-inner ℝ p w - H x p) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have : H x p = (a + b) * H x p := by rw [hab, one_mul]
    nlinarith
  rw [e]
  simp only [smul_eq_mul]
  nlinarith

/-- The supremum is attained at `-∇ₚH`: `L x (-∇ₚH x p) = -⟪p, -∇ₚH x p⟫ - H x p`. -/
theorem legendre_neg_gradient (hq : 1 < q) (hC : 0 < C)
    (hlow : ∀ x p, ‖p‖ ^ q / C - C ≤ H x p) (hconv : ∀ x, ConvexOn ℝ univ (H x))
    (hdiff : ∀ x, Differentiable ℝ (H x)) (x p : E) :
    legendre H x (-gradient (H x) p) = -inner ℝ p (-gradient (H x) p) - H x p := by
  apply le_antisymm
  · refine legendre_le_of_forall fun p' => ?_
    have := tangent_inequality (hconv x) (hdiff x p) p'
    rw [inner_neg_right, inner_neg_right]
    rw [inner_sub_right] at this
    linarith [real_inner_comm p' (gradient (H x) p), real_inner_comm p (gradient (H x) p)]
  · exact le_legendre hq hC hlow x p _

/-- **Duality (Legendre transform with a parameter), part 1.** If `L x` is differentiable at `v`
with `∇ᵥL x v = -p`, then `v = -∇ₚH x p`, and the supremum defining `L x v` is attained at `p`:
`H x p = -⟪p, v⟫ - L x v`. -/
theorem legendre_feedback (hq : 1 < q) (hC : 0 < C)
    (hlow : ∀ x p, ‖p‖ ^ q / C - C ≤ H x p) (hconv : ∀ x, ConvexOn ℝ univ (H x))
    (hdiff : ∀ x, Differentiable ℝ (H x)) {x v p : E}
    (h : HasGradientAt (legendre H x) (-p) v) :
    v = -gradient (H x) p ∧ H x p = -inner ℝ p v - legendre H x v := by
  have hLconv := convexOn_legendre hq hC hlow x
  have hLtan := tangent_inequality hLconv h.differentiableAt
  have hgrad : gradient (legendre H x) v = -p := h.gradient
  have h1 : H x p ≤ -inner ℝ p v - legendre H x v := by
    have h0 := legendre_neg_gradient hq hC hlow hconv hdiff x p
    have := hLtan (-gradient (H x) p)
    rw [hgrad, inner_neg_left, inner_sub_right, inner_neg_right] at this
    rw [inner_neg_right] at h0
    linarith [real_inner_comm p (gradient (H x) p), real_inner_comm p v,
      real_inner_comm p (gradient (H x) p)]
  have h2 := fenchel_young_legendre hq hC hlow x p v
  have heq : H x p = -inner ℝ p v - legendre H x v := by linarith
  refine ⟨?_, heq⟩
  have hloc : IsLocalMin (fun p' => H x p' + inner ℝ v p' + legendre H x v) p := by
    refine Eventually.of_forall fun p' => ?_
    have := fenchel_young_legendre hq hC hlow x p' v
    simp only
    linarith [real_inner_comm p v, real_inner_comm p' v]
  have := gradient_eq_neg_of_isLocalMin (hdiff x p) hloc
  rw [this, neg_neg]

/-- **Duality, part 2 (converse).** If `v = -∇ₚH x p` and `L x` is differentiable at `v`, then
`∇ᵥL x v = -p`. -/
theorem gradient_legendre_of_feedback (hq : 1 < q) (hC : 0 < C)
    (hlow : ∀ x p, ‖p‖ ^ q / C - C ≤ H x p) (hconv : ∀ x, ConvexOn ℝ univ (H x))
    (hdiff : ∀ x, Differentiable ℝ (H x)) {x v p : E} (hv : v = -gradient (H x) p)
    (hL : DifferentiableAt ℝ (legendre H x) v) :
    gradient (legendre H x) v = -p := by
  have heq := legendre_neg_gradient hq hC hlow hconv hdiff x p
  rw [← hv] at heq
  have hloc : IsLocalMin (fun w => legendre H x w + inner ℝ p w + H x p) v := by
    refine Eventually.of_forall fun w => ?_
    have := fenchel_young_legendre hq hC hlow x p w
    simp only
    linarith [real_inner_comm p v, real_inner_comm p w]
  exact gradient_eq_neg_of_isLocalMin hL hloc

/-- **The envelope identity.** If `∇ᵥL x v = -p` and `y ↦ H y p`, `y ↦ L y v` are differentiable at
`x`, then `∇ₓL x v = -∇ₓH x p`. -/
theorem gradient_legendre_position (hq : 1 < q) (hC : 0 < C)
    (hlow : ∀ x p, ‖p‖ ^ q / C - C ≤ H x p) (hconv : ∀ x, ConvexOn ℝ univ (H x))
    (hdiff : ∀ x, Differentiable ℝ (H x)) {x v p : E}
    (h : HasGradientAt (legendre H x) (-p) v)
    (hHx : DifferentiableAt ℝ (fun y => H y p) x)
    (hLx : DifferentiableAt ℝ (fun y => legendre H y v) x) :
    gradient (fun y => legendre H y v) x = -gradient (fun y => H y p) x := by
  obtain ⟨-, hE⟩ := legendre_feedback hq hC hlow hconv hdiff h
  have hloc : IsLocalMin
      (fun y => (legendre H y v + H y p) + inner ℝ (0 : E) y + inner ℝ p v) x := by
    refine Eventually.of_forall fun y => ?_
    have := fenchel_young_legendre hq hC hlow y p v
    simp only [inner_zero_left, add_zero]
    linarith [hE]
  have := gradient_eq_neg_of_isLocalMin (g := fun y => legendre H y v + H y p)
    (hLx.fun_add hHx) hloc
  rw [gradient_add' hLx hHx, neg_zero] at this
  exact eq_neg_of_add_eq_zero_left this

end Legendre

/-! ### D. Closed-form maximum of a concave power minus a linear term -/

section PowerMinusLinear

/-- Helper: the key estimate with the maximizer `xs = (θ a / ρ)^(1/(1-θ))`; strict away from
`xs`. -/
private theorem powerMinusLinear_core {a θ ρ xs : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hρ : 0 < ρ) (hxs : xs = (θ * a / ρ) ^ (1 / (1 - θ))) {x : ℝ} (hx : 0 ≤ x) :
    a * x ^ θ - ρ * x ≤ (1 - θ) * a * xs ^ θ ∧
      (x ≠ xs → a * x ^ θ - ρ * x < (1 - θ) * a * xs ^ θ) := by
  have hb : 0 < θ * a / ρ := by positivity
  have hxpos : 0 < xs := by rw [hxs]; positivity
  have h1θ : 0 < 1 - θ := by linarith
  have hxs1 : xs ^ (1 - θ) = θ * a / ρ := by
    rw [hxs, ← Real.rpow_mul hb.le, one_div_mul_cancel h1θ.ne', Real.rpow_one]
  have hsplit : xs = xs ^ θ * (θ * a / ρ) := by
    conv_lhs => rw [← Real.rpow_one xs, show (1 : ℝ) = θ + (1 - θ) by ring,
      Real.rpow_add hxpos, hxs1]
  have hkey : ρ * xs = θ * a * xs ^ θ := by
    have : ρ * xs = ρ * (xs ^ θ * (θ * a / ρ)) := by rw [← hsplit]
    rw [this]; field_simp
  have hA : 0 < a * xs ^ θ := mul_pos ha (Real.rpow_pos_of_pos hxpos _)
  set s : ℝ := x / xs - 1 with hs
  have hs1 : -1 ≤ s := by
    have : 0 ≤ x / xs := div_nonneg hx hxpos.le
    linarith
  have hxe : x = xs * (1 + s) := by
    rw [hs]; field_simp; ring
  have hxθ : x ^ θ = xs ^ θ * (1 + s) ^ θ := by
    conv_lhs => rw [hxe]
    exact Real.mul_rpow hxpos.le (by linarith)
  have hρx : ρ * x = θ * (a * xs ^ θ) * (1 + s) := by
    conv_lhs => rw [hxe]
    rw [← mul_assoc, hkey]; ring
  have hax : a * x ^ θ = (a * xs ^ θ) * (1 + s) ^ θ := by rw [hxθ]; ring
  constructor
  · have hbern := rpow_one_add_le_one_add_mul_self hs1 hθ.le hθ1.le
    have := mul_le_mul_of_nonneg_left hbern hA.le
    rw [hax, hρx]
    nlinarith
  · intro hne
    have hs0 : s ≠ 0 := by
      intro h0
      apply hne
      rw [hxe, h0]; ring
    have hbern := rpow_one_add_lt_one_add_mul_self hs1 hs0 hθ hθ1
    have := mul_lt_mul_of_pos_left hbern hA
    rw [hax, hρx]
    nlinarith

private theorem rpow_xs {a θ ρ xs : ℝ} (hθ1 : θ < 1) (hb : 0 < θ * a / ρ)
    (hxs : xs = (θ * a / ρ) ^ (1 / (1 - θ))) :
    xs ^ θ = (θ * a / ρ) ^ (θ / (1 - θ)) := by
  rw [hxs, ← Real.rpow_mul hb.le]
  congr 1
  ring

/-- **Closed-form maximum.** For `a, ρ > 0` and `0 < θ < 1`,
`a x^θ - ρ x ≤ (1 - θ) a (θ a / ρ)^(θ/(1-θ))` for all `x ≥ 0`. -/
theorem powerMinusLinear_le {a θ ρ x : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hρ : 0 < ρ) (hx : 0 ≤ x) :
    a * x ^ θ - ρ * x ≤ (1 - θ) * a * (θ * a / ρ) ^ (θ / (1 - θ)) := by
  have hb : 0 < θ * a / ρ := by positivity
  rw [← rpow_xs hθ1 hb rfl]
  exact (powerMinusLinear_core ha hθ hθ1 hρ rfl hx).1

/-- Equality holds exactly at `x* = (θ a / ρ)^(1/(1-θ))`. -/
theorem powerMinusLinear_eq_iff {a θ ρ x : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hρ : 0 < ρ) (hx : 0 ≤ x) :
    a * x ^ θ - ρ * x = (1 - θ) * a * (θ * a / ρ) ^ (θ / (1 - θ)) ↔
      x = (θ * a / ρ) ^ (1 / (1 - θ)) := by
  have hb : 0 < θ * a / ρ := by positivity
  rw [← rpow_xs hθ1 hb rfl]
  obtain ⟨hle, hlt⟩ := powerMinusLinear_core ha hθ hθ1 hρ rfl hx
  constructor
  · intro h
    by_contra hne
    exact (hlt hne).ne h
  · intro h
    exact le_antisymm hle (by
      have hxpos : 0 < (θ * a / ρ) ^ (1 / (1 - θ)) := by positivity
      have h1θ : 0 < 1 - θ := by linarith
      have hxs1 : ((θ * a / ρ) ^ (1 / (1 - θ))) ^ (1 - θ) = θ * a / ρ := by
        rw [← Real.rpow_mul hb.le, one_div_mul_cancel h1θ.ne', Real.rpow_one]
      set xs := (θ * a / ρ) ^ (1 / (1 - θ))
      have hsplit : xs = xs ^ θ * (θ * a / ρ) := by
        conv_lhs => rw [← Real.rpow_one xs, show (1 : ℝ) = θ + (1 - θ) by ring,
          Real.rpow_add hxpos, hxs1]
      have hkey : ρ * xs = θ * a * xs ^ θ := by
        have : ρ * xs = ρ * (xs ^ θ * (θ * a / ρ)) := by rw [← hsplit]
        rw [this]; field_simp
      rw [h, hkey]; linarith)

/-- The maximal value `q ρ = (1 - θ) a (θ a / ρ)^(θ/(1-θ))` is differentiable in `ρ > 0` with
derivative `-x*(ρ)`, where `x*(ρ) = (θ a / ρ)^(1/(1-θ))` is the maximizer. -/
theorem hasDerivAt_powerMinusLinear_max {a θ ρ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hρ : 0 < ρ) :
    HasDerivAt (fun ρ => (1 - θ) * a * (θ * a / ρ) ^ (θ / (1 - θ)))
      (-(θ * a / ρ) ^ (1 / (1 - θ))) ρ := by
  have hb : 0 < θ * a / ρ := by positivity
  have h1θ : 0 < 1 - θ := by linarith
  have hg : HasDerivAt (fun ρ : ℝ => θ * a / ρ) (-(θ * a) / ρ ^ 2) ρ := by
    have := (hasDerivAt_inv hρ.ne').const_mul (θ * a)
    simp only [← div_eq_mul_inv] at this
    convert this using 1
    field_simp
  have h2 := (hg.rpow_const (p := θ / (1 - θ)) (Or.inl hb.ne')).const_mul ((1 - θ) * a)
  convert h2 using 1
  set e : ℝ := θ / (1 - θ) with he
  set b : ℝ := θ * a / ρ with hbdef
  have h3 : b ^ (1 / (1 - θ)) = b ^ e * b := by
    rw [← Real.rpow_add_one hb.ne']
    congr 1
    rw [he]; field_simp; ring
  have h4 : b ^ (e - 1) = b ^ e / b := Real.rpow_sub_one hb.ne' e
  rw [h3, h4]
  have h5 : (1 - θ) * a * e = θ * a := by rw [he]; field_simp
  have h6 : θ * a = b * ρ := by rw [hbdef]; field_simp
  have h7 : (1 - θ) * a * (-(θ * a) / ρ ^ 2 * e * (b ^ e / b)) =
      -(((1 - θ) * a * e) * (θ * a)) / ρ ^ 2 * (b ^ e / b) := by ring
  rw [h7, h5, h6]
  field_simp

/-- The maximizer `x*(ρ) = (θ a / ρ)^(1/(1-θ))` is strictly decreasing in `ρ > 0`. -/
theorem strictAntiOn_powerMinusLinear_argmax {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hθ1 : θ < 1) :
    StrictAntiOn (fun ρ : ℝ => (θ * a / ρ) ^ (1 / (1 - θ))) (Ioi 0) := by
  intro ρ₁ h₁ ρ₂ h₂ hlt
  have h1θ : 0 < 1 - θ := by linarith
  have hlt' : θ * a / ρ₂ < θ * a / ρ₁ := div_lt_div_of_pos_left (by positivity) h₁ hlt
  exact Real.rpow_lt_rpow (by have : 0 < ρ₂ := h₂; positivity) hlt' (by positivity)

end PowerMinusLinear

/-! ### B. Danskin's theorem -/

section Danskin

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]

/-- Helper: mean value theorem for a function differentiable on a ball around `r₀`:
`g (r₀ + h) - g r₀ = h * g' ξ` with `|ξ - r₀| ≤ |h|`. -/
private theorem exists_mvt_near {g g' : ℝ → ℝ} {r₀ δ : ℝ}
    (hg : ∀ r ∈ Metric.ball r₀ δ, HasDerivAt g (g' r) r) {h : ℝ} (hh : |h| < δ) :
    ∃ ξ, |ξ - r₀| ≤ |h| ∧ g (r₀ + h) - g r₀ = h * g' ξ := by
  have hball : ∀ x, |x - r₀| ≤ |h| → x ∈ Metric.ball r₀ δ := fun x hx => by
    rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_le_of_lt hx hh
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have hab : r₀ + h < r₀ := by linarith
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g g' hab
      (fun x hx => (hg x (hball x (by
        rw [abs_of_neg hneg, abs_le]; constructor <;> linarith [hx.1, hx.2]))).continuousAt
        |>.continuousWithinAt)
      (fun x hx => hg x (hball x (by
        rw [abs_of_neg hneg, abs_le]; constructor <;> linarith [hx.1, hx.2])))
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_neg hneg, abs_le]; constructor <;> linarith [hc.1, hc.2]
    · have hne : r₀ - (r₀ + h) ≠ 0 := by linarith
      rw [eq_div_iff hne] at hcd
      nlinarith [hcd]
  · exact ⟨r₀, by simp, by simp⟩
  · have hab : r₀ < r₀ + h := by linarith
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g g' hab
      (fun x hx => (hg x (hball x (by
        rw [abs_of_pos hpos, abs_le]; constructor <;> linarith [hx.1, hx.2]))).continuousAt
        |>.continuousWithinAt)
      (fun x hx => hg x (hball x (by
        rw [abs_of_pos hpos, abs_le]; constructor <;> linarith [hx.1, hx.2])))
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_pos hpos, abs_le]; constructor <;> linarith [hc.1, hc.2]
    · have hne : r₀ + h - r₀ ≠ 0 := by linarith
      rw [eq_div_iff hne] at hcd
      nlinarith [hcd]

/-- **Danskin's theorem** (unique maximizer). Let `K` be compact, `I ⊆ ℝ` open, `f : K × I → ℝ`
jointly continuous with `∂ᵣf` jointly continuous. If `k₀` is the unique maximizer of
`f (·, r₀)`, then `q r = ⨆ k, f k r` is differentiable at `r₀` with `q' (r₀) = ∂ᵣf (k₀, r₀)`. -/
theorem danskin_hasDerivAt {I : Set ℝ} (hI : IsOpen I) {f : K → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ I))
    {f' : K → ℝ → ℝ} (hf' : ∀ k, ∀ r ∈ I, HasDerivAt (f k) (f' k r) r)
    (hf'c : ContinuousOn (Function.uncurry f') (univ ×ˢ I)) {r₀ : ℝ} (hr₀ : r₀ ∈ I)
    {k₀ : K} (hk₀ : ∀ k, f k r₀ ≤ f k₀ r₀) (huniq : ∀ k, f k r₀ = f k₀ r₀ → k = k₀) :
    HasDerivAt (fun r => ⨆ k, f k r) (f' k₀ r₀) r₀ := by
  have hprod : IsOpen ((univ : Set K) ×ˢ I) := isOpen_univ.prod hI
  have hfat : ∀ k, ∀ r ∈ I, ContinuousAt (Function.uncurry f) (k, r) := fun k r hr =>
    hf.continuousAt (hprod.mem_nhds ⟨mem_univ _, hr⟩)
  have hf'at : ∀ k, ∀ r ∈ I, ContinuousAt (Function.uncurry f') (k, r) := fun k r hr =>
    hf'c.continuousAt (hprod.mem_nhds ⟨mem_univ _, hr⟩)
  have hcont_k : ∀ r ∈ I, Continuous fun k => f k r := fun r hr =>
    continuous_iff_continuousAt.2 fun k =>
      (hfat k r hr).comp (f := fun k' : K => (k', r)) (x := k)
        (continuousAt_id.prodMk continuousAt_const)
  have hmax : ∀ r ∈ I, ∃ k, ∀ k', f k' r ≤ f k r := fun r hr => by
    obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hcont_k r hr).continuousOn
    exact ⟨k, fun k' => hk (mem_univ k')⟩
  have hbdd : ∀ r ∈ I, BddAbove (range fun k => f k r) := fun r hr => by
    obtain ⟨k, hk⟩ := hmax r hr
    exact ⟨f k r, forall_mem_range.2 hk⟩
  have hq : ∀ r ∈ I, ∀ k, (∀ k', f k' r ≤ f k r) → ⨆ k, f k r = f k r :=
    fun r hr k hk => le_antisymm (ciSup_le hk) (le_ciSup (hbdd r hr) k)
  have hq₀ : ⨆ k, f k r₀ = f k₀ r₀ := hq r₀ hr₀ k₀ hk₀
  have hqge : ∀ r ∈ I, ∀ k, f k r ≤ ⨆ k, f k r := fun r hr k => le_ciSup (hbdd r hr) k
  -- neighbourhood facts
  have ht : Tendsto (fun h : ℝ => r₀ + h) (𝓝 0) (𝓝 r₀) := by
    simpa using (tendsto_const_nhds.add tendsto_id : Tendsto (fun h : ℝ => r₀ + h) (𝓝 0)
      (𝓝 (r₀ + 0)))
  have hevI : ∀ᶠ h in 𝓝 (0 : ℝ), r₀ + h ∈ I := ht.eventually (hI.mem_nhds hr₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI r₀ hr₀
  -- selection of maximizers
  have hsel : ∀ h : ℝ, ∃ k, r₀ + h ∈ I → ∀ k', f k' (r₀ + h) ≤ f k (r₀ + h) := fun h => by
    by_cases hh : r₀ + h ∈ I
    · obtain ⟨k, hk⟩ := hmax _ hh
      exact ⟨k, fun _ => hk⟩
    · exact ⟨k₀, fun h' => absurd h' hh⟩
  choose kh hkh using hsel
  -- the maximizers converge to `k₀`
  have hkh_tendsto : Tendsto kh (𝓝 0) (𝓝 k₀) := by
    refine tendsto_nhds_of_unique_mapClusterPt fun k' hk' => ?_
    have hmaxk' : ∀ k, f k r₀ ≤ f k' r₀ := by
      intro k
      by_contra hlt
      push Not at hlt
      set c : ℝ := (f k' r₀ + f k r₀) / 2 with hc
      have hc1 : f k' r₀ < c := by rw [hc]; linarith
      have hc2 : c < f k r₀ := by rw [hc]; linarith
      -- eventually `c < f k (r₀ + h)`
      have hA : ∀ᶠ h in 𝓝 (0 : ℝ), c < f k (r₀ + h) := by
        have hcA : ContinuousAt (fun h : ℝ => f k (r₀ + h)) 0 := by
          exact (hfat k r₀ hr₀).comp_of_eq (f := fun h : ℝ => (k, r₀ + h)) (x := 0)
            (continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)) (by simp)
        exact hcA.eventually (lt_mem_nhds (by simpa using hc2))
      -- frequently `f (kh h) (r₀ + h) < c`
      have hB : ∃ᶠ h in 𝓝 (0 : ℝ), f (kh h) (r₀ + h) < c := by
        have hW : {z : K × ℝ | Function.uncurry f z < c} ∈ 𝓝 (k', r₀) :=
          (hfat k' r₀ hr₀).eventually (gt_mem_nhds hc1)
        obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
        have hfreq := mapClusterPt_iff_frequently.mp hk' U hU
        have hVev : ∀ᶠ h in 𝓝 (0 : ℝ), r₀ + h ∈ V := ht.eventually hV
        refine (hfreq.and_eventually hVev).mono fun h hh => ?_
        have := hUV (show (kh h, r₀ + h) ∈ U ×ˢ V from ⟨hh.1, hh.2⟩)
        simpa [Function.uncurry] using this
      obtain ⟨h, h1, h2, h3⟩ := (hB.and_eventually (hA.and hevI)).exists
      have := hkh h h3 k
      linarith
    exact huniq k' (le_antisymm (hk₀ k') (hmaxk' k₀))
  -- the mean value points
  have hmvt : ∀ h : ℝ, ∃ ξ, |h| < δ → |ξ - r₀| ≤ |h| ∧
      f (kh h) (r₀ + h) - f (kh h) r₀ = h * f' (kh h) ξ := fun h => by
    by_cases hh : |h| < δ
    · obtain ⟨ξ, hξ1, hξ2⟩ := exists_mvt_near (g := f (kh h)) (g' := f' (kh h))
        (fun r hr => hf' _ r (hball hr)) hh
      exact ⟨ξ, fun _ => ⟨hξ1, hξ2⟩⟩
    · exact ⟨r₀, fun h' => absurd h' hh⟩
  choose ξ hξ using hmvt
  have hξ_tendsto : Tendsto ξ (𝓝 0) (𝓝 r₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_norm_zero : Tendsto (fun h : ℝ => ‖h‖) (𝓝 0) (𝓝 0))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    have hh' : |h| < δ := by simpa [Real.dist_eq] using hh
    rw [Real.dist_eq, Real.norm_eq_abs]
    exact (hξ h hh').1
  have hpair : Tendsto (fun h => (kh h, ξ h)) (𝓝 0) (𝓝 (k₀, r₀)) :=
    hkh_tendsto.prodMk_nhds hξ_tendsto
  have hf'lim : Tendsto (fun h => f' (kh h) (ξ h)) (𝓝 0) (𝓝 (f' k₀ r₀)) :=
    (hf'at k₀ r₀ hr₀).tendsto.comp hpair
  -- conclusion
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hlow := (hasDerivAt_iff_isLittleO_nhds_zero.1 (hf' k₀ r₀ hr₀)).def hε
  have hup := (Metric.tendsto_nhds.1 hf'lim) ε hε
  filter_upwards [hlow, hup, hevI, Metric.ball_mem_nhds (0 : ℝ) hδ] with h h1 h2 h3 h4
  have h4' : |h| < δ := by simpa [Real.dist_eq] using h4
  simp only [smul_eq_mul, Real.norm_eq_abs, Real.dist_eq] at h1 h2 ⊢
  rw [abs_le] at h1 ⊢
  have hqh : ⨆ k, f k (r₀ + h) = f (kh h) (r₀ + h) := hq _ h3 _ (hkh h h3)
  have hmv := (hξ h h4').2
  have hlt : |f' (kh h) (ξ h) - f' k₀ r₀| < ε := h2
  rw [abs_lt] at hlt
  constructor
  · have := hqge _ h3 k₀
    rw [hq₀]
    nlinarith [h1.1]
  · rw [hqh, hq₀]
    have hle := hk₀ (kh h)
    have habs : h * (f' (kh h) (ξ h) - f' k₀ r₀) ≤ ε * |h| := by
      calc h * (f' (kh h) (ξ h) - f' k₀ r₀) ≤ |h * (f' (kh h) (ξ h) - f' k₀ r₀)| := le_abs_self _
        _ = |h| * |f' (kh h) (ξ h) - f' k₀ r₀| := abs_mul _ _
        _ ≤ |h| * ε := by gcongr
        _ = ε * |h| := mul_comm _ _
    nlinarith [hmv, habs]

/-- **Envelope identity with a differentiable maximizer** (no compactness). If `k r` maximizes
`f (·, r)` for `r` near `r₀`, `k` is differentiable at `r₀`, and `(z, r) ↦ f z r` has a Fréchet
derivative `D` at `(k r₀, r₀)`, then `r ↦ ⨆ z, f z r` has derivative `D (0, 1)` (the partial
derivative in `r`) at `r₀`. -/
theorem hasDerivAt_iSup_of_maximizer {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ → ℝ} {k : ℝ → F} {r₀ : ℝ} {k' : F} {D : F × ℝ →L[ℝ] ℝ}
    (hmax : ∀ᶠ r in 𝓝 r₀, ∀ z, f z r ≤ f (k r) r)
    (hk : HasDerivAt k k' r₀) (hf : HasFDerivAt (Function.uncurry f) D (k r₀, r₀)) :
    HasDerivAt (fun r => ⨆ z, f z r) (D (0, 1)) r₀ := by
  have hq : ∀ᶠ r in 𝓝 r₀, (⨆ z, f z r) = f (k r) r := by
    filter_upwards [hmax] with r hr
    exact le_antisymm (ciSup_le hr) (le_ciSup ⟨f (k r) r, forall_mem_range.2 hr⟩ (k r))
  have hcomp : HasDerivAt (fun r => f (k r) r) (D (k', 1)) r₀ := by
    have hl : HasDerivAt (fun r => (k r, r)) (k', 1) r₀ := hk.prodMk (hasDerivAt_id r₀)
    have h := HasFDerivAt.comp_hasDerivAt (f := fun r => (k r, r)) r₀ hf hl
    simpa [Function.comp_def, Function.uncurry] using h
  -- first-order condition in the `z` variable
  have hz : HasFDerivAt (fun z : F => f z r₀) (D.comp (ContinuousLinearMap.inl ℝ F ℝ)) (k r₀) := by
    have h1 : HasFDerivAt (fun z : F => (z, r₀)) (ContinuousLinearMap.inl ℝ F ℝ) (k r₀) :=
      (hasFDerivAt_id (k r₀)).prodMk (hasFDerivAt_const r₀ (k r₀))
    exact hf.comp (k r₀) h1
  have hloc : IsLocalMax (fun z : F => f z r₀) (k r₀) :=
    Eventually.of_forall fun z => hmax.self_of_nhds z
  have hzero := hloc.hasFDerivAt_eq_zero hz
  have hk0 : D (k', 0) = 0 := by
    have := congrArg (fun L : F →L[ℝ] ℝ => L k') hzero
    simpa using this
  have : D (k', 1) = D (0, 1) := by
    have e : ((k', (1 : ℝ)) : F × ℝ) = (k', 0) + (0, 1) := by simp
    rw [e, map_add, hk0, zero_add]
  rw [← this]
  exact hcomp.congr_of_eventuallyEq hq

end Danskin

end AnalysisBase.Convex
