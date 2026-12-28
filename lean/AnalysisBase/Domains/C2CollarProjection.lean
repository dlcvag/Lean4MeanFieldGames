/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.C2CollarEikonal

/-!
# Normal lines in the collar of a `C²` domain

With `d = signedDist Ω` and `h : C2Collar Ω δ U`, `n = ∇d p` the (inward, since `d > 0` in `Ω`)
unit normal at a frontier point `p`:

* `C2Collar.gradient_add_smul_gradient`: `∇d (p + t • n) = n` for `|t| ≤ δ`.  The proof is the
  Grönwall argument: `f(s) = ∇d (p + s c n) - n` solves `f' = -c D²d f` because
  `D²d ∇d = 0`, hence `f = 0`.
* `C2Collar.signedDist_add_smul_gradient`: `d (p + t • n) = t` for `|t| ≤ δ`.
* `C2Collar.signedDist_sub_smul_gradient`: for `x` in the collar, `d (x - t • ∇d x) = d x - t`
  and `∇d (x - t • ∇d x) = ∇d x` whenever `|d x - t| ≤ δ`.
* `C2Collar.add_smul_gradient_mem`, `C2Collar.add_smul_gradient_notMem_closure`: the normal
  line enters `Ω` for `t > 0` and leaves `closure Ω` for `t < 0`.

The constant `δ` is the collar width of `C2Collar`; no further shrinking is needed.
-/

namespace AnalysisBase.Domains

open Set Metric Filter Topology

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {Ω : Set E} {δ : ℝ} {U : Set E}

/-- Frontier points lie in the collar. -/
theorem C2Collar.abs_signedDist_frontier (h : C2Collar Ω δ U) {p : E} (hp : p ∈ frontier Ω) :
    |signedDist Ω p| ≤ δ := by
  rw [(signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2 hp]
  simpa using h.delta_pos.le

/-- **Unit normal at the boundary.**  `‖∇d p‖ = 1` on the frontier. -/
theorem C2Collar.norm_gradient_frontier (h : C2Collar Ω δ U) {p : E} (hp : p ∈ frontier Ω) :
    ‖gradient (signedDist Ω) p‖ = 1 :=
  h.norm_gradient_eq_one (h.collar_subset (h.abs_signedDist_frontier hp))

/-- Points of the ray `p + s c n`, `0 ≤ s ≤ δ`, lie in the collar. -/
theorem C2Collar.ray_mem_collar (h : C2Collar Ω δ U) {p : E} (hp : p ∈ frontier Ω) {c : ℝ}
    (hc : |c| = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) δ) :
    |signedDist Ω (p + (c * s) • gradient (signedDist Ω) p)| ≤ δ := by
  have h0 := (signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2 hp
  have hl := (signedDist_lipschitz Ω).dist_le_mul (p + (c * s) • gradient (signedDist Ω) p) p
  rw [Real.dist_eq, h0, sub_zero, dist_eq_norm, add_sub_cancel_left, norm_smul,
    h.norm_gradient_frontier hp, Real.norm_eq_abs, abs_mul, hc, abs_of_nonneg hs.1] at hl
  simp only [NNReal.coe_one, one_mul, mul_one] at hl
  linarith [hs.2]

/-- Derivative of `s ↦ p + (c s) n`. -/
theorem hasDerivAt_ray (p n : E) (c s : ℝ) :
    HasDerivAt (fun s : ℝ => p + (c * s) • n) (c • n) s := by
  simpa using (((hasDerivAt_id s).const_mul c).smul_const n).const_add p

/-- **Gradient along the normal ray.** -/
theorem C2Collar.gradient_ray (h : C2Collar Ω δ U) {p : E} (hp : p ∈ frontier Ω) {c : ℝ}
    (hc : |c| = 1) :
    ∀ s ∈ Icc (0 : ℝ) δ, gradient (signedDist Ω) (p + (c * s) • gradient (signedDist Ω) p) =
      gradient (signedDist Ω) p := by
  obtain ⟨M, hM⟩ := h.exists_hessian_bound
  set n := gradient (signedDist Ω) p with hn
  set f : ℝ → E := fun s => gradient (signedDist Ω) (p + (c * s) • n) - n with hf
  set D : ℝ → E →L[ℝ] E := fun s => fderiv ℝ (gradient (signedDist Ω)) (p + (c * s) • n)
    with hD
  have hderiv : ∀ s ∈ Icc (0 : ℝ) δ, HasDerivAt f (D s (c • n)) s := by
    intro s hs
    have hU : p + (c * s) • n ∈ U := h.collar_subset (h.ray_mem_collar hp hc hs)
    have hg := (differentiableAt_gradient h.isOpen h.contDiffOn hU).hasFDerivAt
    exact (hg.comp_hasDerivAt s (hasDerivAt_ray p n c s)).sub_const n
  have hbound : ∀ s ∈ Ico (0 : ℝ) δ, ‖D s (c • n)‖ ≤ M * ‖f s‖ := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) δ := ⟨hs.1, hs.2.le⟩
    have hU : p + (c * s) • n ∈ U := h.collar_subset (h.ray_mem_collar hp hc hs')
    have hz := h.fderiv_gradient_apply_gradient hU
    have e : D s (c • n) = -(c • D s (f s)) := by
      have : c • n = -(c • f s) + c • gradient (signedDist Ω) (p + (c * s) • n) := by
        simp only [hf, smul_sub]; abel
      rw [this, map_add, map_neg, map_smul, map_smul, hz]
      simp
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs, hc, one_mul]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM _ (h.ray_mem_collar hp hc hs')) (norm_nonneg _))
  have hf0 : f 0 = 0 := by simp [hf, hn]
  have key := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := δ)
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) hf0 hbound
  intro s hs
  exact sub_eq_zero.1 (key s hs)

/-- **Value of `d` along the normal ray.** -/
theorem C2Collar.signedDist_ray (h : C2Collar Ω δ U) {p : E} (hp : p ∈ frontier Ω) {c : ℝ}
    (hc : |c| = 1) :
    ∀ s ∈ Icc (0 : ℝ) δ, signedDist Ω (p + (c * s) • gradient (signedDist Ω) p) = c * s := by
  set n := gradient (signedDist Ω) p with hn
  have hn1 : ‖n‖ = 1 := h.norm_gradient_frontier hp
  set k : ℝ → ℝ := fun s => signedDist Ω (p + (c * s) • n) - c * s with hk
  have hderiv : ∀ s ∈ Icc (0 : ℝ) δ, HasDerivAt k 0 s := by
    intro s hs
    have hU : p + (c * s) • n ∈ U := h.collar_subset (h.ray_mem_collar hp hc hs)
    have hd := (h.differentiableAt hU).hasFDerivAt
    have hcomp := hd.comp_hasDerivAt s (hasDerivAt_ray p n c s)
    have hc2 := (hasDerivAt_id s).const_mul c
    have h1 : HasDerivAt k (fderiv ℝ (signedDist Ω) (p + (c * s) • n) (c • n) - c * 1) s :=
      hcomp.sub hc2
    have e : fderiv ℝ (signedDist Ω) (p + (c * s) • n) (c • n) = c := by
      rw [fderiv_apply_eq_inner, h.gradient_ray hp hc s hs, inner_smul_right,
        real_inner_self_eq_norm_sq, hn1]
      simp
    rw [e] at h1
    simpa using h1
  have hk0 : k 0 = 0 := by
    simp [hk, (signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2 hp]
  have key := constant_of_has_deriv_right_zero (a := 0) (b := δ)
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
  intro s hs
  have := key s hs
  rw [hk0] at this
  simp only [hk] at this
  linarith

/-- **Normal line, gradient.**  `∇d (p + t • ∇d p) = ∇d p` for `p ∈ frontier Ω` and `|t| ≤ δ`. -/
theorem C2Collar.gradient_add_smul_gradient (h : C2Collar Ω δ U) {p : E} (hp : p ∈ frontier Ω)
    {t : ℝ} (ht : |t| ≤ δ) :
    gradient (signedDist Ω) (p + t • gradient (signedDist Ω) p) =
      gradient (signedDist Ω) p := by
  rcases le_total 0 t with h0 | h0
  · have := h.gradient_ray hp (c := 1) (by simp) t ⟨h0, by rwa [abs_of_nonneg h0] at ht⟩
    simpa using this
  · have := h.gradient_ray hp (c := -1) (by simp) (-t)
      ⟨by linarith, by rwa [abs_of_nonpos h0] at ht⟩
    simpa using this

/-- **Normal line, distance.**  `d (p + t • ∇d p) = t` for `p ∈ frontier Ω` and `|t| ≤ δ`. -/
theorem C2Collar.signedDist_add_smul_gradient (h : C2Collar Ω δ U) {p : E}
    (hp : p ∈ frontier Ω) {t : ℝ} (ht : |t| ≤ δ) :
    signedDist Ω (p + t • gradient (signedDist Ω) p) = t := by
  rcases le_total 0 t with h0 | h0
  · have := h.signedDist_ray hp (c := 1) (by simp) t ⟨h0, by rwa [abs_of_nonneg h0] at ht⟩
    simpa using this
  · have := h.signedDist_ray hp (c := -1) (by simp) (-t)
      ⟨by linarith, by rwa [abs_of_nonpos h0] at ht⟩
    simpa using this

/-- A point of the collar is `p + d x • ∇d p` for a frontier point `p` with `∇d p = ∇d x`. -/
theorem C2Collar.exists_foot (h : C2Collar Ω δ U) {x : E} (hxδ : |signedDist Ω x| ≤ δ) :
    ∃ p ∈ frontier Ω, gradient (signedDist Ω) p = gradient (signedDist Ω) x ∧
      x = p + signedDist Ω x • gradient (signedDist Ω) p := by
  by_cases hne : signedDist Ω x = 0
  · have hx : x ∈ frontier Ω := (signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).1 hne
    exact ⟨x, hx, rfl, by simp [hne]⟩
  · obtain ⟨p, hp, hxp⟩ := h.exists_nearest x
    have hg := h.gradient_nearest hxδ hne hp hxp
    refine ⟨p, hp, hg, ?_⟩
    rw [hg]
    have := h.eq_sub_smul_gradient (h.collar_subset hxδ) hne hp hxp
    rw [this]; abel

/-- **Normal line through a collar point.**  For `|d x| ≤ δ` and `|d x - t| ≤ δ`,
`d (x - t • ∇d x) = d x - t`. -/
theorem C2Collar.signedDist_sub_smul_gradient (h : C2Collar Ω δ U) {x : E}
    (hxδ : |signedDist Ω x| ≤ δ) {t : ℝ} (ht : |signedDist Ω x - t| ≤ δ) :
    signedDist Ω (x - t • gradient (signedDist Ω) x) = signedDist Ω x - t := by
  obtain ⟨p, hp, hg, hx⟩ := h.exists_foot hxδ
  have e : x - t • gradient (signedDist Ω) x =
      p + (signedDist Ω x - t) • gradient (signedDist Ω) p := by
    rw [hg, sub_smul]
    nth_rewrite 1 [hx]
    rw [hg]; abel
  rw [e]
  exact h.signedDist_add_smul_gradient hp ht

/-- **Gradient is constant along normal lines.**  For `|d x| ≤ δ` and `|d x - t| ≤ δ`,
`∇d (x - t • ∇d x) = ∇d x`. -/
theorem C2Collar.gradient_sub_smul_gradient (h : C2Collar Ω δ U) {x : E}
    (hxδ : |signedDist Ω x| ≤ δ) {t : ℝ} (ht : |signedDist Ω x - t| ≤ δ) :
    gradient (signedDist Ω) (x - t • gradient (signedDist Ω) x) = gradient (signedDist Ω) x := by
  obtain ⟨p, hp, hg, hx⟩ := h.exists_foot hxδ
  have e : x - t • gradient (signedDist Ω) x =
      p + (signedDist Ω x - t) • gradient (signedDist Ω) p := by
    rw [hg, sub_smul]
    nth_rewrite 1 [hx]
    rw [hg]; abel
  rw [e, h.gradient_add_smul_gradient hp ht, hg]

/-- **Outer normal.**  For `p ∈ frontier Ω` and `0 < s ≤ δ`, `p + s • ∇d p ∈ Ω`. -/
theorem C2Collar.add_smul_gradient_mem (h : C2Collar Ω δ U) {p : E} (hp : p ∈ frontier Ω)
    {s : ℝ} (hs : 0 < s) (hsδ : s ≤ δ) : p + s • gradient (signedDist Ω) p ∈ Ω := by
  rw [← signedDist_pos_iff h.isOpen_domain h.frontier_nonempty,
    h.signedDist_add_smul_gradient hp (by rwa [abs_of_pos hs])]
  exact hs

/-- For `p ∈ frontier Ω` and `-δ ≤ s < 0`, `p + s • ∇d p ∉ closure Ω`. -/
theorem C2Collar.add_smul_gradient_notMem_closure (h : C2Collar Ω δ U) {p : E}
    (hp : p ∈ frontier Ω) {s : ℝ} (hs : s < 0) (hsδ : -δ ≤ s) :
    p + s • gradient (signedDist Ω) p ∉ closure Ω := by
  rw [← signedDist_neg_iff h.isOpen_domain h.frontier_nonempty,
    h.signedDist_add_smul_gradient hp (by rw [abs_of_neg hs]; linarith)]
  exact hs

end AnalysisBase.Domains
