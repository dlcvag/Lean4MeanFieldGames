/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.C2Collar

/-!
# The eikonal equation and the nearest-point projection for a `C²` domain

With `d = signedDist Ω` and `C2Collar Ω δ U` (so `d` is `C²` on the open set `U ⊇ {|d| ≤ δ}`):

* `C2Collar.norm_gradient_eq_one`: `‖∇d x‖ = 1` for every `x ∈ U` (the eikonal equation); in
  particular on `frontier Ω`.
* `C2Collar.fderiv_gradient_apply_gradient`: `D²d(x) (∇d x) = 0` for `x ∈ U`.
* `C2Collar.eq_sub_smul_gradient`: a nearest frontier point `p` of `x ∈ U` with `d x ≠ 0` is
  `p = x - d x • ∇d x`; in particular nearest points are unique (`C2Collar.nearest_unique`).
* `C2Collar.gradient_nearest`: for `|d x| ≤ δ`, `∇d p = ∇d x` at the nearest point `p`.
-/

namespace AnalysisBase.Domains

open Set Metric Filter Topology

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

/-- `D f x v = ⟪∇f x, v⟫`. -/
theorem fderiv_apply_eq_inner (f : E → ℝ) (x v : E) :
    fderiv ℝ f x v = inner ℝ (gradient f x) v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- `signedDist Ω` has gradient of norm at most `1` everywhere. -/
theorem norm_gradient_signedDist_le (Ω : Set E) (x : E) : ‖gradient (signedDist Ω) x‖ ≤ 1 := by
  have h := norm_fderiv_le_of_lipschitz ℝ (signedDist_lipschitz Ω) (x₀ := x)
  have e : ‖gradient (signedDist Ω) x‖ = ‖fderiv ℝ (signedDist Ω) x‖ :=
    LinearIsometryEquiv.norm_map _ _
  rw [e]
  simpa using h

/-- Real arithmetic behind the segment formula. -/
theorem real_segment_aux {a b τ : ℝ} (_h0 : 0 ≤ τ) (_h1 : τ ≤ 1) (h : |a| = (1 - τ) * |b|)
    (hl : |b - a| ≤ τ * |b|) : a = (1 - τ) * b := by
  rw [abs_le] at hl
  rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases abs_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rw [ha] at h <;> rw [hb] at h hl <;> linarith

theorem dist_segment_right (x p : E) {τ : ℝ} (_h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    dist (x + τ • (p - x)) p = (1 - τ) * dist x p := by
  have : x + τ • (p - x) - p = (1 - τ) • (x - p) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), dist_eq_norm]

theorem dist_segment_left (x p : E) {τ : ℝ} (h0 : 0 ≤ τ) :
    dist x (x + τ • (p - x)) = τ * dist x p := by
  have : x - (x + τ • (p - x)) = (-τ) • (p - x) := by
    simp only [neg_smul]; abel
  rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg h0, dist_comm,
    dist_eq_norm]

/-- Along the segment from `x` to a nearest frontier point, `d` decreases linearly to `0`. -/
theorem signedDist_segment {x p : E} (hp : p ∈ frontier Ω)
    (hxp : dist x p = |signedDist Ω x|) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    signedDist Ω (x + τ • (p - x)) = (1 - τ) * signedDist Ω x := by
  set y := x + τ • (p - x) with hy
  have hyp := dist_segment_right x p h0 h1
  have hxy := dist_segment_left x p h0
  rw [← hy] at hyp hxy
  have hup : |signedDist Ω y| ≤ (1 - τ) * |signedDist Ω x| := by
    rw [abs_signedDist, ← hxp, ← hyp]
    exact infDist_le_dist_of_mem hp
  have hlo : (1 - τ) * |signedDist Ω x| ≤ |signedDist Ω y| := by
    have := infDist_le_infDist_add_dist (x := x) (y := y) (s := frontier Ω)
    rw [← abs_signedDist, ← abs_signedDist, hxy, hxp] at this
    linarith
  have hlip : |signedDist Ω x - signedDist Ω y| ≤ τ * |signedDist Ω x| := by
    have := (signedDist_lipschitz Ω).dist_le_mul x y
    rw [Real.dist_eq, hxy, hxp] at this
    simpa using this
  exact real_segment_aux h0 h1 (le_antisymm hup hlo) hlip

section Nontrivial

variable [Nontrivial E] {δ : ℝ} {U : Set E}

/-- `d` is differentiable on `U`. -/
theorem C2Collar.differentiableAt (h : C2Collar Ω δ U) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ (signedDist Ω) x :=
  (h.contDiffOn.differentiableOn (by norm_num)).differentiableAt (h.isOpen.mem_nhds hx)

/-- A nearest point of the frontier exists. -/
theorem C2Collar.exists_nearest (h : C2Collar Ω δ U) (x : E) :
    ∃ p ∈ frontier Ω, dist x p = |signedDist Ω x| := by
  obtain ⟨p, hp, hxp⟩ := h.isCompact_frontier.exists_infDist_eq_dist h.frontier_nonempty x
  exact ⟨p, hp, by rw [abs_signedDist, hxp]⟩

/-- The directional derivative of `d` towards a nearest frontier point is `-d x`. -/
theorem fderiv_signedDist_nearest {x p : E} (hd : DifferentiableAt ℝ (signedDist Ω) x)
    (hp : p ∈ frontier Ω) (hxp : dist x p = |signedDist Ω x|) :
    fderiv ℝ (signedDist Ω) x (p - x) = -signedDist Ω x := by
  have hlin : HasDerivAt (fun τ : ℝ => x + τ • (p - x)) (p - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (p - x)).const_add x
  have hd' : HasFDerivAt (signedDist Ω) (fderiv ℝ (signedDist Ω) x) (x + (0 : ℝ) • (p - x)) := by
    simpa using hd.hasFDerivAt
  have hg0 := hd'.comp_hasDerivAt (0 : ℝ) hlin
  have hg : HasDerivAt (fun τ : ℝ => signedDist Ω (x + τ • (p - x)))
      (fderiv ℝ (signedDist Ω) x (p - x)) 0 := hg0
  have h2 : HasDerivAt (fun τ : ℝ => (1 - τ) * signedDist Ω x) (-signedDist Ω x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const (signedDist Ω x)
  have e : (fun τ : ℝ => signedDist Ω (x + τ • (p - x))) =ᶠ[𝓝[≥] 0]
      fun τ : ℝ => (1 - τ) * signedDist Ω x := by
    filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ)] with τ hτ
    exact signedDist_segment hp hxp hτ.1 hτ.2
  have h3 : HasDerivWithinAt (fun τ : ℝ => signedDist Ω (x + τ • (p - x)))
      (-signedDist Ω x) (Ici 0) 0 :=
    h2.hasDerivWithinAt.congr_of_eventuallyEq e (by simp)
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hg.hasDerivWithinAt h3

/-- If `d x ≠ 0` and `p` is a nearest frontier point of `x`, then `p = x - d x • ∇d x` and
`‖∇d x‖ = 1`. -/
theorem eq_sub_smul_gradient_aux {x p : E} (hd : DifferentiableAt ℝ (signedDist Ω) x)
    (hp : p ∈ frontier Ω) (hxp : dist x p = |signedDist Ω x|) (hne : signedDist Ω x ≠ 0) :
    p = x - signedDist Ω x • gradient (signedDist Ω) x ∧
      ‖gradient (signedDist Ω) x‖ = 1 := by
  set a := signedDist Ω x with ha
  set g := gradient (signedDist Ω) x with hg
  have hdir : inner ℝ g (p - x) = -a := by
    rw [← fderiv_apply_eq_inner]; exact fderiv_signedDist_nearest hd hp hxp
  have hv : ‖p - x‖ = |a| := by rw [← dist_eq_norm, dist_comm]; exact hxp
  have hg1 : ‖g‖ ≤ 1 := norm_gradient_signedDist_le Ω x
  have hg2 : ‖g‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hg1
  have hsq : ‖(p - x) + a • g‖ ^ 2 ≤ 0 := by
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm, hdir, norm_smul, hv,
      Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg a]
  have h0 : (p - x) + a • g = 0 := by
    have := norm_nonneg ((p - x) + a • g)
    have h' : ‖(p - x) + a • g‖ = 0 := by nlinarith
    exact norm_eq_zero.1 h'
  have hpx : p = x - a • g := by
    calc p = x + (p - x) := by abel
      _ = x + -(a • g) := by rw [eq_neg_of_add_eq_zero_left h0]
      _ = x - a • g := by abel
  refine ⟨hpx, ?_⟩
  have h1 : ‖p - x‖ = |a| * ‖g‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul, Real.norm_eq_abs]
  rw [hv] at h1
  have hpos : 0 < |a| := abs_pos.2 hne
  nlinarith

/-- `‖∇d x‖ = 1` at points of `U` where `d x ≠ 0`. -/
theorem C2Collar.norm_gradient_eq_one_of_ne (h : C2Collar Ω δ U) {x : E} (hx : x ∈ U)
    (hne : signedDist Ω x ≠ 0) : ‖gradient (signedDist Ω) x‖ = 1 := by
  obtain ⟨p, hp, hxp⟩ := h.exists_nearest x
  exact (eq_sub_smul_gradient_aux (h.differentiableAt hx) hp hxp hne).2

/-- **Eikonal equation.**  `‖∇d x‖ = 1` for every `x ∈ U`, in particular on `frontier Ω`. -/
theorem C2Collar.norm_gradient_eq_one (h : C2Collar Ω δ U) {x : E} (hx : x ∈ U) :
    ‖gradient (signedDist Ω) x‖ = 1 := by
  by_cases hne : signedDist Ω x ≠ 0
  · exact h.norm_gradient_eq_one_of_ne hx hne
  push Not at hne
  have hp : x ∈ frontier Ω := (signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).1 hne
  have hcl : x ∈ closure Ω := frontier_subset_closure hp
  have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hcont : ContinuousAt (fun z => ‖gradient (signedDist Ω) z‖) x :=
    ((contDiffOn_gradient h.isOpen h.contDiffOn).continuousOn.continuousAt
      (h.isOpen.mem_nhds hx)).norm
  have hev : ∀ᶠ z in 𝓝[Ω] x, ‖gradient (signedDist Ω) z‖ = 1 := by
    filter_upwards [nhdsWithin_le_nhds (h.isOpen.mem_nhds hx), self_mem_nhdsWithin] with z hzU hzΩ
    refine h.norm_gradient_eq_one_of_ne hzU ?_
    exact ((signedDist_pos_iff h.isOpen_domain h.frontier_nonempty).2 hzΩ).ne'
  exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hev.mono fun z hz => hz.symm))

/-- **Consequence of the eikonal equation.**  `D²d(x) (∇d x) = 0` on `U`. -/
theorem C2Collar.fderiv_gradient_apply_gradient (h : C2Collar Ω δ U) {x : E} (hx : x ∈ U) :
    fderiv ℝ (gradient (signedDist Ω)) x (gradient (signedDist Ω) x) = 0 := by
  have hg : HasFDerivAt (gradient (signedDist Ω)) (fderiv ℝ (gradient (signedDist Ω)) x) x :=
    (differentiableAt_gradient h.isOpen h.contDiffOn hx).hasFDerivAt
  have hn := hg.norm_sq
  have hc : HasFDerivAt (fun z => ‖gradient (signedDist Ω) z‖ ^ 2)
      (0 : E →L[ℝ] ℝ) x := by
    refine (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen.mem_nhds hx] with z hz
    simp [h.norm_gradient_eq_one hz]
  have hu := hn.unique hc
  have key : ∀ w, inner ℝ (gradient (signedDist Ω) x)
      (fderiv ℝ (gradient (signedDist Ω)) x w) = 0 := by
    intro w
    have := congrArg (fun L : E →L[ℝ] ℝ => L w) hu
    simpa using this
  set w := fderiv ℝ (gradient (signedDist Ω)) x (gradient (signedDist Ω) x) with hw
  have h1 : inner ℝ w w = 0 := by
    have := inner_fderiv_gradient_symm h.isOpen h.contDiffOn hx (gradient (signedDist Ω) x) w
    rw [← hw] at this
    rw [this, real_inner_comm]
    exact key w
  exact inner_self_eq_zero.1 h1

/-- **Projection formula.**  A nearest frontier point `p` of `x ∈ U` with `d x ≠ 0` is
`x - d x • ∇d x`. -/
theorem C2Collar.eq_sub_smul_gradient (h : C2Collar Ω δ U) {x p : E} (hx : x ∈ U)
    (hne : signedDist Ω x ≠ 0) (hp : p ∈ frontier Ω) (hxp : dist x p = |signedDist Ω x|) :
    p = x - signedDist Ω x • gradient (signedDist Ω) x :=
  (eq_sub_smul_gradient_aux (h.differentiableAt hx) hp hxp hne).1

/-- The nearest frontier point of `x ∈ U` with `d x ≠ 0` is unique. -/
theorem C2Collar.nearest_unique (h : C2Collar Ω δ U) {x p q : E} (hx : x ∈ U)
    (hne : signedDist Ω x ≠ 0) (hp : p ∈ frontier Ω) (hq : q ∈ frontier Ω)
    (hxp : dist x p = |signedDist Ω x|) (hxq : dist x q = |signedDist Ω x|) : p = q := by
  rw [h.eq_sub_smul_gradient hx hne hp hxp, h.eq_sub_smul_gradient hx hne hq hxq]

/-- At a nearest frontier point `p` of `x` in the collar, `∇d p = ∇d x`. -/
theorem C2Collar.gradient_nearest (h : C2Collar Ω δ U) {x p : E}
    (hxδ : |signedDist Ω x| ≤ δ) (hne : signedDist Ω x ≠ 0) (hp : p ∈ frontier Ω)
    (hxp : dist x p = |signedDist Ω x|) :
    gradient (signedDist Ω) p = gradient (signedDist Ω) x := by
  have hx : x ∈ U := h.collar_subset hxδ
  set a := signedDist Ω x with ha
  set gx := gradient (signedDist Ω) x with hgx
  have hpx := h.eq_sub_smul_gradient hx hne hp hxp
  have e1 : x - p = a • gx := by rw [hpx, sub_sub_cancel]
  have hseg : ∀ τ ∈ Ioo (0 : ℝ) 1,
      gradient (signedDist Ω) (x + τ • (p - x)) = gx := by
    intro τ hτ
    set y := x + τ • (p - x) with hy
    have hdy : signedDist Ω y = (1 - τ) * a := signedDist_segment hp hxp hτ.1.le hτ.2.le
    have hpos : 0 < 1 - τ := by linarith [hτ.2]
    have hay : |signedDist Ω y| = (1 - τ) * |a| := by
      rw [hdy, abs_mul, abs_of_pos hpos]
    have hyU : y ∈ U := h.collar_subset (by
      change |signedDist Ω y| ≤ δ
      rw [hay]; nlinarith [abs_nonneg a, hτ.1])
    have hyne : signedDist Ω y ≠ 0 := by
      rw [hdy]; exact mul_ne_zero hpos.ne' hne
    have hyp : dist y p = |signedDist Ω y| := by
      rw [hay, dist_segment_right x p hτ.1.le hτ.2.le, hxp]
    have e2 := h.eq_sub_smul_gradient hyU hyne hp hyp
    have e3 : y - p = (1 - τ) • (x - p) := by
      simp only [hy, smul_sub, sub_smul, one_smul]; abel
    have e4 : y - p = signedDist Ω y • gradient (signedDist Ω) y := by
      rw [e2, sub_sub_cancel]
    rw [e1, smul_smul] at e3
    rw [e3, hdy] at e4
    exact (smul_right_injective E (mul_ne_zero hpos.ne' hne)) e4.symm
  have hpU : p ∈ U := h.collar_subset (by
    change |signedDist Ω p| ≤ δ
    rw [(signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2 hp]
    simpa using h.delta_pos.le)
  have hgc : ContinuousAt (gradient (signedDist Ω)) (x + (1 : ℝ) • (p - x)) := by
    have : x + (1 : ℝ) • (p - x) = p := by simp
    rw [this]
    exact (contDiffOn_gradient h.isOpen h.contDiffOn).continuousOn.continuousAt
      (h.isOpen.mem_nhds hpU)
  have hcc : ContinuousAt (fun τ : ℝ => gradient (signedDist Ω) (x + τ • (p - x))) 1 :=
    hgc.comp (f := fun τ : ℝ => x + τ • (p - x))
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have h1 := hcc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have h2 : Tendsto (fun τ : ℝ => gradient (signedDist Ω) (x + τ • (p - x))) (𝓝[<] 1)
      (𝓝 gx) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with τ hτ using (hseg τ hτ).symm
  have := tendsto_nhds_unique h1 h2
  simpa using this

end Nontrivial

end AnalysisBase.Domains
