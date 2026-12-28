/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.CollarReflection

/-!
# Reflection across the boundary of a `C²` domain: regularity

With `d = signedDist Ω`, `h : C2Collar Ω δ U` and `R = collarReflection Ω`:

* `C2Collar.contDiffOn_collarReflection`: `R` is `C¹` on `U`, in particular on the open strip
  `{|d| < δ}` (`C2Collar.isOpen_strip`).
* `C2Collar.fderiv_collarReflection_apply`: for `x ∈ U`,
  `D R(x) v = v - 2 ⟪∇d x, v⟫ ∇d x - 2 d(x) D²d(x) v`,
  that is `DR = I - 2 ∇d ⊗ ∇d - 2 d D²d`.
* `C2Collar.fderiv_collarReflection_comp`: `DR(R x) ∘ DR(x) = id` for `|d x| < δ`
  (differentiate `R ∘ R = id`), hence `det DR(x) ≠ 0`.
* `C2Collar.norm_fderiv_collarReflection_le`: `‖DR(x)‖ ≤ 1 + 2 |d x| M` where `M` bounds the
  Hessian `‖D(∇d)‖` on the collar.
* `abs_det_le_opNorm_pow`: `|det A| ≤ ‖A‖ ^ (dim E)` and, from it,
  `C2Collar.le_abs_det_fderiv_collarReflection`: `(1 + 2 ε M)⁻¹ ^ (dim E) ≤ |det DR(x)|` on
  `{|d| < ε}`, `ε ≤ δ`.
* `C2Collar.norm_collarReflection_sub_le`: `R` is `(1 + 2 ε M)`-Lipschitz on every convex subset
  of the strip `{|d| < ε}`.
-/

namespace AnalysisBase.Domains

open Set Metric MeasureTheory

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

/-- `|det A| ≤ ‖A‖ ^ dim E` for an operator on a finite-dimensional real inner product space. -/
theorem abs_det_le_opNorm_pow (A : E →L[ℝ] E) : |A.det| ≤ ‖A‖ ^ Module.finrank ℝ E := by
  borelize E
  have hpos : (volume : Measure E) (ball 0 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 one_pos).ne'
  have hfin : (volume : Measure E) (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h1 : (volume : Measure E) (A '' ball 0 1) =
      ENNReal.ofReal |A.det| * (volume : Measure E) (ball 0 1) :=
    Measure.addHaar_image_linearMap volume A.toLinearMap (ball 0 1)
  have h2 : A '' ball (0 : E) 1 ⊆ closedBall 0 ‖A‖ := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    rw [mem_closedBall_zero_iff]
    calc ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
      _ ≤ ‖A‖ * 1 := by gcongr
      _ = ‖A‖ := mul_one _
  have h3 : (volume : Measure E) (closedBall (0 : E) ‖A‖) =
      ENNReal.ofReal (‖A‖ ^ Module.finrank ℝ E) * (volume : Measure E) (ball 0 1) :=
    Measure.addHaar_closedBall (volume : Measure E) (0 : E) (norm_nonneg A)
  have h4 := measure_mono (μ := (volume : Measure E)) h2
  rw [h1, h3] at h4
  have h5 := (ENNReal.mul_le_mul_iff_left hpos hfin).1 h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5

/-- The reflection `v ↦ v - 2 ⟪g, v⟫ g` in the hyperplane `g⊥` is an isometry for a unit `g`. -/
theorem norm_sub_two_inner_smul {g : E} (hg : ‖g‖ = 1) (v : E) :
    ‖v - (2 * inner ℝ g v) • g‖ = ‖v‖ := by
  have h : ‖v - (2 * inner ℝ g v) • g‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, hg, real_inner_comm g v,
      Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

section Collar

variable [Nontrivial E] {δ : ℝ} {U : Set E}

/-- The open strip `{|d| < δ}` is open and contained in `U`. -/
theorem C2Collar.isOpen_strip (h : C2Collar Ω δ U) :
    IsOpen {x | |signedDist Ω x| < δ} ∧ {x | |signedDist Ω x| < δ} ⊆ U :=
  ⟨h.contDiffOn_open_collar.1, fun x hx =>
    h.collar_subset (show |signedDist Ω x| ≤ δ from le_of_lt hx)⟩

/-- **`R` is `C¹`** on `U` (so on the open strip `{|d| < δ}`). -/
theorem C2Collar.contDiffOn_collarReflection (h : C2Collar Ω δ U) :
    ContDiffOn ℝ 1 (collarReflection Ω) U := by
  have hd : ContDiffOn ℝ 1 (signedDist Ω) U := h.contDiffOn.of_le (by norm_num)
  have hg := contDiffOn_gradient h.isOpen h.contDiffOn
  exact contDiffOn_id.sub ((contDiffOn_const.mul hd).smul hg)

/-- The Fréchet derivative of `R` at `x ∈ U`, as a continuous linear map. -/
theorem C2Collar.hasFDerivAt_collarReflection (h : C2Collar Ω δ U) {x : E} (hx : x ∈ U) :
    HasFDerivAt (collarReflection Ω)
      (ContinuousLinearMap.id ℝ E - ((2 * signedDist Ω x) •
        fderiv ℝ (gradient (signedDist Ω)) x +
        ((2 : ℝ) • fderiv ℝ (signedDist Ω) x).smulRight (gradient (signedDist Ω) x))) x := by
  have hd := ((h.differentiableAt hx).hasFDerivAt).const_mul (2 : ℝ)
  have hg := (differentiableAt_gradient h.isOpen h.contDiffOn hx).hasFDerivAt
  exact (hasFDerivAt_id x).sub (hd.smul hg)

/-- **Derivative of the reflection**: `DR(x) v = v - 2 ⟪∇d x, v⟫ ∇d x - 2 d(x) D²d(x) v`,
i.e. `DR = I - 2 ∇d ⊗ ∇d - 2 d D²d`, for `x ∈ U`. -/
theorem C2Collar.fderiv_collarReflection_apply (h : C2Collar Ω δ U) {x : E} (hx : x ∈ U)
    (v : E) :
    fderiv ℝ (collarReflection Ω) x v =
      v - (2 * inner ℝ (gradient (signedDist Ω) x) v) • gradient (signedDist Ω) x -
        (2 * signedDist Ω x) • fderiv ℝ (gradient (signedDist Ω)) x v := by
  rw [(h.hasFDerivAt_collarReflection hx).fderiv]
  simp only [sub_apply, ContinuousLinearMap.id_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, fderiv_apply_eq_inner, smul_eq_mul]
  abel

/-- `R` is differentiable at points of `U`. -/
theorem C2Collar.differentiableAt_collarReflection (h : C2Collar Ω δ U) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ (collarReflection Ω) x :=
  (h.hasFDerivAt_collarReflection hx).differentiableAt

/-- **Chain rule for `R ∘ R = id`.**  For `|d x| < δ`, `DR(R x) ∘ DR(x) = id`. -/
theorem C2Collar.fderiv_collarReflection_comp (h : C2Collar Ω δ U) {x : E}
    (hx : |signedDist Ω x| < δ) :
    (fderiv ℝ (collarReflection Ω) (collarReflection Ω x)).comp
        (fderiv ℝ (collarReflection Ω) x) = ContinuousLinearMap.id ℝ E := by
  have hx' : |signedDist Ω (collarReflection Ω x)| < δ := by
    rwa [h.signedDist_collarReflection hx.le, abs_neg]
  have hxU : x ∈ U := h.collar_subset hx.le
  have hRU : collarReflection Ω x ∈ U := h.collar_subset hx'.le
  have h1 := (h.hasFDerivAt_collarReflection hxU).differentiableAt.hasFDerivAt
  have h2 := (h.hasFDerivAt_collarReflection hRU).differentiableAt.hasFDerivAt
  have h3 := h2.comp x h1
  have h4 : (collarReflection Ω ∘ collarReflection Ω) =ᶠ[nhds x] id := by
    filter_upwards [h.isOpen_strip.1.mem_nhds hx] with z hz
    exact h.collarReflection_collarReflection (le_of_lt hz)
  exact h3.unique ((hasFDerivAt_id x).congr_of_eventuallyEq h4)

/-- `det DR(R x) * det DR(x) = 1` for `|d x| < δ`. -/
theorem C2Collar.det_mul_det (h : C2Collar Ω δ U) {x : E} (hx : |signedDist Ω x| < δ) :
    (fderiv ℝ (collarReflection Ω) (collarReflection Ω x)).det *
      (fderiv ℝ (collarReflection Ω) x).det = 1 := by
  have := congrArg ContinuousLinearMap.det (h.fderiv_collarReflection_comp hx)
  simpa [ContinuousLinearMap.det, LinearMap.det_comp] using this

/-- **Invertible derivative.**  `det DR(x) ≠ 0` for `|d x| < δ`. -/
theorem C2Collar.det_fderiv_collarReflection_ne_zero (h : C2Collar Ω δ U) {x : E}
    (hx : |signedDist Ω x| < δ) : (fderiv ℝ (collarReflection Ω) x).det ≠ 0 := by
  intro h0
  have := h.det_mul_det hx
  rw [h0, mul_zero] at this
  exact zero_ne_one this

/-- **Operator norm of `DR`.**  If `‖D(∇d)‖ ≤ M` on the collar, then
`‖DR(x)‖ ≤ 1 + 2 |d x| M` for `|d x| ≤ δ`. -/
theorem C2Collar.norm_fderiv_collarReflection_le (h : C2Collar Ω δ U) {M : ℝ}
    (hM : ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M) {x : E}
    (hx : |signedDist Ω x| ≤ δ) :
    ‖fderiv ℝ (collarReflection Ω) x‖ ≤ 1 + 2 * |signedDist Ω x| * M := by
  have hxU := h.collar_subset hx
  have hn := h.norm_gradient_eq_one hxU
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [h.fderiv_collarReflection_apply hxU v]
  calc ‖v - (2 * inner ℝ (gradient (signedDist Ω) x) v) • gradient (signedDist Ω) x -
        (2 * signedDist Ω x) • fderiv ℝ (gradient (signedDist Ω)) x v‖
      ≤ ‖v - (2 * inner ℝ (gradient (signedDist Ω) x) v) • gradient (signedDist Ω) x‖ +
        ‖(2 * signedDist Ω x) • fderiv ℝ (gradient (signedDist Ω)) x v‖ := norm_sub_le _ _
    _ ≤ ‖v‖ + 2 * |signedDist Ω x| * (M * ‖v‖) := by
        rw [norm_sub_two_inner_smul hn, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
        gcongr
        exact ((fderiv ℝ (gradient (signedDist Ω)) x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))
    _ = (1 + 2 * |signedDist Ω x| * M) * ‖v‖ := by ring

/-- **Explicit lower bound for the Jacobian.**  With `‖D(∇d)‖ ≤ M` on the collar and
`0 < ε ≤ δ`, for `|d x| < ε`:
`(1 + 2 ε M)⁻¹ ^ (dim E) ≤ |det DR(x)|`. -/
theorem C2Collar.le_abs_det_fderiv_collarReflection (h : C2Collar Ω δ U) {M : ℝ}
    (hM : ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M)
    {ε : ℝ} (hε : ε ≤ δ) {x : E} (hx : |signedDist Ω x| < ε) :
    ((1 + 2 * ε * M)⁻¹) ^ Module.finrank ℝ E ≤ |(fderiv ℝ (collarReflection Ω) x).det| := by
  have hxδ : |signedDist Ω x| < δ := hx.trans_le hε
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hxδ.le)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hx.le
  set n := Module.finrank ℝ E
  have hRx : |signedDist Ω (collarReflection Ω x)| ≤ ε := by
    rw [h.signedDist_collarReflection hxδ.le, abs_neg]; exact hx.le
  have hRδ : |signedDist Ω (collarReflection Ω x)| ≤ δ := hRx.trans hε
  have hnorm : ‖fderiv ℝ (collarReflection Ω) (collarReflection Ω x)‖ ≤ 1 + 2 * ε * M :=
    (h.norm_fderiv_collarReflection_le hM hRδ).trans (by gcongr)
  have hdet := abs_det_le_opNorm_pow (fderiv ℝ (collarReflection Ω) (collarReflection Ω x))
  have hprod := congrArg abs (h.det_mul_det hxδ)
  rw [abs_mul, abs_one] at hprod
  have hpos : 0 < 1 + 2 * ε * M := by positivity
  have hdet' : |(fderiv ℝ (collarReflection Ω) (collarReflection Ω x)).det| ≤
      (1 + 2 * ε * M) ^ n := hdet.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm n)
  have hne : 0 < |(fderiv ℝ (collarReflection Ω) x).det| :=
    abs_pos.2 (h.det_fderiv_collarReflection_ne_zero hxδ)
  have h1 : 1 ≤ |(fderiv ℝ (collarReflection Ω) x).det| * (1 + 2 * ε * M) ^ n := by
    calc (1 : ℝ) = |(fderiv ℝ (collarReflection Ω) x).det| *
          |(fderiv ℝ (collarReflection Ω) (collarReflection Ω x)).det| := by
            rw [mul_comm]; exact hprod.symm
      _ ≤ _ := by gcongr
  rw [inv_pow, inv_eq_one_div, div_le_iff₀ (by positivity)]
  exact h1

/-- **Lipschitz bound.**  With `‖D(∇d)‖ ≤ M` on the collar, `0 ≤ ε ≤ δ`, and a convex set `s`
inside the strip `{|d| < ε}`, `‖R y - R x‖ ≤ (1 + 2 ε M) ‖y - x‖` for `x, y ∈ s`. -/
theorem C2Collar.norm_collarReflection_sub_le (h : C2Collar Ω δ U) {M : ℝ}
    (hM : ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M)
    {ε : ℝ} (hε : ε ≤ δ) {s : Set E} (hs : Convex ℝ s) (hsε : ∀ x ∈ s, |signedDist Ω x| < ε)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖collarReflection Ω y - collarReflection Ω x‖ ≤ (1 + 2 * ε * M) * ‖y - x‖ := by
  refine hs.norm_image_sub_le_of_norm_fderiv_le (C := 1 + 2 * ε * M)
    (fun z hz => h.differentiableAt_collarReflection (h.collar_subset (hsε z hz |>.trans_le hε).le))
    (fun z hz => ?_) hx hy
  have hzδ : |signedDist Ω z| ≤ δ := (hsε z hz).le.trans hε
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hzδ)
  refine (h.norm_fderiv_collarReflection_le hM hzδ).trans ?_
  have := (hsε z hz).le
  gcongr

end Collar

end AnalysisBase.Domains
