/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.EuclideanLaplacian
import PDEBase.Hyperbolic.SphericalMeans

/-!
# Kirchhoff's formula for the three-dimensional wave equation

For `g ∈ C³(ℝ³)` and `h ∈ C²(ℝ³)`, Kirchhoff's formula
`u(x, t) = ⨍ z : sphere 0 1, (t * h(x + t • z) + g(x + t • z) + t * Dg(x + t • z)(z))`
`(with respect to volume.toSphere)`
belongs to `C²(ℝ³ × [0, ∞))`, solves the homogeneous three-dimensional wave equation
`u_{tt} - Δ u = 0` on `ℝ³ × (0, ∞)`, and attains the initial displacement `g` and initial velocity
`h` as `(x, t) → (x₀, 0)` with `t > 0` (L. C. Evans, *Partial Differential Equations*, 2nd ed.,
§2.4.1, formula (22), printed pp. 72–73, and Theorem 2 specialized to `n = 3`, printed p. 77).

Writing Kirchhoff's integral over the unit sphere `sphere 0 1` shows that `(x, t) ↦ u(x, t)` extends
smoothly across `t = 0` as `∂_t (t * sphericalMean g x t) + t * sphericalMean h x t` (Evans (21),
p. 72). For any `f ∈ C²(ℝ³)`, Darboux's identity (`PDEBase.Hyperbolic.sphericalMean_laplacian`)
implies that `w(x, t) = t * sphericalMean f x t` solves `w_{tt} - Δ w = 0` for `t > 0`; applying
this directly to `h ∈ C²(ℝ³)` and differentiating in `t` for `g ∈ C³(ℝ³)` yields `u_{tt} - Δ u = 0`.

## Main declarations

* `PDEBase.Hyperbolic.kirchhoff`: Kirchhoff's formula on `ℝ³ × ℝ` (Evans §2.4.1, (22), pp. 72–73).
* `PDEBase.Hyperbolic.kirchhoff_integrable`: integrability on `volume.toSphere`, certifying
  non-vacuity of the spherical average.
* `PDEBase.Hyperbolic.kirchhoff_contDiffOn`: `u ∈ C²(ℝ³ × [0, ∞))` (Evans §2.4.1, Theorem 2 (i) for
  `n = 3`, p. 77).
* `PDEBase.Hyperbolic.kirchhoff_wave`: `u_{tt} - Δ u = 0` on `ℝ³ × (0, ∞)` (Evans §2.4.1, (22),
  pp. 72–73, and Theorem 2 (ii) for `n = 3`, p. 77).
* `PDEBase.Hyperbolic.kirchhoff_tendsto`, `PDEBase.Hyperbolic.kirchhoff_tendsto_deriv`: initial
  displacement `g` and initial velocity `h` at `t = 0` and as interior limits from `t > 0` (Evans
  §2.4.1, Theorem 2 (iii) for `n = 3`, p. 77).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Laplacian
open scoped BigOperators Pointwise

noncomputable section

namespace PDEBase.Hyperbolic

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1

/-- **Kirchhoff's formula for the three-dimensional wave equation**
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1, formula (22), printed pp. 72–73,
and Theorem 2 for `n = 3`, printed p. 77). Written via change of variables `y = x + t • z` as the
unit-sphere average with respect to `volume.toSphere`:
`u(x, t) = ⨍ z : sphere 0 1, (t * h(x + t • z) + g(x + t • z) + t * Dg(x + t • z)(z))`. -/
def kirchhoff (g h : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ⨍ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    (t * h (x + t • (z : EuclideanSpace ℝ (Fin 3))) +
      g (x + t • (z : EuclideanSpace ℝ (Fin 3))) +
      t * fderiv ℝ g (x + t • (z : EuclideanSpace ℝ (Fin 3)))
        (z : EuclideanSpace ℝ (Fin 3)))
    ∂volume.toSphere

/-- **Integrability of the Kirchhoff integrand** (supporting non-vacuity for L. C. Evans, *Partial
Differential Equations*, 2nd ed., §2.4.1, formula (22), printed pp. 72–73). If `g ∈ C¹(ℝ³)` and `h`
is continuous on `ℝ³`, then for every `x ∈ ℝ³` and `t ∈ ℝ` the integrand of `kirchhoff g h x t` is
integrable on `sphere 0 1` with respect to `volume.toSphere`. -/
theorem kirchhoff_integrable {g h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : Continuous h)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Integrable
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        t * h (x + t • (z : EuclideanSpace ℝ (Fin 3))) +
          g (x + t • (z : EuclideanSpace ℝ (Fin 3))) +
          t * fderiv ℝ g (x + t • (z : EuclideanSpace ℝ (Fin 3)))
            (z : EuclideanSpace ℝ (Fin 3)))
      volume.toSphere := by
  have hc_ray : Continuous fun z : S2 => x + t • (z : E3) :=
    (continuous_const (y := x)).add (continuous_subtype_val.const_smul t)
  have hc1 : Continuous fun z : S2 => t * h (x + t • (z : E3)) :=
    (continuous_const (y := t)).mul (hh.comp hc_ray)
  have hc2 : Continuous fun z : S2 => g (x + t • (z : E3)) := hg.continuous.comp hc_ray
  have hc3 : Continuous fun z : S2 => t * fderiv ℝ g (x + t • (z : E3)) (z : E3) :=
    (continuous_const (y := t)).mul
      (((hg.continuous_fderiv (by simp)).comp hc_ray).clm_apply continuous_subtype_val)
  have hc := (hc1.add hc2).add hc3
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_of_continuous_S2 {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : S2 → G} (hf : Continuous f) :
    Integrable f volume.toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem toSphere_real_univ_ne_zero :
    (volume : Measure E3).toSphere.real univ ≠ 0 := by
  have hne : (volume : Measure E3).toSphere ≠ 0 := Measure.toSphere_ne_zero _
  have h0 : (volume : Measure E3).toSphere univ ≠ 0 := by
    rwa [Ne, Measure.measure_univ_eq_zero]
  exact (ENNReal.toReal_pos h0 (measure_lt_top _ _).ne).ne'

private theorem average_toSphere_const (c : ℝ) :
    (⨍ _ : S2, c ∂volume.toSphere) = c := by
  rw [MeasureTheory.average_eq, integral_const, smul_smul,
    inv_mul_cancel₀ toSphere_real_univ_ne_zero, one_smul]

/-! ### Global parametric smoothness of unit-sphere integrals -/

private theorem continuous_integral_sphere
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : H → S2 → G} (hF : Continuous fun q : H × S2 => F q.1 q.2) :
    Continuous fun p : H => ∫ z : S2, F p z ∂volume.toSphere := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : Set (H × S2) := closedBall p₀ 1 ×ˢ (univ : Set S2)
  have hK_comp : IsCompact K := (isCompact_closedBall p₀ 1).prod isCompact_univ
  let M : ℝ := (volume : Measure E3).toSphere.real univ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ₁, hδ₁, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hF.continuousOn) (ε / M) (by positivity)
  refine ⟨min 1 δ₁, lt_min one_pos hδ₁, fun {p} hdist => ?_⟩
  have hp_cb : p ∈ closedBall p₀ 1 :=
    mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _)))
  have hp₀_cb : p₀ ∈ closedBall p₀ 1 := mem_closedBall_self zero_le_one
  have hc_p : Continuous (F p) := hF.comp ((continuous_const (y := p)).prodMk continuous_id)
  have hc_p₀ : Continuous (F p₀) := hF.comp ((continuous_const (y := p₀)).prodMk continuous_id)
  rw [dist_eq_norm, ← integral_sub (integrable_of_continuous_S2 hc_p)
    (integrable_of_continuous_S2 hc_p₀)]
  have hle : ‖∫ z : S2, (F p z - F p₀ z) ∂volume.toSphere‖ ≤
      (ε / M) * (volume : Measure E3).toSphere.real univ := by
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => ?_)
    have hd_q : dist (p, z) (p₀, z) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le hdist (min_le_right _ _)
    have hlt := hUC (p, z) ⟨hp_cb, trivial⟩ (p₀, z) ⟨hp₀_cb, trivial⟩ hd_q
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hstrict : (volume : Measure E3).toSphere.real univ < M := by simp [M]
  calc ‖∫ z : S2, (F p z - F p₀ z) ∂volume.toSphere‖
      ≤ (ε / M) * (volume : Measure E3).toSphere.real univ := hle
    _ < (ε / M) * M := by gcongr
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

private theorem hasFDerivAt_integral_sphere
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : H → S2 → G) (F' : H → S2 → (H →L[ℝ] G))
    (hF : Continuous fun q : H × S2 => F q.1 q.2)
    (hF' : Continuous fun q : H × S2 => F' q.1 q.2)
    (hd : ∀ z : S2, ∀ p : H, HasFDerivAt (fun q => F q z) (F' p z) p)
    (p₀ : H) :
    HasFDerivAt (fun p => ∫ z : S2, F p z ∂volume.toSphere)
      (∫ z : S2, F' p₀ z ∂volume.toSphere) p₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let K : Set (H × S2) := closedBall p₀ 1 ×ˢ (univ : Set S2)
  have hK_comp : IsCompact K := (isCompact_closedBall p₀ 1).prod isCompact_univ
  let M : ℝ := (volume : Measure E3).toSphere.real univ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ₁, hδ₁, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hF'.continuousOn) (c / M) (by positivity)
  let δ : ℝ := min 1 δ₁
  have hδ_pos : 0 < δ := lt_min one_pos hδ₁
  filter_upwards [Metric.ball_mem_nhds p₀ hδ_pos] with p hp_ball
  have hseg_sub : segment ℝ p₀ p ⊆ Metric.ball p₀ δ :=
    (convex_ball p₀ δ).segment_subset (Metric.mem_ball_self hδ_pos) hp_ball
  have hpt_bound : ∀ z : S2,
      ‖F p z - F p₀ z - F' p₀ z (p - p₀)‖ ≤ (c / M) * ‖p - p₀‖ := by
    intro z
    let φ : H → G := fun q => F q z - F' p₀ z q
    have hφ_d : ∀ q ∈ segment ℝ p₀ p,
        HasFDerivWithinAt φ (F' q z - F' p₀ z) (segment ℝ p₀ p) q :=
      fun q _ => ((hd z q).sub (F' p₀ z).hasFDerivAt).hasFDerivWithinAt
    have hφ_b : ∀ q ∈ segment ℝ p₀ p, ‖F' q z - F' p₀ z‖ ≤ c / M := by
      intro q hq
      have hq_d : dist q p₀ < δ := Metric.mem_ball.mp (hseg_sub hq)
      have hq_cb : q ∈ closedBall p₀ 1 :=
        mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hq_d (min_le_left _ _)))
      have hp₀_cb : p₀ ∈ closedBall p₀ 1 := mem_closedBall_self zero_le_one
      have hd_qz : dist (q, z) (p₀, z) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact lt_of_lt_of_le hq_d (min_le_right _ _)
      have hlt := hUC (q, z) ⟨hq_cb, trivial⟩ (p₀, z) ⟨hp₀_cb, trivial⟩ hd_qz
      rw [dist_eq_norm] at hlt
      exact hlt.le
    have hmvt := (convex_segment p₀ p).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hφ_d hφ_b (left_mem_segment ℝ p₀ p) (right_mem_segment ℝ p₀ p)
    have hge : φ p - φ p₀ = F p z - F p₀ z - F' p₀ z (p - p₀) := by
      simp only [φ, map_sub]; abel
    rwa [hge] at hmvt
  have hc_p : Continuous (F p) := hF.comp ((continuous_const (y := p)).prodMk continuous_id)
  have hc_p₀ : Continuous (F p₀) := hF.comp ((continuous_const (y := p₀)).prodMk continuous_id)
  have hc_F' : Continuous (F' p₀) := hF'.comp ((continuous_const (y := p₀)).prodMk continuous_id)
  have hint_p := integrable_of_continuous_S2 hc_p
  have hint_p₀ := integrable_of_continuous_S2 hc_p₀
  have hint_diff : Integrable (fun z : S2 => F p z - F p₀ z) volume.toSphere :=
    hint_p.sub hint_p₀
  have hint_F' := integrable_of_continuous_S2 hc_F'
  have hint_app : Integrable (fun z : S2 => F' p₀ z (p - p₀)) volume.toSphere :=
    integrable_of_continuous_S2
      ((ContinuousLinearMap.apply ℝ G (p - p₀)).continuous.comp hc_F')
  have hsub_int :
      (∫ z : S2, F p z ∂volume.toSphere) - (∫ z : S2, F p₀ z ∂volume.toSphere) -
        (∫ z : S2, F' p₀ z ∂volume.toSphere) (p - p₀) =
      ∫ z : S2, (F p z - F p₀ z - F' p₀ z (p - p₀)) ∂volume.toSphere := by
    rw [ContinuousLinearMap.integral_apply hint_F' (p - p₀),
      ← integral_sub hint_p hint_p₀, ← integral_sub hint_diff hint_app]
  rw [hsub_int]
  have hle : ‖∫ z : S2, (F p z - F p₀ z - F' p₀ z (p - p₀)) ∂volume.toSphere‖ ≤
      ((c / M) * ‖p - p₀‖) * (volume : Measure E3).toSphere.real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall hpt_bound)
  have hM_le : (volume : Measure E3).toSphere.real univ ≤ M := by simp [M]
  calc ‖∫ z : S2, (F p z - F p₀ z - F' p₀ z (p - p₀)) ∂volume.toSphere‖
      ≤ ((c / M) * ‖p - p₀‖) * (volume : Measure E3).toSphere.real univ := hle
    _ = (c / M) * (volume : Measure E3).toSphere.real univ * ‖p - p₀‖ := by ring
    _ ≤ (c / M) * M * ‖p - p₀‖ := by gcongr
    _ = c * ‖p - p₀‖ := by rw [div_mul_cancel₀ c hM_pos.ne']

private theorem contDiff_integral_sphere
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (m : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : H × E3 → G},
      ContDiff ℝ (m : WithTop ℕ∞) W →
      ContDiff ℝ (m : WithTop ℕ∞) (fun p : H => ∫ z : S2, W (p, z.1) ∂volume.toSphere) := by
  induction m with
  | zero =>
    intro G _ _ W hW
    rw [Nat.cast_zero, contDiff_zero] at hW ⊢
    exact continuous_integral_sphere
      (hW.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  | succ k ih =>
    intro G _ _ W hW
    let L_in : H →L[ℝ] H × E3 := ContinuousLinearMap.inl ℝ H E3
    let W' : H × E3 → (H →L[ℝ] G) := fun q => (fderiv ℝ W q).comp L_in
    have hW'_cd : ContDiff ℝ (k : WithTop ℕ∞) W' :=
      (hW.fderiv_right (m := k) (by norm_cast)).clm_comp (contDiff_const (c := L_in))
    have hW_diff : Differentiable ℝ W := hW.differentiable (by simp)
    have hd_slice : ∀ z : S2, ∀ p : H, HasFDerivAt (fun q => W (q, z.1)) (W' (p, z.1)) p := by
      intro z p
      have h2 : HasFDerivAt (fun q : H => (q, z.1)) L_in p :=
        (hasFDerivAt_id p).prodMk (hasFDerivAt_const z.1 p)
      exact (hW_diff (p, z.1)).hasFDerivAt.comp p h2
    have hF_cont : Continuous fun q : H × S2 => W (q.1, q.2.1) :=
      hW.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hF'_cont : Continuous fun q : H × S2 => W' (q.1, q.2.1) :=
      hW'_cd.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hfd : ∀ p : H, HasFDerivAt (fun q => ∫ z : S2, W (q, z.1) ∂volume.toSphere)
        (∫ z : S2, W' (p, z.1) ∂volume.toSphere) p :=
      hasFDerivAt_integral_sphere (fun q z => W (q, z.1)) (fun q z => W' (q, z.1))
        hF_cont hF'_cont hd_slice
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hfd p).differentiableAt, by simp, ?_⟩
    have hfderiv_eq : fderiv ℝ (fun q => ∫ z : S2, W (q, z.1) ∂volume.toSphere) =
        fun p => ∫ z : S2, W' (p, z.1) ∂volume.toSphere :=
      funext fun p => (hfd p).fderiv
    rw [hfderiv_eq]
    exact ih hW'_cd

private theorem contDiff_sphericalMean_spacetime {m : ℕ} {f : E3 → ℝ}
    (hf : ContDiff ℝ (m : WithTop ℕ∞) f) :
    ContDiff ℝ (m : WithTop ℕ∞) (fun p : E3 × ℝ => sphericalMean f p.1 p.2) := by
  let W : (E3 × ℝ) × E3 → ℝ := fun q => f (q.1.1 + q.1.2 • q.2)
  have hW : ContDiff ℝ (m : WithTop ℕ∞) W :=
    hf.comp ((contDiff_fst.comp contDiff_fst).add
      ((contDiff_snd.comp contDiff_fst).smul contDiff_snd))
  have hint := contDiff_integral_sphere m hW
  have heq : (fun p : E3 × ℝ => sphericalMean f p.1 p.2) =
      fun p : E3 × ℝ => ((volume : Measure E3).toSphere.real univ)⁻¹ *
        ∫ z : S2, W (p, z.1) ∂volume.toSphere := by
    ext p
    unfold sphericalMean
    rw [MeasureTheory.average_eq, smul_eq_mul]
  rw [heq]
  exact (contDiff_const (c := ((volume : Measure E3).toSphere.real univ)⁻¹)).mul hint

private theorem kirchhoff_contDiff {g h : E3 → ℝ}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 2 (fun p : E3 × ℝ => kirchhoff g h p.1 p.2) := by
  let ψ : (E3 × ℝ) × E3 → E3 := fun q => q.1.1 + q.1.2 • q.2
  have hψ : ContDiff ℝ 2 ψ :=
    (contDiff_fst.comp contDiff_fst).add ((contDiff_snd.comp contDiff_fst).smul contDiff_snd)
  have ht_cd : ContDiff ℝ 2 (fun q : (E3 × ℝ) × E3 => q.1.2) := contDiff_snd.comp contDiff_fst
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hfg2 : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (m := 2) (by norm_num)
  let W : (E3 × ℝ) × E3 → ℝ := fun q =>
    q.1.2 * h (ψ q) + g (ψ q) + q.1.2 * fderiv ℝ g (ψ q) q.2
  have hW : ContDiff ℝ 2 W :=
    ((ht_cd.mul (hh.comp hψ)).add (hg2.comp hψ)).add
      (ht_cd.mul ((hfg2.comp hψ).clm_apply contDiff_snd))
  have hint := contDiff_integral_sphere 2 hW
  have heq : (fun p : E3 × ℝ => kirchhoff g h p.1 p.2) =
      fun p : E3 × ℝ => ((volume : Measure E3).toSphere.real univ)⁻¹ *
        ∫ z : S2, W (p, z.1) ∂volume.toSphere := by
    ext p
    unfold kirchhoff
    rw [MeasureTheory.average_eq, smul_eq_mul]
  rw [heq]
  exact (contDiff_const (c := ((volume : Measure E3).toSphere.real univ)⁻¹)).mul hint

/-- **Regularity of Kirchhoff's formula** (L. C. Evans, *Partial Differential Equations*, 2nd ed.,
§2.4.1, Theorem 2 (i) for `n = 3`, printed p. 77). If `g ∈ C³(ℝ³)` and `h ∈ C²(ℝ³)`, then
`u = kirchhoff g h` belongs to `C²(ℝ³ × [0, ∞))`. -/
theorem kirchhoff_contDiffOn {g h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 2 h) :
    ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => kirchhoff g h p.1 p.2)
      (univ ×ˢ Ici 0) :=
  (kirchhoff_contDiff hg hh).contDiffOn

/-! ### Representation in terms of `sphericalMean` and the wave equation -/

private theorem hasDerivAt_sphericalMean_time {f : E3 → ℝ} (hf : ContDiff ℝ 1 f)
    (x : E3) (t : ℝ) :
    HasDerivAt (sphericalMean f x)
      (⨍ z : S2, fderiv ℝ f (x + t • z.1) z.1 ∂volume.toSphere) t := by
  let L : ℝ → ℝ →L[ℝ] ℝ := fun a => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a
  have hL : Continuous L := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous
  have hf_d : Differentiable ℝ f := hf.differentiable (by simp)
  have hc_pos : Continuous fun q : ℝ × S2 => x + q.1 • q.2.1 :=
    (continuous_const (y := x)).add
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have hF_cont : Continuous fun q : ℝ × S2 => f (x + q.1 • q.2.1) := hf.continuous.comp hc_pos
  have hF'_raw : Continuous fun q : ℝ × S2 => fderiv ℝ f (x + q.1 • q.2.1) q.2.1 :=
    ((hf.continuous_fderiv (by simp)).comp hc_pos).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  have hF'_cont : Continuous fun q : ℝ × S2 => L (fderiv ℝ f (x + q.1 • q.2.1) q.2.1) :=
    hL.comp hF'_raw
  have hd_pt : ∀ z : S2, ∀ s : ℝ,
      HasFDerivAt (fun τ => f (x + τ • z.1)) (L (fderiv ℝ f (x + s • z.1) z.1)) s := by
    intro z s
    let Lz : ℝ →L[ℝ] E3 := (ContinuousLinearMap.id ℝ ℝ).smulRight z.1
    have hlin : HasFDerivAt (fun τ : ℝ => x + τ • z.1) Lz s := Lz.hasFDerivAt.const_add x
    have hcomp := (hf_d (x + s • z.1)).hasFDerivAt.comp s hlin
    have hval : (fderiv ℝ f (x + s • z.1)).comp Lz = L (fderiv ℝ f (x + s • z.1) z.1) := by
      ext; simp [Lz, L]
    rwa [hval] at hcomp
  have hfd := (hasFDerivAt_integral_sphere (fun s z => f (x + s • z.1))
    (fun s z => L (fderiv ℝ f (x + s • z.1) z.1)) hF_cont hF'_cont hd_pt t).hasDerivAt
  have hc_slice : Continuous fun z : S2 => L (fderiv ℝ f (x + t • z.1) z.1) :=
    hF'_cont.comp ((continuous_const (y := t)).prodMk continuous_id)
  have hint_L := integrable_of_continuous_S2 hc_slice
  have hval : (∫ z : S2, L (fderiv ℝ f (x + t • z.1) z.1) ∂volume.toSphere) 1 =
      ∫ z : S2, fderiv ℝ f (x + t • z.1) z.1 ∂volume.toSphere := by
    rw [ContinuousLinearMap.integral_apply hint_L 1]
    simp [L]
  rw [hval] at hfd
  have hmul := hfd.const_mul ((volume : Measure E3).toSphere.real univ)⁻¹
  have heq_fn : (fun s => ((volume : Measure E3).toSphere.real univ)⁻¹ *
      ∫ z : S2, f (x + s • z.1) ∂volume.toSphere) = sphericalMean f x := by
    ext s; unfold sphericalMean; rw [MeasureTheory.average_eq, smul_eq_mul]
  have heq_val : ((volume : Measure E3).toSphere.real univ)⁻¹ *
      ∫ z : S2, fderiv ℝ f (x + t • z.1) z.1 ∂volume.toSphere =
      ⨍ z : S2, fderiv ℝ f (x + t • z.1) z.1 ∂volume.toSphere := by
    rw [MeasureTheory.average_eq, smul_eq_mul]
  rwa [heq_fn, heq_val] at hmul

private theorem kirchhoff_eq_sphericalMean {g h : E3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : Continuous h) (x : E3) (t : ℝ) :
    kirchhoff g h x t =
      deriv (fun s => s * sphericalMean g x s) t + t * sphericalMean h x t := by
  have hd_M := hasDerivAt_sphericalMean_time hg x t
  have hd_prod : HasDerivAt (fun s => s * sphericalMean g x s)
      (1 * sphericalMean g x t + t * (⨍ z : S2, fderiv ℝ g (x + t • z.1) z.1 ∂volume.toSphere)) t :=
    (hasDerivAt_id' t).mul hd_M
  rw [hd_prod.deriv, one_mul]
  have hc_ray : Continuous fun z : S2 => x + t • z.1 :=
    (continuous_const (y := x)).add (continuous_subtype_val.const_smul t)
  have hi_h : Integrable (fun z : S2 => t * h (x + t • z.1)) volume.toSphere :=
    (sphericalMean_integrable hh x t).const_mul t
  have hi_g : Integrable (fun z : S2 => g (x + t • z.1)) volume.toSphere :=
    sphericalMean_integrable hg.continuous x t
  have hi_dg : Integrable (fun z : S2 => t * fderiv ℝ g (x + t • z.1) z.1) volume.toSphere :=
    (integrable_of_continuous_S2
      (((hg.continuous_fderiv (by simp)).comp hc_ray).clm_apply continuous_subtype_val)).const_mul t
  have hi_12 : Integrable (fun z : S2 => t * h (x + t • z.1) + g (x + t • z.1)) volume.toSphere :=
    hi_h.add hi_g
  have heq : kirchhoff g h x t =
      ⨍ z : S2, ((t * h (x + t • z.1) + g (x + t • z.1)) +
        t * fderiv ℝ g (x + t • z.1) z.1) ∂volume.toSphere := rfl
  rw [heq, MeasureTheory.average_fun_add hi_12 hi_dg, MeasureTheory.average_fun_add hi_h hi_g,
    MeasureTheory.average_const_mul, MeasureTheory.average_const_mul]
  unfold sphericalMean
  ring

/-- For any `f ∈ C²(ℝ³)`, `w(x, t) = t * sphericalMean f x t` solves `w_{tt} = Δ w` for `t > 0`. -/
private theorem wave_mul_sphericalMean {f : E3 → ℝ} (hf : ContDiff ℝ 2 f)
    (x : E3) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => deriv (fun τ => τ * sphericalMean f x τ) s) t =
      Δ (fun y => t * sphericalMean f y t) x := by
  have hM_spacetime : ContDiff ℝ 2 (fun p : E3 × ℝ => sphericalMean f p.1 p.2) :=
    contDiff_sphericalMean_spacetime hf
  have hM_t : ContDiff ℝ 2 (sphericalMean f x) :=
    hM_spacetime.comp ((contDiff_const (c := x)).prodMk contDiff_id)
  have hM_d1 : Differentiable ℝ (sphericalMean f x) := hM_t.differentiable (by simp)
  have hM_d2 : Differentiable ℝ (deriv (sphericalMean f x)) :=
    (hM_t.iterate_deriv' 1 1).differentiable (by simp)
  have hd1 : ∀ s : ℝ, HasDerivAt (fun τ => τ * sphericalMean f x τ)
      (1 * sphericalMean f x s + s * deriv (sphericalMean f x) s) s :=
    fun s => (hasDerivAt_id' s).mul (hM_d1 s).hasDerivAt
  have hd1_eq : (fun s => deriv (fun τ => τ * sphericalMean f x τ) s) =
      fun s => sphericalMean f x s + s * deriv (sphericalMean f x) s := by
    ext s; simpa [one_mul] using (hd1 s).deriv
  have hd2 : HasDerivAt (fun s => sphericalMean f x s + s * deriv (sphericalMean f x) s)
      (deriv (sphericalMean f x) t +
        (1 * deriv (sphericalMean f x) t + t * deriv (deriv (sphericalMean f x)) t)) t :=
    (hM_d1 t).hasDerivAt.add ((hasDerivAt_id' t).mul (hM_d2 t).hasDerivAt)
  rw [hd1_eq, hd2.deriv]
  have hM_y : ContDiff ℝ 2 (fun y : E3 => sphericalMean f y t) :=
    hM_spacetime.comp (contDiff_id.prodMk (contDiff_const (c := t)))
  have hsmul_lap : Δ (fun y => t * sphericalMean f y t) x =
      t * Δ (fun y => sphericalMean f y t) x := by
    have heq : (fun y : E3 => t * sphericalMean f y t) = t • fun y : E3 => sphericalMean f y t :=
      rfl
    rw [heq, laplacian_smul t hM_y.contDiffAt, smul_eq_mul]
  obtain ⟨hdarboux, hcomm⟩ := sphericalMean_laplacian hf x ht
  rw [hsmul_lap, hcomm]
  have h2_eq : deriv (deriv (sphericalMean f x)) t =
      deriv (fun s => deriv (sphericalMean f x) s) t := rfl
  rw [h2_eq]
  have ht_ne : t ≠ 0 := ht.ne'
  have hmul : t * (deriv (fun s => deriv (sphericalMean f x) s) t +
      2 / t * deriv (sphericalMean f x) t) = t * sphericalMean (Δ f) x t :=
    congrArg (t * ·) hdarboux
  have hexpand : t * (deriv (fun s => deriv (sphericalMean f x) s) t +
      2 / t * deriv (sphericalMean f x) t) =
      2 * deriv (sphericalMean f x) t + t * deriv (fun s => deriv (sphericalMean f x) s) t := by
    field_simp [ht_ne]
    ring
  linarith [hmul, hexpand]

private theorem hasFDerivAt_time_slice (y : E3) (s : ℝ) :
    HasFDerivAt (fun τ : ℝ => (y, τ))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight ((0 : E3), (1 : ℝ))) s := by
  let Lt : ℝ →L[ℝ] E3 × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight ((0 : E3), (1 : ℝ))
  have h0 : HasFDerivAt (fun τ : ℝ => ((y, (0 : ℝ)) : E3 × ℝ) + Lt τ) Lt s :=
    Lt.hasFDerivAt.const_add ((y, (0 : ℝ)) : E3 × ℝ)
  have hfun : (fun τ : ℝ => ((y, (0 : ℝ)) : E3 × ℝ) + Lt τ) = fun τ => (y, τ) := by
    ext τ <;> simp [Lt]
  rwa [hfun] at h0

private theorem hasFDerivAt_space_slice (x : E3) (s : ℝ) :
    HasFDerivAt (fun y : E3 => (y, s)) (ContinuousLinearMap.inl ℝ E3 ℝ) x := by
  let Lin : E3 →L[ℝ] E3 × ℝ := ContinuousLinearMap.inl ℝ E3 ℝ
  have h0 : HasFDerivAt (fun y : E3 => Lin y + ((0 : E3), s)) Lin x :=
    Lin.hasFDerivAt.add_const ((0 : E3), s)
  have hfun : (fun y : E3 => Lin y + ((0 : E3), s)) = fun y => (y, s) := by
    ext y <;> simp [Lin]
  rwa [hfun] at h0

/-- Schwarz commutation `∂_t (Δ_x W) = Δ_x (∂_t W)` for `W ∈ C³(ℝ³ × ℝ)`. -/
private theorem deriv_laplacian_eq_laplacian_deriv {W : E3 × ℝ → ℝ}
    (hW : ContDiff ℝ 3 W) (x : E3) (t : ℝ) :
    deriv (fun s => Δ (fun y => W (y, s)) x) t =
      Δ (fun y => deriv (fun s => W (y, s)) t) x := by
  let et : E3 × ℝ := (0, 1)
  let Dt : E3 × ℝ → ℝ := fun p => fderiv ℝ W p et
  have hW_d : Differentiable ℝ W := hW.differentiable (by simp)
  have hW_fd_cd : ContDiff ℝ 2 (fderiv ℝ W) := hW.fderiv_right (m := 2) (by norm_num)
  have hDt_cd : ContDiff ℝ 2 Dt := hW_fd_cd.clm_apply (contDiff_const (c := et))
  have hDt_eq : ∀ y : E3, ∀ s : ℝ, deriv (fun τ => W (y, τ)) s = Dt (y, s) := by
    intro y s
    have hcomp := ((hW_d (y, s)).hasFDerivAt.comp s (hasFDerivAt_time_slice y s)).hasDerivAt
    have hval : ((fderiv ℝ W (y, s)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ((0 : E3), (1 : ℝ)))) 1 = Dt (y, s) := by
      simp [Dt, et]
    rw [hval] at hcomp
    exact hcomp.deriv
  have hslice_fderiv2 : ∀ F : E3 × ℝ → ℝ, ContDiff ℝ 2 F → ∀ s : ℝ, ∀ v : E3,
      fderiv ℝ (fderiv ℝ (fun y : E3 => F (y, s))) x v v =
        fderiv ℝ (fun p : E3 × ℝ => fderiv ℝ F p (v, 0)) (x, s) (v, 0) := by
    intro F hF s v
    let Lin : E3 →L[ℝ] E3 × ℝ := ContinuousLinearMap.inl ℝ E3 ℝ
    have hF_d : Differentiable ℝ F := hF.differentiable (by simp)
    have hF1_cd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
    have hFv_d : Differentiable ℝ (fun p : E3 × ℝ => fderiv ℝ F p (v, 0)) :=
      (hF1_cd.clm_apply (contDiff_const (c := ((v, (0 : ℝ)) : E3 × ℝ)))).differentiable (by simp)
    have hd1 : ∀ y : E3, HasFDerivAt (fun w : E3 => F (w, s))
        ((fderiv ℝ F (y, s)).comp Lin) y :=
      fun y => (hF_d (y, s)).hasFDerivAt.comp y (hasFDerivAt_space_slice y s)
    have hfd1_eq : (fun y : E3 => fderiv ℝ (fun w => F (w, s)) y v) =
        fun y : E3 => fderiv ℝ F (y, s) (v, 0) := by
      ext y; rw [(hd1 y).fderiv]; rfl
    have hclm_app : fderiv ℝ (fderiv ℝ (fun w : E3 => F (w, s))) x v v =
        fderiv ℝ (fun y : E3 => fderiv ℝ (fun w => F (w, s)) y v) x v := by
      have hslice_cd : ContDiff ℝ 2 (fun w : E3 => F (w, s)) :=
        hF.comp (contDiff_id.prodMk (contDiff_const (c := s)))
      have hfd_d : DifferentiableAt ℝ (fderiv ℝ (fun w : E3 => F (w, s))) x :=
        ((hslice_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) x
      have happ := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd_d.hasFDerivAt
      change HasFDerivAt (fun y : E3 => fderiv ℝ (fun w => F (w, s)) y v) _ x at happ
      rw [happ.fderiv]
      rfl
    rw [hclm_app, hfd1_eq]
    have hcomp2 := (hFv_d (x, s)).hasFDerivAt.comp x (hasFDerivAt_space_slice x s)
    change HasFDerivAt (fun y : E3 => fderiv ℝ F (y, s) (v, 0))
      ((fderiv ℝ (fun p : E3 × ℝ => fderiv ℝ F p (v, 0)) (x, s)).comp Lin) x at hcomp2
    rw [hcomp2.fderiv]
    rfl
  -- Termwise identity for each standard basis vector `e_i`
  have hterm : ∀ i : Fin 3,
      HasDerivAt
        (fun s => fderiv ℝ (fderiv ℝ (fun y => W (y, s))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
        (fderiv ℝ (fderiv ℝ (fun y => Dt (y, t))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) t := by
    intro i
    let v : E3 := EuclideanSpace.single i 1
    let ei : E3 × ℝ := (v, 0)
    let Di : E3 × ℝ → ℝ := fun p => fderiv ℝ W p ei
    have hDi_cd : ContDiff ℝ 2 Di := hW_fd_cd.clm_apply (contDiff_const (c := ei))
    have hDi_fd_d : Differentiable ℝ (fderiv ℝ Di) :=
      (hDi_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
    let Dii : E3 × ℝ → ℝ := fun p => fderiv ℝ Di p ei
    have hDii_d : Differentiable ℝ Dii :=
      ((hDi_cd.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiff_const (c := ei))).differentiable (by simp)
    -- Step 1: `s ↦ fderiv² (W(·, s)) x v v` equals `s ↦ Dii (x, s)`
    have hlhs_eq : (fun s => fderiv ℝ (fderiv ℝ (fun y => W (y, s))) x v v) =
        fun s => Dii (x, s) :=
      funext fun s => hslice_fderiv2 W (hW.of_le (by norm_num)) s v
    rw [hlhs_eq]
    -- Step 2: `s ↦ Dii (x, s)` has derivative `fderiv ℝ Dii (x, t) et` at `t`
    have hd_Dii := ((hDii_d (x, t)).hasFDerivAt.comp t (hasFDerivAt_time_slice x t)).hasDerivAt
    have hval1 : ((fderiv ℝ Dii (x, t)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ((0 : E3), (1 : ℝ)))) 1 =
        fderiv ℝ Dii (x, t) et := by
      simp [et]
    rw [hval1] at hd_Dii
    -- Step 3: equate `fderiv ℝ Dii (x, t) et` with `fderiv² (Dt(·, t)) x v v` by two symmetries
    have hsymm_W : ∀ p : E3 × ℝ, fderiv ℝ Dt p ei = fderiv ℝ Di p et := by
      intro p
      have hW_fd_d : DifferentiableAt ℝ (fderiv ℝ W) p :=
        (hW_fd_cd.differentiable (by simp)) p
      have ha : fderiv ℝ Dt p = (ContinuousLinearMap.apply ℝ ℝ et).comp (fderiv ℝ (fderiv ℝ W) p) :=
        ((ContinuousLinearMap.apply ℝ ℝ et).hasFDerivAt.comp p hW_fd_d.hasFDerivAt).fderiv
      have hb : fderiv ℝ Di p = (ContinuousLinearMap.apply ℝ ℝ ei).comp (fderiv ℝ (fderiv ℝ W) p) :=
        ((ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp p hW_fd_d.hasFDerivAt).fderiv
      rw [ha, hb]
      exact (hW.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq ei et
    have hsymm_Di : fderiv ℝ Dii (x, t) et =
        fderiv ℝ (fun p : E3 × ℝ => fderiv ℝ Di p et) (x, t) ei := by
      have ha : fderiv ℝ Dii (x, t) =
          (ContinuousLinearMap.apply ℝ ℝ ei).comp (fderiv ℝ (fderiv ℝ Di) (x, t)) :=
        ((ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp (x, t)
          (hDi_fd_d (x, t)).hasFDerivAt).fderiv
      have hb : fderiv ℝ (fun p : E3 × ℝ => fderiv ℝ Di p et) (x, t) =
          (ContinuousLinearMap.apply ℝ ℝ et).comp (fderiv ℝ (fderiv ℝ Di) (x, t)) :=
        ((ContinuousLinearMap.apply ℝ ℝ et).hasFDerivAt.comp (x, t)
          (hDi_fd_d (x, t)).hasFDerivAt).fderiv
      rw [ha, hb]
      exact (hDi_cd.contDiffAt.isSymmSndFDerivAt (by simp)).eq et ei
    have hrhs_eq : fderiv ℝ (fderiv ℝ (fun y => Dt (y, t))) x v v =
        fderiv ℝ Dii (x, t) et := by
      rw [hslice_fderiv2 Dt hDt_cd t v, funext hsymm_W, hsymm_Di]
    rwa [← hrhs_eq] at hd_Dii
  have hlhs_lap : (fun s => Δ (fun y => W (y, s)) x) =
      fun s => ∑ i : Fin 3,
        fderiv ℝ (fderiv ℝ (fun y => W (y, s))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
    funext fun s => laplacian_eq_sum_fderiv_euclidean (fun y => W (y, s)) x
  have hrhs_lap : Δ (fun y => deriv (fun s => W (y, s)) t) x =
      ∑ i : Fin 3,
        fderiv ℝ (fderiv ℝ (fun y => Dt (y, t))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    have heq : (fun y => deriv (fun s => W (y, s)) t) = fun y => Dt (y, t) :=
      funext fun y => hDt_eq y t
    rw [heq, laplacian_eq_sum_fderiv_euclidean]
  rw [hlhs_lap, hrhs_lap]
  exact (HasDerivAt.fun_sum fun i _ => hterm i).deriv

/-- **Kirchhoff's formula solves the three-dimensional wave equation**
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1, formula (22), printed pp. 72–73,
and Theorem 2 (ii) for `n = 3`, printed p. 77). If `g ∈ C³(ℝ³)` and `h ∈ C²(ℝ³)`, then
`u = kirchhoff g h` satisfies `u_{tt}(x, t) - Δ u(x, t) = 0` for all `x ∈ ℝ³` and `t > 0`. -/
theorem kirchhoff_wave {g h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 2 h)
    (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => deriv (fun τ => kirchhoff g h x τ) s) t -
      Δ (fun y => kirchhoff g h y t) x = 0 := by
  let Wg : E3 × ℝ → ℝ := fun p => p.2 * sphericalMean g p.1 p.2
  let Wh : E3 × ℝ → ℝ := fun p => p.2 * sphericalMean h p.1 p.2
  let V : E3 → ℝ → ℝ := fun y s => deriv (fun τ => Wg (y, τ)) s
  have hWg_cd : ContDiff ℝ 3 Wg :=
    contDiff_snd.mul (contDiff_sphericalMean_spacetime hg)
  have hWh_cd : ContDiff ℝ 2 Wh :=
    contDiff_snd.mul (contDiff_sphericalMean_spacetime hh)
  have hV_eq_fderiv : ∀ y : E3, ∀ s : ℝ, V y s = fderiv ℝ Wg (y, s) (0, 1) := by
    intro y s
    have hcomp :=
      (((hWg_cd.differentiable (by simp)) (y, s)).hasFDerivAt.comp s
        (hasFDerivAt_time_slice y s)).hasDerivAt
    have hval : ((fderiv ℝ Wg (y, s)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ((0 : E3), (1 : ℝ)))) 1 =
        fderiv ℝ Wg (y, s) (0, 1) := by
      simp
    rw [hval] at hcomp
    exact hcomp.deriv
  have hV_cd : ContDiff ℝ 2 (fun p : E3 × ℝ => V p.1 p.2) := by
    have heq : (fun p : E3 × ℝ => V p.1 p.2) = fun p => fderiv ℝ Wg p (0, 1) :=
      funext fun p => hV_eq_fderiv p.1 p.2
    rw [heq]
    exact (hWg_cd.fderiv_right (m := 2) (by norm_num)).clm_apply
      (contDiff_const (c := ((0 : E3), (1 : ℝ))))
  have hk_eq : ∀ y : E3, ∀ s : ℝ, kirchhoff g h y s = V y s + Wh (y, s) :=
    fun y s => kirchhoff_eq_sphericalMean (hg.of_le (by norm_num)) hh.continuous y s
  -- Split time second derivative of `V + Wh`
  have hVt_cd : ContDiff ℝ 2 (fun s => V x s) :=
    hV_cd.comp ((contDiff_const (c := x)).prodMk contDiff_id)
  have hWht_cd : ContDiff ℝ 2 (fun s => Wh (x, s)) :=
    hWh_cd.comp ((contDiff_const (c := x)).prodMk contDiff_id)
  have htt_split :
      deriv (fun s => deriv (fun τ => kirchhoff g h x τ) s) t =
        deriv (fun s => deriv (fun τ => V x τ) s) t +
          deriv (fun s => deriv (fun τ => Wh (x, τ)) s) t := by
    have hV_d1 : Differentiable ℝ (fun τ => V x τ) := hVt_cd.differentiable (by simp)
    have hWh_d1 : Differentiable ℝ (fun τ => Wh (x, τ)) := hWht_cd.differentiable (by simp)
    have hV_d2 : DifferentiableAt ℝ (deriv (fun τ => V x τ)) t :=
      ((hVt_cd.iterate_deriv' 1 1).differentiable (by simp)) t
    have hWh_d2 : DifferentiableAt ℝ (deriv (fun τ => Wh (x, τ))) t :=
      ((hWht_cd.iterate_deriv' 1 1).differentiable (by simp)) t
    have hfun : (fun τ => kirchhoff g h x τ) = fun τ => V x τ + Wh (x, τ) :=
      funext fun τ => hk_eq x τ
    have hd1 : (fun s => deriv (fun τ => kirchhoff g h x τ) s) =
        fun s => deriv (fun τ => V x τ) s + deriv (fun τ => Wh (x, τ)) s := by
      ext s
      rw [hfun]
      exact ((hV_d1 s).hasDerivAt.add (hWh_d1 s).hasDerivAt).deriv
    rw [hd1]
    exact (hV_d2.hasDerivAt.add hWh_d2.hasDerivAt).deriv
  -- Split spatial Laplacian of `V + Wh`
  have hVx_cd : ContDiff ℝ 2 (fun y => V y t) :=
    hV_cd.comp (contDiff_id.prodMk (contDiff_const (c := t)))
  have hWhx_cd : ContDiff ℝ 2 (fun y => Wh (y, t)) :=
    hWh_cd.comp (contDiff_id.prodMk (contDiff_const (c := t)))
  have hlap_split :
      Δ (fun y => kirchhoff g h y t) x = Δ (fun y => V y t) x + Δ (fun y => Wh (y, t)) x := by
    have hfun : (fun y => kirchhoff g h y t) = (fun y => V y t) + (fun y => Wh (y, t)) :=
      funext fun y => hk_eq y t
    rw [hfun]
    exact hVx_cd.contDiffAt.laplacian_add hWhx_cd.contDiffAt
  -- `Wh` solves the wave equation at `(x, t)`
  have hWh_wave : deriv (fun s => deriv (fun τ => Wh (x, τ)) s) t = Δ (fun y => Wh (y, t)) x :=
    wave_mul_sphericalMean hh x ht
  -- `V = ∂_t Wg` solves the wave equation at `(x, t)` by differentiating `Wg`'s wave equation
  have hV_wave : deriv (fun s => deriv (fun τ => V x τ) s) t = Δ (fun y => V y t) x := by
    have hev : (fun s => deriv (fun r => V x r) s) =ᶠ[𝓝 t]
        fun s => Δ (fun y => Wg (y, s)) x := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
      exact wave_mul_sphericalMean (hg.of_le (by norm_num)) x hs
    rw [Filter.EventuallyEq.deriv_eq hev]
    exact deriv_laplacian_eq_laplacian_deriv hWg_cd x t
  linarith [htt_split, hlap_split, hWh_wave, hV_wave]

/-! ### Initial displacement and initial velocity (Evans §2.4.1, Theorem 2 (iii)) -/

private def sphereEquivK (M : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ₜ S2 where
  toFun z := ⟨M z.1, by simp [mem_sphere_zero_iff_norm.mp z.2]⟩
  invFun z := ⟨M.symm z.1, by simp [mem_sphere_zero_iff_norm.mp z.2]⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp
  continuous_toFun := (M.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (M.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem measurePreserving_sphereEquivK (M : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (sphereEquivK M) volume.toSphere volume.toSphere := by
  refine ⟨(sphereEquivK M).continuous.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (sphereEquivK M).continuous.measurable hs,
    Measure.toSphere_apply' volume (hs.preimage (sphereEquivK M).continuous.measurable),
    Measure.toSphere_apply' volume hs]
  congr 1
  have hpre : Ioo (0 : ℝ) 1 • ((↑) '' ((sphereEquivK M) ⁻¹' s)) =
      M ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext y
    constructor
    · rintro ⟨t, ht, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨t, ht, M z.1, ⟨sphereEquivK M z, hz, rfl⟩, (map_smul M t z.1).symm⟩
    · rintro ⟨t, ht, _, ⟨w, hw, rfl⟩, hy⟩
      change t • w.1 = M y at hy
      refine ⟨t, ht, M.symm w.1, ⟨(sphereEquivK M).symm w, ?_, rfl⟩, ?_⟩
      · simpa [sphereEquivK] using hw
      · apply M.injective
        change M (t • M.symm w.1) = M y
        rw [map_smul, M.apply_symm_apply, hy]
  have hmap := M.toHomeomorph.measurableEmbedding.map_apply volume
    (Ioo (0 : ℝ) 1 • ((↑) '' s))
  change (volume.map M) (Ioo (0 : ℝ) 1 • ((↑) '' s)) =
    volume (M ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s))) at hmap
  rw [hpre, ← hmap, M.measurePreserving.map_eq]

private theorem average_linear_toSphere_zero (L : E3 →L[ℝ] ℝ) :
    (⨍ z : S2, L z.1 ∂volume.toSphere) = 0 := by
  have hinv :
      (⨍ z : S2, L (sphereEquivK (LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3) z).1 ∂volume.toSphere) =
        ⨍ z : S2, L z.1 ∂volume.toSphere := by
    rw [MeasureTheory.average_eq, MeasureTheory.average_eq]
    congr 1
    exact (measurePreserving_sphereEquivK (LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3)).integral_comp
      (sphereEquivK (LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3)).measurableEmbedding (fun z => L z.1)
  have hneg :
      (⨍ z : S2, L (sphereEquivK (LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3) z).1 ∂volume.toSphere) =
        -⨍ z : S2, L z.1 ∂volume.toSphere := by
    have heq :
        (fun z : S2 => L (sphereEquivK (LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3) z).1) =
          fun z : S2 => -L z.1 := by
      ext z; simp [sphereEquivK]
    rw [MeasureTheory.average_eq, MeasureTheory.average_eq, heq, integral_neg, smul_neg]
  linarith [hinv, hneg]

/-- **Initial displacement of Kirchhoff's formula**
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1, Theorem 2 (iii), first limit, for
`n = 3`, printed p. 77). If `g ∈ C³(ℝ³)` and `h ∈ C²(ℝ³)`, then for every `x₀ ∈ ℝ³`,
`kirchhoff g h x₀ 0 = g x₀` and `kirchhoff g h x t → g x₀` as `(x, t) → (x₀, 0)` with `t > 0`. -/
theorem kirchhoff_tendsto {g h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 2 h)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    kirchhoff g h x₀ 0 = g x₀ ∧
      Tendsto (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => kirchhoff g h p.1 p.2)
        (𝓝[{p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2}] (x₀, 0))
        (𝓝 (g x₀)) := by
  have hv : kirchhoff g h x₀ 0 = g x₀ := by
    unfold kirchhoff
    simp only [zero_mul, zero_smul, add_zero, zero_add]
    exact average_toSphere_const (g x₀)
  refine ⟨hv, ?_⟩
  have hc := (kirchhoff_contDiff hg hh).continuous
  have ht := (hc.tendsto (x₀, 0)).mono_left
    (nhdsWithin_le_nhds (s := {p : E3 × ℝ | 0 < p.2}))
  rwa [hv] at ht

/-- **Initial velocity of Kirchhoff's formula**
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1, Theorem 2 (iii), second limit, for
`n = 3`, printed p. 77). If `g ∈ C³(ℝ³)` and `h ∈ C²(ℝ³)`, then for every `x₀ ∈ ℝ³`, the right-hand
time derivative of `t ↦ kirchhoff g h x₀ t` at `t = 0` equals `h x₀`, and
`∂_t (kirchhoff g h)(x, t) → h x₀` as `(x, t) → (x₀, 0)` with `t > 0`. -/
theorem kirchhoff_tendsto_deriv {g h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 2 h)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    HasDerivWithinAt (fun t => kirchhoff g h x₀ t) (h x₀) (Ici 0) 0 ∧
      Tendsto
        (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
          deriv (fun s => kirchhoff g h p.1 s) p.2)
        (𝓝[{p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2}] (x₀, 0))
        (𝓝 (h x₀)) := by
  let U : E3 × ℝ → ℝ := fun p => kirchhoff g h p.1 p.2
  have hU_cd : ContDiff ℝ 2 U := kirchhoff_contDiff hg hh
  have hU_d : Differentiable ℝ U := hU_cd.differentiable (by simp)
  let Ut : E3 × ℝ → ℝ := fun p => fderiv ℝ U p (0, 1)
  have hUt_cont : Continuous Ut :=
    (hU_cd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((0 : E3), (1 : ℝ))))
  have hUt_has : ∀ x : E3, ∀ t : ℝ, HasDerivAt (fun s => kirchhoff g h x s) (Ut (x, t)) t := by
    intro x t
    have hcomp := ((hU_d (x, t)).hasFDerivAt.comp t (hasFDerivAt_time_slice x t)).hasDerivAt
    have hval : ((fderiv ℝ U (x, t)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ((0 : E3), (1 : ℝ)))) 1 = Ut (x, t) := by
      simp [Ut]
    rw [hval] at hcomp
    exact hcomp
  -- Evaluate `Ut (x₀, 0)` directly from `kirchhoff_eq_sphericalMean`
  have hUt0 : Ut (x₀, 0) = h x₀ := by
    have hMg_cd : ContDiff ℝ 2 (sphericalMean g x₀) :=
      (contDiff_sphericalMean_spacetime (hg.of_le (by norm_num))).comp
        ((contDiff_const (c := x₀)).prodMk contDiff_id)
    have hMh_cd : ContDiff ℝ 2 (sphericalMean h x₀) :=
      (contDiff_sphericalMean_spacetime hh).comp
        ((contDiff_const (c := x₀)).prodMk contDiff_id)
    have hMg_d1 : Differentiable ℝ (sphericalMean g x₀) := hMg_cd.differentiable (by simp)
    have hMg_d2 : Differentiable ℝ (deriv (sphericalMean g x₀)) :=
      (hMg_cd.iterate_deriv' 1 1).differentiable (by simp)
    have hMh_d1 : Differentiable ℝ (sphericalMean h x₀) := hMh_cd.differentiable (by simp)
    have hd_wg : ∀ s : ℝ, HasDerivAt (fun τ => τ * sphericalMean g x₀ τ)
        (1 * sphericalMean g x₀ s + s * deriv (sphericalMean g x₀) s) s :=
      fun s => (hasDerivAt_id' s).mul (hMg_d1 s).hasDerivAt
    have hfun_eq : (fun s => kirchhoff g h x₀ s) =
        fun s => (sphericalMean g x₀ s + s * deriv (sphericalMean g x₀) s) +
          s * sphericalMean h x₀ s := by
      ext s
      rw [kirchhoff_eq_sphericalMean (hg.of_le (by norm_num)) hh.continuous x₀ s,
        (hd_wg s).deriv, one_mul]
    have hd0 : HasDerivAt
        (fun s => (sphericalMean g x₀ s + s * deriv (sphericalMean g x₀) s) +
          s * sphericalMean h x₀ s)
        ((deriv (sphericalMean g x₀) 0 +
            (1 * deriv (sphericalMean g x₀) 0 + 0 * deriv (deriv (sphericalMean g x₀)) 0)) +
          (1 * sphericalMean h x₀ 0 + 0 * deriv (sphericalMean h x₀) 0)) 0 :=
      ((hMg_d1 0).hasDerivAt.add ((hasDerivAt_id' 0).mul (hMg_d2 0).hasDerivAt)).add
        ((hasDerivAt_id' 0).mul (hMh_d1 0).hasDerivAt)
    rw [← hfun_eq] at hd0
    have hu_eq := (hUt_has x₀ 0).unique hd0
    have hdMg0 : deriv (sphericalMean g x₀) 0 = 0 := by
      rw [(hasDerivAt_sphericalMean_time (hg.of_le (by norm_num)) x₀ 0).deriv]
      simp only [zero_smul, add_zero]
      exact average_linear_toSphere_zero (fderiv ℝ g x₀)
    have hMh0 : sphericalMean h x₀ 0 = h x₀ := by
      unfold sphericalMean
      simp only [zero_smul, add_zero]
      exact average_toSphere_const (h x₀)
    linarith [hu_eq, hdMg0, hMh0]
  refine ⟨?_, ?_⟩
  · have hd0 := (hUt_has x₀ 0).hasDerivWithinAt (s := Ici 0)
    rwa [hUt0] at hd0
  · have hderiv_eq : (fun p : E3 × ℝ => deriv (fun s => kirchhoff g h p.1 s) p.2) = Ut :=
      funext fun p => (hUt_has p.1 p.2).deriv
    rw [hderiv_eq]
    have ht := (hUt_cont.tendsto (x₀, 0)).mono_left
      (nhdsWithin_le_nhds (s := {p : E3 × ℝ | 0 < p.2}))
    rwa [hUt0] at ht

end PDEBase.Hyperbolic
