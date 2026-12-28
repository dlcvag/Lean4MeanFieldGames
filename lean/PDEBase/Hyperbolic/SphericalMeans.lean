/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.EuclideanLaplacian

/-!
# Spherical means and the three-dimensional Euler–Poisson–Darboux equation

For `f : ℝ³ → ℝ`, the spherical mean over the sphere `∂B(x, r)` is defined via Mathlib's spherical
surface measure `MeasureTheory.Measure.toSphere` as the unit-sphere average
`sphericalMean f x r = ⨍ z : sphere 0 1, f (x + r • z) ∂volume.toSphere`.
This module proves Darboux's elliptic identity for spherical means of `C²` functions on `ℝ³` and
deduces the three-dimensional Euler–Poisson–Darboux equation for spherical means of classical
solutions of the wave equation (L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1,
Lemma 1, printed p. 70, specialized to `n = 3`).

Darboux's identity `∂_r² M_f(x, r) + (2 / r) ∂_r M_f(x, r) = M_{Δ f}(x, r)` is proved directly from
orthogonal invariance of `volume.toSphere` (`LinearIsometryEquiv.measurePreserving`): averaging the
second angular derivatives along rotations in the three coordinate planes at angle `0` annihilates
the spherical Laplacian `Δ g(z) - D²g(z)(z, z) - 2 Dg(z)(z)` on `sphere 0 1`.

## Main declarations

* `PDEBase.Hyperbolic.sphericalMean`: unit-sphere average of `z ↦ f (x + r • z)` on `ℝ³`
  (Evans §2.4.1, (12)–(13), p. 70).
* `PDEBase.Hyperbolic.sphericalMean_integrable`: integrability on `volume.toSphere` for continuous
  `f`, certifying non-vacuity of the average.
* `PDEBase.Hyperbolic.sphericalMean_laplacian`: Darboux's spherical-mean identity and spatial
  Laplacian commutation for `f ∈ C²(ℝ³)` and `r > 0` (Evans §2.4.1, pp. 70–71 and p. 77).
* `PDEBase.Hyperbolic.sphericalMean_contDiffOn`: `C^m([0, ∞) × [0, ∞))` regularity of `U(x; r, t)`
  for `u ∈ C^m(ℝ³ × [0, ∞))` (Evans §2.4.1, Lemma 1, p. 70, `n = 3`).
* `PDEBase.Hyperbolic.euler_poisson_darboux`: the Euler–Poisson–Darboux initial-value problem for
  spherical means of wave solutions in `ℝ³` (Evans §2.4.1, Lemma 1, p. 70, `n = 3`).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Laplacian
open scoped BigOperators Pointwise

noncomputable section

namespace PDEBase.Hyperbolic

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1

/-- **Spherical mean in `ℝ³`** (L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1,
formulas (12)–(13), printed p. 70, in dimension `n = 3`). Averages `z ↦ f (x + r • z)` over the
unit sphere `sphere 0 1` in `EuclideanSpace ℝ (Fin 3)` with respect to `volume.toSphere`. -/
def sphericalMean (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : ℝ :=
  ⨍ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    f (x + r • (z : EuclideanSpace ℝ (Fin 3))) ∂volume.toSphere

/-- **Integrability of the spherical-mean integrand** (supporting non-vacuity for L. C. Evans,
*Partial Differential Equations*, 2nd ed., §2.4.1, (12)–(13), printed p. 70). For every continuous
`f : ℝ³ → ℝ`, `x ∈ ℝ³`, and `r ∈ ℝ`, the map `z ↦ f (x + r • z)` is integrable on `sphere 0 1` with
respect to `volume.toSphere`. -/
theorem sphericalMean_integrable {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    Integrable
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        f (x + r • (z : EuclideanSpace ℝ (Fin 3))))
      volume.toSphere := by
  have hc : Continuous fun z : S2 => f (x + r • (z : E3)) :=
    hf.comp (continuous_const.add (continuous_subtype_val.const_smul r))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_of_continuous_S2 {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : S2 → G} (hg : Continuous g) :
    Integrable g volume.toSphere :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-! ### Orthogonal invariance of `volume.toSphere` -/

private def sphereEquiv (L : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ₜ S2 where
  toFun z := ⟨L z.1, by simp [mem_sphere_zero_iff_norm.mp z.2]⟩
  invFun z := ⟨L.symm z.1, by simp [mem_sphere_zero_iff_norm.mp z.2]⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem measurePreserving_sphereEquiv (L : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (sphereEquiv L) volume.toSphere volume.toSphere := by
  refine ⟨(sphereEquiv L).continuous.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (sphereEquiv L).continuous.measurable hs,
    Measure.toSphere_apply' volume (hs.preimage (sphereEquiv L).continuous.measurable),
    Measure.toSphere_apply' volume hs]
  congr 1
  have hpre : Ioo (0 : ℝ) 1 • ((↑) '' ((sphereEquiv L) ⁻¹' s)) =
      L ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext y
    constructor
    · rintro ⟨t, ht, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨t, ht, L z.1, ⟨sphereEquiv L z, hz, rfl⟩, (map_smul L t z.1).symm⟩
    · rintro ⟨t, ht, _, ⟨w, hw, rfl⟩, hy⟩
      change t • w.1 = L y at hy
      refine ⟨t, ht, L.symm w.1, ⟨(sphereEquiv L).symm w, ?_, rfl⟩, ?_⟩
      · simpa [sphereEquiv] using hw
      · apply L.injective
        change L (t • L.symm w.1) = L y
        rw [map_smul, L.apply_symm_apply, hy]
  have hmap := L.toHomeomorph.measurableEmbedding.map_apply volume (Ioo (0 : ℝ) 1 • ((↑) '' s))
  change (volume.map L) (Ioo (0 : ℝ) 1 • ((↑) '' s)) =
    volume (L ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s))) at hmap
  rw [hpre, ← hmap, L.measurePreserving.map_eq]

private theorem average_sphereEquiv (L : E3 ≃ₗᵢ[ℝ] E3) (φ : S2 → ℝ) :
    (⨍ z : S2, φ (sphereEquiv L z) ∂volume.toSphere) = ⨍ z : S2, φ z ∂volume.toSphere := by
  rw [MeasureTheory.average_eq, MeasureTheory.average_eq]
  congr 1
  exact (measurePreserving_sphereEquiv L).integral_comp (sphereEquiv L).measurableEmbedding φ

/-! ### Parametric regularity and differentiation under `volume.toSphere` -/

private theorem continuousOn_integral_sphere
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {S : Set H} (hSc : IsClosed S)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : H → S2 → G}
    (hF : ContinuousOn (fun q : H × S2 => F q.1 q.2) (S ×ˢ univ)) :
    ContinuousOn (fun p : H => ∫ z : S2, F p z ∂volume.toSphere) S := by
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let K : Set (H × S2) := (closedBall p₀ 1 ∩ S) ×ˢ (univ : Set S2)
  have hK_comp : IsCompact K := ((isCompact_closedBall p₀ 1).inter_right hSc).prod isCompact_univ
  have hK_sub : K ⊆ S ×ˢ univ := fun q hq => ⟨hq.1.2, trivial⟩
  let M : ℝ := (volume : Measure E3).toSphere.real univ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ₁, hδ₁, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hF.mono hK_sub)) (ε / M) (by positivity)
  refine ⟨min 1 δ₁, lt_min one_pos hδ₁, fun p hp hdist => ?_⟩
  have hp_cb : p ∈ closedBall p₀ 1 :=
    mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _)))
  have hp₀_cb : p₀ ∈ closedBall p₀ 1 := mem_closedBall_self zero_le_one
  have hc_p : Continuous (F p) :=
    continuousOn_univ.mp
      (hF.comp ((continuousOn_const (c := p)).prodMk continuousOn_id) fun z _ => ⟨hp, trivial⟩)
  have hc_p₀ : Continuous (F p₀) :=
    continuousOn_univ.mp
      (hF.comp ((continuousOn_const (c := p₀)).prodMk continuousOn_id) fun z _ => ⟨hp₀, trivial⟩)
  rw [dist_eq_norm, ← integral_sub (integrable_of_continuous_S2 hc_p)
    (integrable_of_continuous_S2 hc_p₀)]
  have hle : ‖∫ z : S2, (F p z - F p₀ z) ∂volume.toSphere‖ ≤
      (ε / M) * (volume : Measure E3).toSphere.real univ := by
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => ?_)
    have hd_q : dist (p, z) (p₀, z) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le hdist (min_le_right _ _)
    have hlt := hUC (p, z) ⟨⟨hp_cb, hp⟩, trivial⟩ (p₀, z) ⟨⟨hp₀_cb, hp₀⟩, trivial⟩ hd_q
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hstrict : (volume : Measure E3).toSphere.real univ < M := by simp [M]
  calc ‖∫ z : S2, (F p z - F p₀ z) ∂volume.toSphere‖
      ≤ (ε / M) * (volume : Measure E3).toSphere.real univ := hle
    _ < (ε / M) * M := by gcongr
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

private theorem hasFDerivWithinAt_integral_sphere
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {S : Set H} (hSc : IsClosed S) (hSconv : Convex ℝ S)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : H → S2 → G) (F' : H → S2 → (H →L[ℝ] G))
    (hF : ContinuousOn (fun q : H × S2 => F q.1 q.2) (S ×ˢ univ))
    (hF' : ContinuousOn (fun q : H × S2 => F' q.1 q.2) (S ×ˢ univ))
    (hd : ∀ z : S2, ∀ p ∈ S, HasFDerivWithinAt (fun q => F q z) (F' p z) S p)
    {p₀ : H} (hp₀ : p₀ ∈ S) :
    HasFDerivWithinAt (fun p => ∫ z : S2, F p z ∂volume.toSphere)
      (∫ z : S2, F' p₀ z ∂volume.toSphere) S p₀ := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let K : Set (H × S2) := (closedBall p₀ 1 ∩ S) ×ˢ (univ : Set S2)
  have hK_comp : IsCompact K := ((isCompact_closedBall p₀ 1).inter_right hSc).prod isCompact_univ
  have hK_sub : K ⊆ S ×ˢ univ := fun q hq => ⟨hq.1.2, trivial⟩
  let M : ℝ := (volume : Measure E3).toSphere.real univ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ₁, hδ₁, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hF'.mono hK_sub)) (c / M) (by positivity)
  let δ : ℝ := min 1 δ₁
  have hδ_pos : 0 < δ := lt_min one_pos hδ₁
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds p₀ hδ_pos] with p hp_ball hpS
  have hp_dist : dist p p₀ < δ := Metric.mem_ball.mp hp_ball
  have hseg_sub : segment ℝ p₀ p ⊆ Metric.ball p₀ δ ∩ S := by
    have hconv : Convex ℝ (Metric.ball p₀ δ ∩ S) := (convex_ball p₀ δ).inter hSconv
    exact hconv.segment_subset ⟨Metric.mem_ball_self hδ_pos, hp₀⟩ ⟨hp_ball, hpS⟩
  have hpt_bound : ∀ z : S2,
      ‖F p z - F p₀ z - F' p₀ z (p - p₀)‖ ≤ (c / M) * ‖p - p₀‖ := by
    intro z
    let g : H → G := fun q => F q z - F' p₀ z q
    have hg_d : ∀ q ∈ segment ℝ p₀ p,
        HasFDerivWithinAt g (F' q z - F' p₀ z) (segment ℝ p₀ p) q := by
      intro q hq
      have hq_mem := hseg_sub hq
      exact ((hd z q hq_mem.2).mono fun w hw => (hseg_sub hw).2).sub
        (F' p₀ z).hasFDerivWithinAt
    have hg_b : ∀ q ∈ segment ℝ p₀ p, ‖F' q z - F' p₀ z‖ ≤ c / M := by
      intro q hq
      have hq_mem := hseg_sub hq
      have hq_d : dist q p₀ < δ := Metric.mem_ball.mp hq_mem.1
      have hq_cb : q ∈ closedBall p₀ 1 :=
        mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hq_d (min_le_left _ _)))
      have hp₀_cb : p₀ ∈ closedBall p₀ 1 := mem_closedBall_self zero_le_one
      have hd_qz : dist (q, z) (p₀, z) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact lt_of_lt_of_le hq_d (min_le_right _ _)
      have hlt := hUC (q, z) ⟨⟨hq_cb, hq_mem.2⟩, trivial⟩ (p₀, z) ⟨⟨hp₀_cb, hp₀⟩, trivial⟩ hd_qz
      rw [dist_eq_norm] at hlt
      exact hlt.le
    have hmvt := (convex_segment p₀ p).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hg_d hg_b (left_mem_segment ℝ p₀ p) (right_mem_segment ℝ p₀ p)
    have hge : g p - g p₀ = F p z - F p₀ z - F' p₀ z (p - p₀) := by
      simp only [g, map_sub]
      abel
    rwa [hge] at hmvt
  have hc_p : Continuous (F p) :=
    continuousOn_univ.mp
      (hF.comp ((continuousOn_const (c := p)).prodMk continuousOn_id) fun z _ => ⟨hpS, trivial⟩)
  have hc_p₀ : Continuous (F p₀) :=
    continuousOn_univ.mp
      (hF.comp ((continuousOn_const (c := p₀)).prodMk continuousOn_id) fun z _ => ⟨hp₀, trivial⟩)
  have hc_F' : Continuous (F' p₀) :=
    continuousOn_univ.mp
      (hF'.comp ((continuousOn_const (c := p₀)).prodMk continuousOn_id) fun z _ => ⟨hp₀, trivial⟩)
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

private theorem contDiffOn_integral_sphere
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {S : Set H} (hSc : IsClosed S) (hSconv : Convex ℝ S) (hSud : UniqueDiffOn ℝ S)
    (m : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : H × E3 → G},
      ContDiffOn ℝ (m : WithTop ℕ∞) W (S ×ˢ univ) →
      ContDiffOn ℝ (m : WithTop ℕ∞) (fun p : H => ∫ z : S2, W (p, z.1) ∂volume.toSphere) S := by
  induction m with
  | zero =>
    intro G _ _ W hW
    rw [Nat.cast_zero, contDiffOn_zero] at hW ⊢
    refine continuousOn_integral_sphere hSc ?_
    exact hW.comp
      (continuousOn_fst.prodMk (continuous_subtype_val.comp_continuousOn continuousOn_snd))
      fun q hq => ⟨hq.1, trivial⟩
  | succ k ih =>
    intro G _ _ W hW
    have hSud' : UniqueDiffOn ℝ (S ×ˢ (univ : Set E3)) := hSud.prod uniqueDiffOn_univ
    let L_in : H →L[ℝ] H × E3 := ContinuousLinearMap.inl ℝ H E3
    let W' : H × E3 → (H →L[ℝ] G) := fun q => (fderivWithin ℝ W (S ×ˢ univ) q).comp L_in
    have hW'_cd : ContDiffOn ℝ (k : WithTop ℕ∞) W' (S ×ˢ univ) :=
      (hW.fderivWithin hSud' (by norm_cast)).clm_comp (contDiffOn_const (c := L_in))
    have hW_diff : DifferentiableOn ℝ W (S ×ˢ univ) := hW.differentiableOn (by simp)
    have hd_slice : ∀ z : S2, ∀ p ∈ S,
        HasFDerivWithinAt (fun q => W (q, z.1)) (W' (p, z.1)) S p := by
      intro z p hp
      have h1 : HasFDerivWithinAt W (fderivWithin ℝ W (S ×ˢ univ) (p, z.1))
          (S ×ˢ univ) (p, z.1) :=
        (hW_diff (p, z.1) ⟨hp, trivial⟩).hasFDerivWithinAt
      have h2 : HasFDerivWithinAt (fun q : H => (q, z.1)) L_in S p :=
        (hasFDerivWithinAt_id p S).prodMk (hasFDerivWithinAt_const z.1 p S)
      exact h1.comp p h2 (fun q hq => (⟨hq, trivial⟩ : (q, z.1) ∈ S ×ˢ univ))
    have hF_cont : ContinuousOn (fun q : H × S2 => W (q.1, q.2.1)) (S ×ˢ univ) :=
      hW.continuousOn.comp
        (continuousOn_fst.prodMk (continuous_subtype_val.comp_continuousOn continuousOn_snd))
        fun q hq => ⟨hq.1, trivial⟩
    have hF'_cont : ContinuousOn (fun q : H × S2 => W' (q.1, q.2.1)) (S ×ˢ univ) :=
      hW'_cd.continuousOn.comp
        (continuousOn_fst.prodMk (continuous_subtype_val.comp_continuousOn continuousOn_snd))
        fun q hq => ⟨hq.1, trivial⟩
    have hfd : ∀ p ∈ S, HasFDerivWithinAt (fun q => ∫ z : S2, W (q, z.1) ∂volume.toSphere)
        (∫ z : S2, W' (p, z.1) ∂volume.toSphere) S p :=
      fun p hp => hasFDerivWithinAt_integral_sphere hSc hSconv
        (fun q z => W (q, z.1)) (fun q z => W' (q, z.1)) hF_cont hF'_cont hd_slice hp
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderivWithin hSud]
    refine ⟨fun p hp => (hfd p hp).differentiableWithinAt, by simp, ?_⟩
    refine (ih hW'_cd).congr fun p hp => ?_
    exact (hfd p hp).fderivWithin (hSud p hp)

private theorem hasDerivWithinAt_average_sphere
    {S : Set ℝ} (hSc : IsClosed S) (hSconv : Convex ℝ S)
    (F F' : ℝ → S2 → ℝ)
    (hF : ContinuousOn (fun q : ℝ × S2 => F q.1 q.2) (S ×ˢ univ))
    (hF' : ContinuousOn (fun q : ℝ × S2 => F' q.1 q.2) (S ×ˢ univ))
    (hd : ∀ z : S2, ∀ s ∈ S, HasDerivWithinAt (fun τ => F τ z) (F' s z) S s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S) :
    HasDerivWithinAt (fun s => ⨍ z : S2, F s z ∂volume.toSphere)
      (⨍ z : S2, F' s₀ z ∂volume.toSphere) S s₀ := by
  let L : ℝ → ℝ →L[ℝ] ℝ := fun a => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a
  have hL : Continuous L := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous
  have hF'L : ContinuousOn (fun q : ℝ × S2 => L (F' q.1 q.2)) (S ×ˢ univ) :=
    hL.comp_continuousOn hF'
  have hd_f : ∀ z : S2, ∀ s ∈ S, HasFDerivWithinAt (fun τ => F τ z) (L (F' s z)) S s :=
    fun z s hs => (hd z s hs).hasFDerivWithinAt
  have hfd := (hasFDerivWithinAt_integral_sphere hSc hSconv F (fun s z => L (F' s z))
    hF hF'L hd_f hs₀).hasDerivWithinAt
  have hc_F' : Continuous (F' s₀) :=
    continuousOn_univ.mp
      (hF'.comp ((continuousOn_const (c := s₀)).prodMk continuousOn_id) fun z _ => ⟨hs₀, trivial⟩)
  have hint_L : Integrable (fun z : S2 => L (F' s₀ z)) volume.toSphere :=
    integrable_of_continuous_S2 (hL.comp hc_F')
  have hval : (∫ z : S2, L (F' s₀ z) ∂volume.toSphere) 1 = ∫ z : S2, F' s₀ z ∂volume.toSphere := by
    rw [ContinuousLinearMap.integral_apply hint_L 1]
    simp [L]
  rw [hval] at hfd
  have hmul := hfd.const_mul ((volume : Measure E3).toSphere.real univ)⁻¹
  have heq_fn : (fun s => ((volume : Measure E3).toSphere.real univ)⁻¹ *
      ∫ z : S2, F s z ∂volume.toSphere) = fun s => ⨍ z : S2, F s z ∂volume.toSphere := by
    ext s
    rw [MeasureTheory.average_eq, smul_eq_mul]
  have heq_val : ((volume : Measure E3).toSphere.real univ)⁻¹ *
      ∫ z : S2, F' s₀ z ∂volume.toSphere = ⨍ z : S2, F' s₀ z ∂volume.toSphere := by
    rw [MeasureTheory.average_eq, smul_eq_mul]
  rwa [heq_fn, heq_val] at hmul

private theorem hasDerivAt_average_sphere
    (F F' : ℝ → S2 → ℝ)
    (hF : Continuous (fun q : ℝ × S2 => F q.1 q.2))
    (hF' : Continuous (fun q : ℝ × S2 => F' q.1 q.2))
    (hd : ∀ z : S2, ∀ s : ℝ, HasDerivAt (fun τ => F τ z) (F' s z) s)
    (s₀ : ℝ) :
    HasDerivAt (fun s => ⨍ z : S2, F s z ∂volume.toSphere)
      (⨍ z : S2, F' s₀ z ∂volume.toSphere) s₀ := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_average_sphere isClosed_univ convex_univ F F'
    hF.continuousOn hF'.continuousOn (fun z s _ => (hd z s).hasDerivWithinAt) (mem_univ s₀)

/-! ### Plane rotations on `ℝ³` and Darboux's spherical-mean identity -/

private def rotPlaneVecU (i j : Fin 3) (y : E3) : E3 :=
  y i • EuclideanSpace.single i 1 + y j • EuclideanSpace.single j 1

private def rotPlaneVecV (i j : Fin 3) (y : E3) : E3 :=
  (-y j) • EuclideanSpace.single i 1 + y i • EuclideanSpace.single j 1

private def rotPlaneFun (i j : Fin 3) (θ : ℝ) (y : E3) : E3 :=
  y + (Real.cos θ - 1) • rotPlaneVecU i j y + Real.sin θ • rotPlaneVecV i j y

private theorem rotPlaneFun_apply {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) (y : E3) (k : Fin 3) :
    rotPlaneFun i j θ y k =
      if k = i then Real.cos θ * y i - Real.sin θ * y j
      else if k = j then Real.sin θ * y i + Real.cos θ * y j
      else y k := by
  simp only [rotPlaneFun, rotPlaneVecU, rotPlaneVecV, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul]
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte, hij]
    ring
  · by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, hij.symm]
      ring
    · simp [hki, hkj]

private theorem rotPlaneFun_comp_neg {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) (y : E3) :
    rotPlaneFun i j (-θ) (rotPlaneFun i j θ y) = y := by
  ext k
  have hcs := Real.cos_sq_add_sin_sq θ
  change rotPlaneFun i j (-θ) (rotPlaneFun i j θ y) k = y k
  rw [rotPlaneFun_apply hij (-θ) _ k, Real.cos_neg, Real.sin_neg]
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte, rotPlaneFun_apply hij, hij.symm]
    linear_combination y k * hcs
  · by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, rotPlaneFun_apply hij, hij.symm]
      linear_combination y k * hcs
    · simp [hki, hkj, rotPlaneFun_apply hij]

private def rotPlaneEquiv (i j : Fin 3) (hij : i ≠ j) (θ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotPlaneFun i j θ
  map_add' x y := by
    ext k
    change rotPlaneFun i j θ (x + y) k = rotPlaneFun i j θ x k + rotPlaneFun i j θ y k
    rw [rotPlaneFun_apply hij, rotPlaneFun_apply hij, rotPlaneFun_apply hij]
    simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext k
    change rotPlaneFun i j θ (c • x) k = c * rotPlaneFun i j θ x k
    rw [rotPlaneFun_apply hij, rotPlaneFun_apply hij]
    simp only [PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring
  invFun := rotPlaneFun i j (-θ)
  left_inv y := rotPlaneFun_comp_neg hij θ y
  right_inv y := by simpa only [neg_neg] using rotPlaneFun_comp_neg hij (-θ) y
  norm_map' y := by
    have hsq : ‖rotPlaneFun i j θ y‖ ^ 2 = ‖y‖ ^ 2 := by
      have hnorm_case : ∀ a b : Fin 3, a ≠ b →
          (rotPlaneFun a b θ y 0) ^ 2 + (rotPlaneFun a b θ y 1) ^ 2 +
            (rotPlaneFun a b θ y 2) ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq θ
        have h01 : (0 : Fin 3) ≠ 1 := by decide
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        intro a b hab
        fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
        · change (rotPlaneFun 0 1 θ y 0) ^ 2 + (rotPlaneFun 0 1 θ y 1) ^ 2 +
            (rotPlaneFun 0 1 θ y 2) ^ 2 = _
          rw [rotPlaneFun_apply h01, rotPlaneFun_apply h01, rotPlaneFun_apply h01]
          simp only [↓reduceIte, h10, h20, h21]
          linear_combination (y 0 ^ 2 + y 1 ^ 2) * hcs
        · change (rotPlaneFun 0 2 θ y 0) ^ 2 + (rotPlaneFun 0 2 θ y 1) ^ 2 +
            (rotPlaneFun 0 2 θ y 2) ^ 2 = _
          rw [rotPlaneFun_apply h02, rotPlaneFun_apply h02, rotPlaneFun_apply h02]
          simp only [↓reduceIte, h10, h12, h20]
          linear_combination (y 0 ^ 2 + y 2 ^ 2) * hcs
        · change (rotPlaneFun 1 0 θ y 0) ^ 2 + (rotPlaneFun 1 0 θ y 1) ^ 2 +
            (rotPlaneFun 1 0 θ y 2) ^ 2 = _
          rw [rotPlaneFun_apply h10, rotPlaneFun_apply h10, rotPlaneFun_apply h10]
          simp only [↓reduceIte, h01, h21, h20]
          linear_combination (y 1 ^ 2 + y 0 ^ 2) * hcs
        · change (rotPlaneFun 1 2 θ y 0) ^ 2 + (rotPlaneFun 1 2 θ y 1) ^ 2 +
            (rotPlaneFun 1 2 θ y 2) ^ 2 = _
          rw [rotPlaneFun_apply h12, rotPlaneFun_apply h12, rotPlaneFun_apply h12]
          simp only [↓reduceIte, h01, h02, h21]
          linear_combination (y 1 ^ 2 + y 2 ^ 2) * hcs
        · change (rotPlaneFun 2 0 θ y 0) ^ 2 + (rotPlaneFun 2 0 θ y 1) ^ 2 +
            (rotPlaneFun 2 0 θ y 2) ^ 2 = _
          rw [rotPlaneFun_apply h20, rotPlaneFun_apply h20, rotPlaneFun_apply h20]
          simp only [↓reduceIte, h02, h12, h10]
          linear_combination (y 2 ^ 2 + y 0 ^ 2) * hcs
        · change (rotPlaneFun 2 1 θ y 0) ^ 2 + (rotPlaneFun 2 1 θ y 1) ^ 2 +
            (rotPlaneFun 2 1 θ y 2) ^ 2 = _
          rw [rotPlaneFun_apply h21, rotPlaneFun_apply h21, rotPlaneFun_apply h21]
          simp only [↓reduceIte, h02, h01, h12]
          linear_combination (y 2 ^ 2 + y 1 ^ 2) * hcs
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]
      exact hnorm_case i j hij
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem average_rotPlane_second_deriv_zero {i j : Fin 3} (hij : i ≠ j)
    {g : E3 → ℝ} (hg : ContDiff ℝ 2 g) :
    (⨍ z : S2,
      (fderiv ℝ (fderiv ℝ g) z.1 (rotPlaneVecV i j z.1) (rotPlaneVecV i j z.1) -
        fderiv ℝ g z.1 (rotPlaneVecU i j z.1))
      ∂volume.toSphere) = 0 := by
  let c : S2 → ℝ → E3 := fun z θ => rotPlaneFun i j θ z.1
  let c' : S2 → ℝ → E3 := fun z θ =>
    (-Real.sin θ) • rotPlaneVecU i j z.1 + Real.cos θ • rotPlaneVecV i j z.1
  have hc : ∀ z : S2, ∀ θ : ℝ, HasDerivAt (c z) (c' z θ) θ := by
    intro z θ
    have h1 : HasDerivAt (fun τ => Real.cos τ - 1) (-Real.sin θ) θ :=
      (Real.hasDerivAt_cos θ).sub_const 1
    have h2 : HasDerivAt (fun τ => z.1 + (Real.cos τ - 1) • rotPlaneVecU i j z.1)
        ((-Real.sin θ) • rotPlaneVecU i j z.1) θ :=
      (h1.smul_const (rotPlaneVecU i j z.1)).const_add z.1
    have h3 : HasDerivAt (fun τ => Real.sin τ • rotPlaneVecV i j z.1)
        (Real.cos θ • rotPlaneVecV i j z.1) θ := (Real.hasDerivAt_sin θ).smul_const _
    exact h2.add h3
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hg1_cd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hg2 : Differentiable ℝ (fderiv ℝ g) := hg1_cd.differentiable (by simp)
  have hg2_cont : Continuous (fderiv ℝ (fderiv ℝ g)) := hg1_cd.continuous_fderiv (by simp)
  have hd1 : ∀ z : S2, ∀ θ : ℝ,
      HasDerivAt (fun τ => g (c z τ)) (fderiv ℝ g (c z θ) (c' z θ)) θ :=
    fun z θ => (hg1 (c z θ)).hasFDerivAt.comp_hasDerivAt θ (hc z θ)
  have hcont_u : Continuous (rotPlaneVecU i j) := by
    unfold rotPlaneVecU
    exact ((EuclideanSpace.proj i).continuous.smul
        (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))).add
      ((EuclideanSpace.proj j).continuous.smul
        (continuous_const (y := EuclideanSpace.single j (1 : ℝ))))
  have hcont_v : Continuous (rotPlaneVecV i j) := by
    unfold rotPlaneVecV
    exact ((EuclideanSpace.proj j).continuous.neg.smul
        (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))).add
      ((EuclideanSpace.proj i).continuous.smul
        (continuous_const (y := EuclideanSpace.single j (1 : ℝ))))
  have hcont_c : Continuous fun q : ℝ × S2 => c q.2 q.1 := by
    unfold c rotPlaneFun
    exact (continuous_subtype_val.comp continuous_snd).add
      (((Real.continuous_cos.comp continuous_fst).sub (continuous_const (y := (1 : ℝ)))).smul
        (hcont_u.comp (continuous_subtype_val.comp continuous_snd))) |>.add
      ((Real.continuous_sin.comp continuous_fst).smul
        (hcont_v.comp (continuous_subtype_val.comp continuous_snd)))
  have hcont_c' : Continuous fun q : ℝ × S2 => c' q.2 q.1 := by
    unfold c'
    exact ((Real.continuous_sin.comp continuous_fst).neg.smul
        (hcont_u.comp (continuous_subtype_val.comp continuous_snd))).add
      ((Real.continuous_cos.comp continuous_fst).smul
        (hcont_v.comp (continuous_subtype_val.comp continuous_snd)))
  have hF0_cont : Continuous fun q : ℝ × S2 => g (c q.2 q.1) := hg.continuous.comp hcont_c
  have hF1_cont : Continuous fun q : ℝ × S2 => fderiv ℝ g (c q.2 q.1) (c' q.2 q.1) :=
    ((hg.continuous_fderiv (by simp)).comp hcont_c).clm_apply hcont_c'
  have h_avg_const : ∀ θ : ℝ,
      (⨍ z : S2, g (c z θ) ∂volume.toSphere) = ⨍ z : S2, g z.1 ∂volume.toSphere :=
    fun θ => average_sphereEquiv (rotPlaneEquiv i j hij θ) (fun w => g w.1)
  have h_d1 : ∀ θ : ℝ,
      HasDerivAt (fun τ => ⨍ z : S2, g (c z τ) ∂volume.toSphere)
        (⨍ z : S2, fderiv ℝ g (c z θ) (c' z θ) ∂volume.toSphere) θ :=
    hasDerivAt_average_sphere (fun θ z => g (c z θ))
      (fun θ z => fderiv ℝ g (c z θ) (c' z θ)) hF0_cont hF1_cont hd1
  have h_first_zero : ∀ θ : ℝ,
      (⨍ z : S2, fderiv ℝ g (c z θ) (c' z θ) ∂volume.toSphere) = 0 := by
    intro θ
    have hconst_d : HasDerivAt (fun τ => ⨍ z : S2, g (c z τ) ∂volume.toSphere) 0 θ := by
      rw [funext h_avg_const]
      exact hasDerivAt_const θ _
    exact (h_d1 θ).unique hconst_d
  let F2 : ℝ → S2 → ℝ := fun θ z =>
    fderiv ℝ (fderiv ℝ g) (c z θ) (c' z θ) (c' z θ) +
      fderiv ℝ g (c z θ)
        ((-Real.cos θ) • rotPlaneVecU i j z.1 + (-Real.sin θ) • rotPlaneVecV i j z.1)
  have hc'_all : ∀ z : S2, ∀ θ : ℝ,
      HasDerivAt (c' z)
        ((-Real.cos θ) • rotPlaneVecU i j z.1 + (-Real.sin θ) • rotPlaneVecV i j z.1) θ := by
    intro z θ
    unfold c'
    exact ((Real.hasDerivAt_sin θ).neg.smul_const _).add
      (((Real.hasDerivAt_cos θ)).smul_const _)
  have hd2_all : ∀ z : S2, ∀ θ : ℝ,
      HasDerivAt (fun τ => fderiv ℝ g (c z τ) (c' z τ)) (F2 θ z) θ :=
    fun z θ => ((hg2 (c z θ)).hasFDerivAt.comp_hasDerivAt θ (hc z θ)).clm_apply (hc'_all z θ)
  have hcont_c'' : Continuous fun q : ℝ × S2 =>
      (-Real.cos q.1) • rotPlaneVecU i j q.2.1 + (-Real.sin q.1) • rotPlaneVecV i j q.2.1 :=
    (((Real.continuous_cos.comp continuous_fst).neg.smul
        (hcont_u.comp (continuous_subtype_val.comp continuous_snd))).add
      ((Real.continuous_sin.comp continuous_fst).neg.smul
        (hcont_v.comp (continuous_subtype_val.comp continuous_snd))))
  have hF2_all_cont : Continuous fun q : ℝ × S2 => F2 q.1 q.2 :=
    ((((hg2_cont.comp hcont_c).clm_apply hcont_c').clm_apply hcont_c')).add
      (((hg.continuous_fderiv (by simp)).comp hcont_c).clm_apply hcont_c'')
  have h_d2 := hasDerivAt_average_sphere
    (fun θ z => fderiv ℝ g (c z θ) (c' z θ)) F2 hF1_cont hF2_all_cont hd2_all 0
  have h_zero_d : HasDerivAt
      (fun θ => ⨍ z : S2, fderiv ℝ g (c z θ) (c' z θ) ∂volume.toSphere) 0 0 := by
    rw [funext h_first_zero]
    exact hasDerivAt_const 0 0
  have h_eq0 : (⨍ z : S2, F2 0 z ∂volume.toSphere) = 0 := h_d2.unique h_zero_d
  rw [← h_eq0]
  congr 1; ext z
  have hc0 : c z 0 = z.1 := by simp [c, rotPlaneFun]
  have hc'z0 : c' z 0 = rotPlaneVecV i j z.1 := by simp [c']
  simp [F2, hc0, hc'z0, map_neg, sub_eq_add_neg]

private theorem sphere_laplacian_identity {g : E3 → ℝ} (hg : ContDiff ℝ 2 g) :
    (⨍ z : S2,
      (Δ g z.1 - fderiv ℝ (fderiv ℝ g) z.1 z.1 z.1 - 2 * fderiv ℝ g z.1 z.1)
      ∂volume.toSphere) = 0 := by
  have h01 := average_rotPlane_second_deriv_zero (show (0 : Fin 3) ≠ 1 by decide) hg
  have h12 := average_rotPlane_second_deriv_zero (show (1 : Fin 3) ≠ 2 by decide) hg
  have h20 := average_rotPlane_second_deriv_zero (show (2 : Fin 3) ≠ 0 by decide) hg
  have hpt : ∀ z : S2,
      Δ g z.1 - fderiv ℝ (fderiv ℝ g) z.1 z.1 z.1 - 2 * fderiv ℝ g z.1 z.1 =
        (fderiv ℝ (fderiv ℝ g) z.1 (rotPlaneVecV 0 1 z.1) (rotPlaneVecV 0 1 z.1) -
          fderiv ℝ g z.1 (rotPlaneVecU 0 1 z.1)) +
        (fderiv ℝ (fderiv ℝ g) z.1 (rotPlaneVecV 1 2 z.1) (rotPlaneVecV 1 2 z.1) -
          fderiv ℝ g z.1 (rotPlaneVecU 1 2 z.1)) +
        (fderiv ℝ (fderiv ℝ g) z.1 (rotPlaneVecV 2 0 z.1) (rotPlaneVecV 2 0 z.1) -
          fderiv ℝ g z.1 (rotPlaneVecU 2 0 z.1)) := by
    intro z
    have hnorm : z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 = 1 := by
      have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      have h2 : ‖z.1‖ ^ 2 = 1 := by rw [h1, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h2
    have hdecomp : z.1 = z.1 0 • EuclideanSpace.single 0 1 +
        z.1 1 • EuclideanSpace.single 1 1 + z.1 2 • EuclideanSpace.single 2 1 := by
      ext k
      fin_cases k <;> simp
    let B := fderiv ℝ (fderiv ℝ g) z.1
    let L := fderiv ℝ g z.1
    have hsymm : ∀ u v : E3, B u v = B v u :=
      fun u v => (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
    have hlap : Δ g z.1 =
        B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) +
        B (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) := by
      rw [laplacian_eq_sum_fderiv_euclidean, Fin.sum_univ_three]
    have hB10 : B (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
        B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := hsymm _ _
    have hB20 : B (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1) =
        B (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1) := hsymm _ _
    have hB21 : B (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1) =
        B (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) := hsymm _ _
    change Δ g z.1 - B z.1 z.1 - 2 * L z.1 =
      (B (rotPlaneVecV 0 1 z.1) (rotPlaneVecV 0 1 z.1) - L (rotPlaneVecU 0 1 z.1)) +
      (B (rotPlaneVecV 1 2 z.1) (rotPlaneVecV 1 2 z.1) - L (rotPlaneVecU 1 2 z.1)) +
      (B (rotPlaneVecV 2 0 z.1) (rotPlaneVecV 2 0 z.1) - L (rotPlaneVecU 2 0 z.1))
    have hBzz : B z.1 z.1 =
        z.1 0 ^ 2 * B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        z.1 1 ^ 2 * B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) +
        z.1 2 ^ 2 * B (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) +
        2 * z.1 0 * z.1 1 * B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
        2 * z.1 0 * z.1 2 * B (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1) +
        2 * z.1 1 * z.1 2 * B (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) := by
      conv_lhs => rw [hdecomp]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hB10, hB20, hB21]
      ring
    have hLz : L z.1 =
        z.1 0 * L (EuclideanSpace.single 0 1) +
        z.1 1 * L (EuclideanSpace.single 1 1) +
        z.1 2 * L (EuclideanSpace.single 2 1) := by
      conv_lhs => rw [hdecomp]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [hlap, hBzz, hLz]
    simp only [rotPlaneVecV, rotPlaneVecU, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hB10, hB20, hB21]
    linear_combination
      -(B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) +
        B (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1)) * hnorm
  let A01 : S2 → ℝ := fun z =>
    fderiv ℝ (fderiv ℝ g) z.1 (rotPlaneVecV 0 1 z.1) (rotPlaneVecV 0 1 z.1) -
      fderiv ℝ g z.1 (rotPlaneVecU 0 1 z.1)
  let A12 : S2 → ℝ := fun z =>
    fderiv ℝ (fderiv ℝ g) z.1 (rotPlaneVecV 1 2 z.1) (rotPlaneVecV 1 2 z.1) -
      fderiv ℝ g z.1 (rotPlaneVecU 1 2 z.1)
  let A20 : S2 → ℝ := fun z =>
    fderiv ℝ (fderiv ℝ g) z.1 (rotPlaneVecV 2 0 z.1) (rotPlaneVecV 2 0 z.1) -
      fderiv ℝ g z.1 (rotPlaneVecU 2 0 z.1)
  have hg1_cd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hg2_cont : Continuous (fderiv ℝ (fderiv ℝ g)) := hg1_cd.continuous_fderiv (by simp)
  have hcA : ∀ i j : Fin 3, Continuous fun z : S2 =>
      fderiv ℝ (fderiv ℝ g) z.1 (rotPlaneVecV i j z.1) (rotPlaneVecV i j z.1) -
        fderiv ℝ g z.1 (rotPlaneVecU i j z.1) := by
    intro i j
    have hu : Continuous fun z : S2 => rotPlaneVecU i j z.1 := by
      unfold rotPlaneVecU
      exact (((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).smul
          (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))).add
        (((EuclideanSpace.proj j).continuous.comp continuous_subtype_val).smul
          (continuous_const (y := EuclideanSpace.single j (1 : ℝ))))
    have hv : Continuous fun z : S2 => rotPlaneVecV i j z.1 := by
      unfold rotPlaneVecV
      exact (((EuclideanSpace.proj j).continuous.comp continuous_subtype_val).neg.smul
          (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))).add
        (((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).smul
          (continuous_const (y := EuclideanSpace.single j (1 : ℝ))))
    exact (((hg2_cont.comp continuous_subtype_val).clm_apply hv).clm_apply hv).sub
      (((hg.continuous_fderiv (by simp)).comp continuous_subtype_val).clm_apply hu)
  have hi01 : Integrable A01 volume.toSphere := integrable_of_continuous_S2 (hcA 0 1)
  have hi12 : Integrable A12 volume.toSphere := integrable_of_continuous_S2 (hcA 1 2)
  have hi20 : Integrable A20 volume.toSphere := integrable_of_continuous_S2 (hcA 2 0)
  have hi012 : Integrable (fun z => A01 z + A12 z) volume.toSphere := hi01.add hi12
  have heq_fn : (fun z : S2 =>
      Δ g z.1 - fderiv ℝ (fderiv ℝ g) z.1 z.1 z.1 - 2 * fderiv ℝ g z.1 z.1) =
      fun z => (A01 z + A12 z) + A20 z := funext hpt
  rw [heq_fn, MeasureTheory.average_fun_add hi012 hi20,
    MeasureTheory.average_fun_add hi01 hi12]
  linarith [h01, h12, h20]

private theorem hasDerivAt_sphericalMean_r {f : E3 → ℝ} (hf : ContDiff ℝ 1 f)
    (x : E3) (r : ℝ) :
    HasDerivAt (sphericalMean f x)
      (⨍ z : S2, fderiv ℝ f (x + r • z.1) z.1 ∂volume.toSphere) r := by
  have heq : sphericalMean f x = fun s => ⨍ z : S2, f (x + s • z.1) ∂volume.toSphere := rfl
  rw [heq]
  have hf_d : Differentiable ℝ f := hf.differentiable (by simp)
  have hc_pos : Continuous fun q : ℝ × S2 => x + q.1 • q.2.1 :=
    (continuous_const (y := x)).add
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have hF_cont : Continuous fun q : ℝ × S2 => f (x + q.1 • q.2.1) := hf.continuous.comp hc_pos
  have hF'_cont : Continuous fun q : ℝ × S2 => fderiv ℝ f (x + q.1 • q.2.1) q.2.1 :=
    ((hf.continuous_fderiv (by simp)).comp hc_pos).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  refine hasDerivAt_average_sphere
    (fun s z => f (x + s • z.1)) (fun s z => fderiv ℝ f (x + s • z.1) z.1)
    hF_cont hF'_cont (fun z s => ?_) r
  let Lz : ℝ →L[ℝ] E3 := (ContinuousLinearMap.id ℝ ℝ).smulRight z.1
  have hlin : HasFDerivAt (fun τ : ℝ => x + τ • z.1) Lz s := Lz.hasFDerivAt.const_add x
  have hcomp := ((hf_d (x + s • z.1)).hasFDerivAt.comp s hlin).hasDerivAt
  have hval : ((fderiv ℝ f (x + s • z.1)).comp Lz) 1 = fderiv ℝ f (x + s • z.1) z.1 := by
    simp [Lz]
  rw [hval] at hcomp
  exact hcomp

private theorem hasDerivAt_sphericalMean_rr {f : E3 → ℝ} (hf : ContDiff ℝ 2 f)
    (x : E3) (r : ℝ) :
    HasDerivAt (fun s => deriv (sphericalMean f x) s)
      (⨍ z : S2, fderiv ℝ (fderiv ℝ f) (x + r • z.1) z.1 z.1 ∂volume.toSphere) r := by
  have heq : (fun s => deriv (sphericalMean f x) s) =
      fun s => ⨍ z : S2, fderiv ℝ f (x + s • z.1) z.1 ∂volume.toSphere :=
    funext fun s => (hasDerivAt_sphericalMean_r (hf.of_le (by norm_num)) x s).deriv
  rw [heq]
  have hf1_cd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hf2_d : Differentiable ℝ (fderiv ℝ f) := hf1_cd.differentiable (by simp)
  have hf2_cont : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1_cd.continuous_fderiv (by simp)
  have hc_pos : Continuous fun q : ℝ × S2 => x + q.1 • q.2.1 :=
    (continuous_const (y := x)).add
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have hF_cont : Continuous fun q : ℝ × S2 => fderiv ℝ f (x + q.1 • q.2.1) q.2.1 :=
    ((hf.continuous_fderiv (by simp)).comp hc_pos).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  have hF'_cont : Continuous fun q : ℝ × S2 =>
      fderiv ℝ (fderiv ℝ f) (x + q.1 • q.2.1) q.2.1 q.2.1 :=
    (((hf2_cont.comp hc_pos).clm_apply
        (continuous_subtype_val.comp continuous_snd)).clm_apply
      (continuous_subtype_val.comp continuous_snd))
  refine hasDerivAt_average_sphere
    (fun s z => fderiv ℝ f (x + s • z.1) z.1)
    (fun s z => fderiv ℝ (fderiv ℝ f) (x + s • z.1) z.1 z.1)
    hF_cont hF'_cont (fun z s => ?_) r
  let Lz : ℝ →L[ℝ] E3 := (ContinuousLinearMap.id ℝ ℝ).smulRight z.1
  have hlin : HasFDerivAt (fun τ : ℝ => x + τ • z.1) Lz s := Lz.hasFDerivAt.const_add x
  let evz : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z.1
  have hcomp :=
    (evz.hasFDerivAt.comp s ((hf2_d (x + s • z.1)).hasFDerivAt.comp s hlin)).hasDerivAt
  have hval : (evz.comp ((fderiv ℝ (fderiv ℝ f) (x + s • z.1)).comp Lz)) 1 =
      fderiv ℝ (fderiv ℝ f) (x + s • z.1) z.1 z.1 := by
    simp [evz, Lz]
  rw [hval] at hcomp
  exact hcomp

/-- **Darboux's spherical-mean identity and spatial Laplacian commutation in `ℝ³`**
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1, Lemma 1 proof, pp. 70–71, and
Theorem 2 proof, p. 77, for `n = 3`). For `f ∈ C²(ℝ³)`, `x ∈ ℝ³`, and `r > 0`:
* `∂_r² (sphericalMean f x r) + (2 / r) * ∂_r (sphericalMean f x r) = sphericalMean (Δ f) x r`,
* `Δ (fun y => sphericalMean f y r) x = sphericalMean (Δ f) x r`. -/
theorem sphericalMean_laplacian {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    deriv (fun s => deriv (sphericalMean f x) s) r + (2 / r) * deriv (sphericalMean f x) r =
        sphericalMean (Δ f) x r ∧
      Δ (fun y => sphericalMean f y r) x = sphericalMean (Δ f) x r := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hf_d : Differentiable ℝ f := hf.differentiable (by simp)
  have hf1_cd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hf2_d : Differentiable ℝ (fderiv ℝ f) := hf1_cd.differentiable (by simp)
  have hf2_cont : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1_cd.continuous_fderiv (by simp)
  constructor
  · -- Part 1: Radial Darboux identity by rescaling `g(y) = f(x + r • y)`
    let g : E3 → ℝ := fun y => f (x + r • y)
    have hg_cd : ContDiff ℝ 2 g :=
      hf.comp ((contDiff_const (c := x)).add (contDiff_id.const_smul r))
    have haff : ∀ y : E3,
        HasFDerivAt (fun w : E3 => x + r • w) (r • ContinuousLinearMap.id ℝ E3) y :=
      fun y => (((hasFDerivAt_id (𝕜 := ℝ) (E := E3) y).const_smul r).const_add x)
    have hg_fd : ∀ y : E3, fderiv ℝ g y = r • fderiv ℝ f (x + r • y) := by
      intro y
      have hcomp := (hf_d (x + r • y)).hasFDerivAt.comp y (haff y)
      change fderiv ℝ (f ∘ fun w => x + r • w) y = _
      rw [hcomp.fderiv]
      ext v
      simp
    have hg_fd2 : ∀ y : E3,
        fderiv ℝ (fderiv ℝ g) y =
          r • ((fderiv ℝ (fderiv ℝ f) (x + r • y)).comp (r • ContinuousLinearMap.id ℝ E3)) := by
      intro y
      rw [funext hg_fd]
      have hcomp := ((hf2_d (x + r • y)).hasFDerivAt.comp y (haff y)).const_smul r
      exact hcomp.fderiv
    have hg_lap : ∀ y : E3, Δ g y = r ^ 2 * Δ f (x + r • y) := by
      intro y
      rw [laplacian_eq_sum_fderiv_euclidean, laplacian_eq_sum_fderiv_euclidean, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg_fd2 y]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_eq_mul]
      ring
    have hzero := sphere_laplacian_identity hg_cd
    let G1 : S2 → ℝ := fun z => r ^ 2 * Δ f (x + r • z.1)
    let G2 : S2 → ℝ := fun z => r ^ 2 * fderiv ℝ (fderiv ℝ f) (x + r • z.1) z.1 z.1
    let G3 : S2 → ℝ := fun z => (2 * r) * fderiv ℝ f (x + r • z.1) z.1
    have hrew : (fun z : S2 =>
        Δ g z.1 - fderiv ℝ (fderiv ℝ g) z.1 z.1 z.1 - 2 * fderiv ℝ g z.1 z.1) =
        fun z : S2 => (G1 z - G2 z) - G3 z := by
      ext z
      simp only [G1, G2, G3]
      rw [hg_lap z.1, hg_fd2 z.1, hg_fd z.1]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_eq_mul]
      ring
    rw [hrew] at hzero
    have hc_lap : Continuous (Δ f) := by
      have heq : Δ f = fun y => ∑ i : Fin 3,
          fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
        funext (laplacian_eq_sum_fderiv_euclidean f)
      rw [heq]
      exact continuous_finsetSum _ fun i _ =>
        ((hf2_cont.clm_apply (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))).clm_apply
          (continuous_const (y := EuclideanSpace.single i (1 : ℝ))))
    have hi_lap : Integrable (fun z : S2 => Δ f (x + r • z.1)) volume.toSphere :=
      sphericalMean_integrable hc_lap x r
    have hc_ray : Continuous fun z : S2 => x + r • z.1 :=
      (continuous_const (y := x)).add (continuous_subtype_val.const_smul r)
    have hi_d1 : Integrable (fun z : S2 => fderiv ℝ f (x + r • z.1) z.1) volume.toSphere :=
      integrable_of_continuous_S2
        (((hf.continuous_fderiv (by simp)).comp hc_ray).clm_apply continuous_subtype_val)
    have hi_d2 : Integrable
        (fun z : S2 => fderiv ℝ (fderiv ℝ f) (x + r • z.1) z.1 z.1) volume.toSphere :=
      integrable_of_continuous_S2
        (((hf2_cont.comp hc_ray).clm_apply continuous_subtype_val).clm_apply
          continuous_subtype_val)
    have hiG1 : Integrable G1 volume.toSphere := hi_lap.const_mul (r ^ 2)
    have hiG2 : Integrable G2 volume.toSphere := hi_d2.const_mul (r ^ 2)
    have hiG3 : Integrable G3 volume.toSphere := hi_d1.const_mul (2 * r)
    have hiG12 : Integrable (fun z => G1 z - G2 z) volume.toSphere := hiG1.sub hiG2
    rw [MeasureTheory.average_fun_sub hiG12 hiG3,
      MeasureTheory.average_fun_sub hiG1 hiG2] at hzero
    simp only [G1, G2, G3, MeasureTheory.average_const_mul] at hzero
    rw [(hasDerivAt_sphericalMean_r (hf.of_le (by norm_num)) x r).deriv,
      (hasDerivAt_sphericalMean_rr hf x r).deriv]
    let mLap : ℝ := ⨍ z : S2, Δ f (x + r • z.1) ∂volume.toSphere
    let mD1 : ℝ := ⨍ z : S2, fderiv ℝ f (x + r • z.1) z.1 ∂volume.toSphere
    let mD2 : ℝ := ⨍ z : S2, fderiv ℝ (fderiv ℝ f) (x + r • z.1) z.1 z.1 ∂volume.toSphere
    change r ^ 2 * mLap - r ^ 2 * mD2 - 2 * r * mD1 = 0 at hzero
    change mD2 + 2 / r * mD1 = mLap
    have hfactor : r * (r * mLap - r * mD2 - 2 * mD1) = 0 := by linear_combination hzero
    have hlin := (mul_eq_zero.mp hfactor).resolve_left hr_ne
    field_simp [hr_ne]
    linarith [hlin]
  · -- Part 2: Spatial Laplacian commutes with `sphericalMean`
    let σ_inv : ℝ := ((volume : Measure E3).toSphere.real univ)⁻¹
    have hM_eq : (fun y : E3 => sphericalMean f y r) =
        σ_inv • fun y : E3 => ∫ z : S2, f (y + r • z.1) ∂volume.toSphere := by
      ext y
      unfold sphericalMean
      rw [MeasureTheory.average_eq, Pi.smul_apply]
    have hc_prod : Continuous fun q : E3 × S2 => q.1 + r • q.2.1 :=
      continuous_fst.add ((continuous_subtype_val.comp continuous_snd).const_smul r)
    have hF0 : ContinuousOn (fun q : E3 × S2 => f (q.1 + r • q.2.1)) (univ ×ˢ univ) :=
      (hf.continuous.comp hc_prod).continuousOn
    have hF1 : ContinuousOn (fun q : E3 × S2 => fderiv ℝ f (q.1 + r • q.2.1)) (univ ×ˢ univ) :=
      ((hf.continuous_fderiv (by simp)).comp hc_prod).continuousOn
    have hF2 : ContinuousOn
        (fun q : E3 × S2 => fderiv ℝ (fderiv ℝ f) (q.1 + r • q.2.1)) (univ ×ˢ univ) :=
      (hf2_cont.comp hc_prod).continuousOn
    have hd1_y : ∀ y : E3, HasFDerivAt
        (fun w : E3 => ∫ z : S2, f (w + r • z.1) ∂volume.toSphere)
        (∫ z : S2, fderiv ℝ f (y + r • z.1) ∂volume.toSphere) y := by
      intro y
      rw [← hasFDerivWithinAt_univ]
      refine hasFDerivWithinAt_integral_sphere isClosed_univ convex_univ
        (fun w z => f (w + r • z.1)) (fun w z => fderiv ℝ f (w + r • z.1))
        hF0 hF1 (fun z w _ => ?_) (mem_univ y)
      rw [hasFDerivWithinAt_univ]
      have hcomp := (hf_d (w + r • z.1)).hasFDerivAt.comp w
        ((hasFDerivAt_id (𝕜 := ℝ) (E := E3) w).add_const (r • z.1))
      rwa [ContinuousLinearMap.comp_id] at hcomp
    have hd2_x : HasFDerivAt
        (fun w : E3 => ∫ z : S2, fderiv ℝ f (w + r • z.1) ∂volume.toSphere)
        (∫ z : S2, fderiv ℝ (fderiv ℝ f) (x + r • z.1) ∂volume.toSphere) x := by
      rw [← hasFDerivWithinAt_univ]
      refine hasFDerivWithinAt_integral_sphere isClosed_univ convex_univ
        (fun w z => fderiv ℝ f (w + r • z.1))
        (fun w z => fderiv ℝ (fderiv ℝ f) (w + r • z.1))
        hF1 hF2 (fun z w _ => ?_) (mem_univ x)
      rw [hasFDerivWithinAt_univ]
      have hcomp := (hf2_d (w + r • z.1)).hasFDerivAt.comp w
        ((hasFDerivAt_id (𝕜 := ℝ) (E := E3) w).add_const (r • z.1))
      rwa [ContinuousLinearMap.comp_id] at hcomp
    have hfd1_eq : fderiv ℝ (fun y : E3 => sphericalMean f y r) =
        σ_inv • fun y : E3 => ∫ z : S2, fderiv ℝ f (y + r • z.1) ∂volume.toSphere := by
      ext y v
      rw [hM_eq, (((hd1_y y).const_smul σ_inv).fderiv)]
      rfl
    have hfd2_eq : fderiv ℝ (fderiv ℝ (fun y : E3 => sphericalMean f y r)) x =
        σ_inv • ∫ z : S2, fderiv ℝ (fderiv ℝ f) (x + r • z.1) ∂volume.toSphere := by
      rw [hfd1_eq, (hd2_x.const_smul σ_inv).fderiv]
    have hc_ray : Continuous fun z : S2 => x + r • z.1 :=
      (continuous_const (y := x)).add (continuous_subtype_val.const_smul r)
    have hi_B : Integrable
        (fun z : S2 => fderiv ℝ (fderiv ℝ f) (x + r • z.1)) volume.toSphere :=
      integrable_of_continuous_S2 (hf2_cont.comp hc_ray)
    have hi_Be : ∀ i : Fin 3, Integrable
        (fun z : S2 => fderiv ℝ (fderiv ℝ f) (x + r • z.1) (EuclideanSpace.single i 1))
        volume.toSphere :=
      fun i => integrable_of_continuous_S2
        ((hf2_cont.comp hc_ray).clm_apply
          (continuous_const (y := EuclideanSpace.single i (1 : ℝ))))
    have hi_Bee : ∀ i : Fin 3, Integrable
        (fun z : S2 =>
          fderiv ℝ (fderiv ℝ f) (x + r • z.1)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
        volume.toSphere :=
      fun i => integrable_of_continuous_S2
        (((hf2_cont.comp hc_ray).clm_apply
            (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))).clm_apply
          (continuous_const (y := EuclideanSpace.single i (1 : ℝ))))
    rw [laplacian_eq_sum_fderiv_euclidean, hfd2_eq]
    unfold sphericalMean
    rw [MeasureTheory.average_eq]
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum, σ_inv]
    congr 1
    have hsum_int :
        ∑ i : Fin 3,
          (∫ z : S2, fderiv ℝ (fderiv ℝ f) (x + r • z.1) ∂volume.toSphere)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        ∑ i : Fin 3,
          ∫ z : S2,
            fderiv ℝ (fderiv ℝ f) (x + r • z.1)
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) ∂volume.toSphere := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.integral_apply hi_B (EuclideanSpace.single i 1),
        ContinuousLinearMap.integral_apply (hi_Be i) (EuclideanSpace.single i 1)]
    rw [hsum_int, ← integral_finsetSum Finset.univ fun i _ => hi_Bee i]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact (laplacian_eq_sum_fderiv_euclidean f (x + r • z.1)).symm

/-! ### Euler–Poisson–Darboux regularity and PDE for wave solutions (Evans §2.4.1, Lemma 1) -/

/-- **Regularity of space-time spherical means** (L. C. Evans, *Partial Differential Equations*,
2nd ed., §2.4.1, Lemma 1, printed p. 70, in dimension `n = 3`). If `u ∈ C^m(ℝ³ × [0, ∞))`, then
for every `x ∈ ℝ³` the spherical mean `(r, t) ↦ sphericalMean (fun y => u y t) x r` belongs to
`C^m([0, ∞) × [0, ∞))`. -/
theorem sphericalMean_contDiffOn {m : ℕ} {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => u p.1 p.2) (univ ×ˢ Ici 0))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun p : ℝ × ℝ => sphericalMean (fun y => u y p.2) x p.1) (Ici 0 ×ˢ Ici 0) := by
  let S : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
  have hSc : IsClosed S := isClosed_Ici.prod isClosed_Ici
  have hSconv : Convex ℝ S := (convex_Ici 0).prod (convex_Ici 0)
  have hSud : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)
  let ψ : (ℝ × ℝ) × E3 → E3 × ℝ := fun q => (x + q.1.1 • q.2, q.1.2)
  have hψ : ContDiff ℝ (m : WithTop ℕ∞) ψ :=
    ((contDiff_const (c := x)).add ((contDiff_fst.comp contDiff_fst).smul contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_fst)
  have hW : ContDiffOn ℝ (m : WithTop ℕ∞) (fun q : (ℝ × ℝ) × E3 => u (x + q.1.1 • q.2) q.1.2)
      (S ×ˢ univ) :=
    hu.comp hψ.contDiffOn (fun q hq => (⟨trivial, hq.1.2⟩ : ψ q ∈ univ ×ˢ Ici 0))
  have hint := contDiffOn_integral_sphere hSc hSconv hSud m hW
  have heq : (fun p : ℝ × ℝ => sphericalMean (fun y => u y p.2) x p.1) =
      fun p : ℝ × ℝ => ((volume : Measure E3).toSphere.real univ)⁻¹ *
        ∫ z : S2, u (x + p.1 • z.1) p.2 ∂volume.toSphere := by
    ext p
    unfold sphericalMean
    rw [MeasureTheory.average_eq, smul_eq_mul]
  rw [heq]
  exact (contDiffOn_const (c := ((volume : Measure E3).toSphere.real univ)⁻¹)).mul hint

/-- **Euler–Poisson–Darboux equation for spherical means in `ℝ³`**
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1, Lemma 1, printed p. 70, specialized
to `n = 3`). Let `m ≥ 2` and let `u ∈ C^m(ℝ³ × [0, ∞))` solve the wave initial-value problem
`u_{tt} - Δ u = 0` on `ℝ³ × (0, ∞)` with `u(·, 0) = g` and right-hand initial velocity
`u_t(·, 0) = h`. Then for each `x ∈ ℝ³`, setting `U(r, t) = sphericalMean (fun y => u y t) x r`,
`G(r) = sphericalMean g x r`, and `H(r) = sphericalMean h x r`:
1. `U ∈ C^m([0, ∞) × [0, ∞))`;
2. `U_{tt}(r, t) - U_{rr}(r, t) - (2 / r) * U_r(r, t) = 0` for all `r > 0` and `t > 0`;
3. `U(r, 0) = G(r)` and `U_t(r, 0) = H(r)` (as a one-sided derivative on `[0, ∞)`) for all `r > 0`.

Comparison with the source: Evans writes Lemma 1 in `n ≥ 2` dimensions with `(n - 1) / r`; here
`n = 3` gives `2 / r`. At `t = 0`, `u_t` and `U_t` are expressed via `derivWithin ... (Ici 0) 0`
(with `HasDerivWithinAt`) so they depend only on `t ≥ 0` and are never vacuous. -/
theorem euler_poisson_darboux {m : ℕ} (hm : 2 ≤ m)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {g h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => u p.1 p.2) (univ ×ˢ Ici 0))
    (hpde : ∀ y : EuclideanSpace ℝ (Fin 3), ∀ t : ℝ, 0 < t →
      deriv (fun s => deriv (fun τ => u y τ) s) t - Δ (fun z => u z t) y = 0)
    (hu0 : ∀ y : EuclideanSpace ℝ (Fin 3), u y 0 = g y)
    (hut0 : ∀ y : EuclideanSpace ℝ (Fin 3), derivWithin (fun t => u y t) (Ici 0) 0 = h y)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ (m : WithTop ℕ∞)
        (fun p : ℝ × ℝ => sphericalMean (fun y => u y p.2) x p.1) (Ici 0 ×ˢ Ici 0) ∧
      (∀ r t : ℝ, 0 < r → 0 < t →
        deriv (fun s => deriv (fun τ => sphericalMean (fun y => u y τ) x r) s) t -
          deriv (fun s => deriv (fun ρ => sphericalMean (fun y => u y t) x ρ) s) r -
          (2 / r) * deriv (fun ρ => sphericalMean (fun y => u y t) x ρ) r = 0) ∧
      (∀ r : ℝ, 0 < r →
        sphericalMean (fun y => u y 0) x r = sphericalMean g x r ∧
          HasDerivWithinAt (fun t => sphericalMean (fun y => u y t) x r)
            (sphericalMean h x r) (Ici 0) 0 ∧
          derivWithin (fun t => sphericalMean (fun y => u y t) x r) (Ici 0) 0 =
            sphericalMean h x r) := by
  have hu2 : ContDiffOn ℝ 2 (fun p : E3 × ℝ => u p.1 p.2) (univ ×ˢ Ici 0) :=
    hu.of_le (by exact mod_cast hm)
  have hSud_u : UniqueDiffOn ℝ ((univ : Set E3) ×ˢ Ici (0 : ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  let ut_within : E3 → ℝ → ℝ := fun y t =>
    fderivWithin ℝ (fun p : E3 × ℝ => u p.1 p.2) (univ ×ˢ Ici 0) (y, t) (0, 1)
  have hut_cd1 : ContDiffOn ℝ 1 (fun p : E3 × ℝ => ut_within p.1 p.2) (univ ×ˢ Ici 0) :=
    (hu2.fderivWithin hSud_u (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const (c := ((0 : E3), (1 : ℝ))))
  have hu_diff : DifferentiableOn ℝ (fun p : E3 × ℝ => u p.1 p.2) (univ ×ˢ Ici 0) :=
    hu2.differentiableOn (by norm_num)
  have hut_has : ∀ y : E3, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ => u y τ) (ut_within y t) (Ici 0) t := by
    intro y t ht
    have h1 := (hu_diff (y, t) ⟨trivial, ht⟩).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun τ : ℝ => (y, τ)) (0, 1) (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) y).prodMk (hasDerivWithinAt_id t (Ici 0))
    exact h1.comp_hasDerivWithinAt t h2 fun τ hτ => ⟨trivial, hτ⟩
  let utt_within : E3 → ℝ → ℝ := fun y t =>
    fderivWithin ℝ (fun p : E3 × ℝ => ut_within p.1 p.2) (univ ×ˢ Ici 0) (y, t) (0, 1)
  have hutt_cont : ContinuousOn (fun p : E3 × ℝ => utt_within p.1 p.2) (univ ×ˢ Ici 0) :=
    (hut_cd1.continuousOn_fderivWithin hSud_u le_rfl).clm_apply
      (continuousOn_const (c := ((0 : E3), (1 : ℝ))))
  have hut_diff : DifferentiableOn ℝ (fun p : E3 × ℝ => ut_within p.1 p.2) (univ ×ˢ Ici 0) :=
    hut_cd1.differentiableOn (by norm_num)
  have hutt_has : ∀ y : E3, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ => ut_within y τ) (utt_within y t) (Ici 0) t := by
    intro y t ht
    have h1 := (hut_diff (y, t) ⟨trivial, ht⟩).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun τ : ℝ => (y, τ)) (0, 1) (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) y).prodMk (hasDerivWithinAt_id t (Ici 0))
    exact h1.comp_hasDerivWithinAt t h2 fun τ hτ => ⟨trivial, hτ⟩
  have hmap_cont : ∀ r : ℝ, Continuous fun q : ℝ × S2 => (x + r • q.2.1, q.1) := fun r =>
    ((continuous_const (y := x)).add
      ((continuous_subtype_val.comp continuous_snd).const_smul r)).prodMk continuous_fst
  have hF0_cont : ∀ r : ℝ,
      ContinuousOn (fun q : ℝ × S2 => u (x + r • q.2.1) q.1) (Ici 0 ×ˢ univ) := fun r =>
    hu2.continuousOn.comp (hmap_cont r).continuousOn
      fun q (hq : q ∈ Ici 0 ×ˢ univ) => (⟨trivial, hq.1⟩ : (x + r • q.2.1, q.1) ∈ univ ×ˢ Ici 0)
  have hF1_cont : ∀ r : ℝ,
      ContinuousOn (fun q : ℝ × S2 => ut_within (x + r • q.2.1) q.1) (Ici 0 ×ˢ univ) := fun r =>
    hut_cd1.continuousOn.comp (hmap_cont r).continuousOn
      fun q (hq : q ∈ Ici 0 ×ˢ univ) => (⟨trivial, hq.1⟩ : (x + r • q.2.1, q.1) ∈ univ ×ˢ Ici 0)
  refine ⟨sphericalMean_contDiffOn hu x, ?_, ?_⟩
  · -- Part 2: Euler–Poisson–Darboux PDE on `(0, ∞) × (0, ∞)`
    intro r t hr ht
    have ht_slice_cd : ContDiff ℝ 2 (fun y : E3 => u y t) := by
      rw [← contDiffOn_univ]
      exact hu2.comp (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn
        fun y _ => (⟨trivial, ht.le⟩ : (y, t) ∈ univ ×ˢ Ici 0)
    have hdarboux := (sphericalMean_laplacian ht_slice_cd x hr).1
    have hF2_cont : ContinuousOn (fun q : ℝ × S2 => utt_within (x + r • q.2.1) q.1)
        (Ici 0 ×ˢ univ) :=
      hutt_cont.comp (hmap_cont r).continuousOn
        fun q (hq : q ∈ Ici 0 ×ˢ univ) => (⟨trivial, hq.1⟩ : (x + r • q.2.1, q.1) ∈ univ ×ˢ Ici 0)
    have hdU_1 : ∀ s : ℝ, 0 < s →
        deriv (fun τ => sphericalMean (fun y => u y τ) x r) s =
          ⨍ z : S2, ut_within (x + r • z.1) s ∂volume.toSphere := by
      intro s hs
      have hdw := hasDerivWithinAt_average_sphere isClosed_Ici (convex_Ici 0)
        (fun τ z => u (x + r • z.1) τ) (fun τ z => ut_within (x + r • z.1) τ)
        (hF0_cont r) (hF1_cont r) (fun z τ hτ => hut_has (x + r • z.1) τ hτ) hs.le
      exact (hdw.hasDerivAt (Ici_mem_nhds hs)).deriv
    have hdU_2 :
        deriv (fun s => deriv (fun τ => sphericalMean (fun y => u y τ) x r) s) t =
          ⨍ z : S2, utt_within (x + r • z.1) t ∂volume.toSphere := by
      have hev : (fun s => deriv (fun τ => sphericalMean (fun y => u y τ) x r) s) =ᶠ[𝓝 t]
          fun s => ⨍ z : S2, ut_within (x + r • z.1) s ∂volume.toSphere :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs => hdU_1 s hs
      rw [Filter.EventuallyEq.deriv_eq hev]
      have hdw := hasDerivWithinAt_average_sphere isClosed_Ici (convex_Ici 0)
        (fun τ z => ut_within (x + r • z.1) τ) (fun τ z => utt_within (x + r • z.1) τ)
        (hF1_cont r) hF2_cont (fun z τ hτ => hutt_has (x + r • z.1) τ hτ) ht.le
      exact (hdw.hasDerivAt (Ici_mem_nhds ht)).deriv
    have hutt_eq_lap : ∀ z : S2, utt_within (x + r • z.1) t = Δ (fun y => u y t) (x + r • z.1) := by
      intro z
      let y := x + r • z.1
      have hev1 : (fun s => deriv (fun τ => u y τ) s) =ᶠ[𝓝 t] fun s => ut_within y s := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
        exact ((hut_has y s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv
      have h2_eq : deriv (fun s => deriv (fun τ => u y τ) s) t = utt_within y t := by
        rw [Filter.EventuallyEq.deriv_eq hev1]
        exact ((hutt_has y t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv
      linarith [hpde y t ht, h2_eq]
    rw [hdU_2]
    have havg_eq : (⨍ z : S2, utt_within (x + r • z.1) t ∂volume.toSphere) =
        sphericalMean (Δ (fun y => u y t)) x r := by
      unfold sphericalMean
      congr 1; ext z
      exact hutt_eq_lap z
    linarith [havg_eq, hdarboux]
  · -- Part 3: Initial conditions at `t = 0`
    intro r _
    have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr (le_refl (0 : ℝ))
    have hinit_u : sphericalMean (fun y => u y 0) x r = sphericalMean g x r := by
      unfold sphericalMean
      congr 1; ext z
      exact hu0 (x + r • z.1)
    have hdw0 := hasDerivWithinAt_average_sphere isClosed_Ici (convex_Ici 0)
      (fun τ z => u (x + r • z.1) τ) (fun τ z => ut_within (x + r • z.1) τ)
      (hF0_cont r) (hF1_cont r) (fun z τ hτ => hut_has (x + r • z.1) τ hτ) h0_mem
    have hut0_eq :
        (⨍ z : S2, ut_within (x + r • z.1) 0 ∂volume.toSphere) = sphericalMean h x r := by
      unfold sphericalMean
      congr 1; ext z
      have hd_pt := (hut_has (x + r • z.1) 0 h0_mem).derivWithin
        (uniqueDiffOn_Ici 0 0 h0_mem)
      rw [← hd_pt, hut0 (x + r • z.1)]
    rw [hut0_eq] at hdw0
    exact ⟨hinit_u, hdw0, hdw0.derivWithin (uniqueDiffOn_Ici 0 0 h0_mem)⟩

end PDEBase.Hyperbolic
