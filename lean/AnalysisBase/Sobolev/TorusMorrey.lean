/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.MorreyC1
import AnalysisBase.Sobolev.TorusDensity

/-!
# Morrey's estimate for smooth periodic functions

For finite `p > d`, the supremum on the torus is bounded by the periodic Sobolev graph
norm. A smooth cut-off equal to one on the unit cell gives a function on Euclidean space
to which `morrey_inequality_c1` applies. A finite cover by translates of the cell controls
the two Euclidean norms in that estimate. This is the smooth periodic form of Brezis,
Theorem 9.12.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function Finset Topology
open scoped ENNReal NNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

noncomputable section

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

-- The cell geometry and coordinate derivative bounds are copied from TorusSobolevEmbedding.
private lemma norm_le_add_one_of_mem_euclideanCell {d : ℕ} {x : E d} (hx : x ∈ euclideanCell d) :
    ‖x‖ ≤ (d : ℝ) + 1 := by
  have hsup : ‖WithLp.ofLp x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_of_pos (hx i).1]
    exact (hx i).2
  have hmom := (momentum_norm_bounds x).2
  have hsqrt : Real.sqrt d ≤ (d : ℝ) + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  calc ‖x‖ ≤ Real.sqrt d * ‖WithLp.ofLp x‖ := hmom
    _ ≤ Real.sqrt d * 1 := mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _)
    _ ≤ (d : ℝ) + 1 := by linarith

private lemma norm_fderiv_le_sum_partialDeriv {d : ℕ} (φ : SmoothPeriodic d) (x : E d) :
    ‖fderiv ℝ φ x‖ ≤ ∑ i : Fin d, ‖partialDeriv i φ x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  have hv_eq : v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
    ext j
    simp [Pi.single_apply]
  have happly : fderiv ℝ φ x v = ∑ i : Fin d, v i * partialDeriv i φ x := by
    conv_lhs => rw [hv_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [happly]
  calc ‖∑ i : Fin d, v i * partialDeriv i φ x‖
      ≤ ∑ i : Fin d, ‖v i * partialDeriv i φ x‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, ‖v i‖ * ‖partialDeriv i φ x‖ := by
        refine Finset.sum_congr rfl fun i _ => norm_mul _ _
    _ ≤ ∑ i : Fin d, ‖v‖ * ‖partialDeriv i φ x‖ := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = (∑ i : Fin d, ‖partialDeriv i φ x‖) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]

/-- Embed an integer lattice translation in Euclidean space. -/
private def latVec {d : ℕ} (k : Fin d → ℤ) : E d :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

/-- The half-open cell used to select a translate by coordinate floors. -/
private def cellIcoSet (d : ℕ) : Set (E d) :=
  {x | ∀ i : Fin d, x i ∈ Ico (0 : ℝ) 1}

private lemma measurableSet_cellIcoSet (d : ℕ) : MeasurableSet (cellIcoSet d) :=
  (MeasurableSet.univ_pi' fun _ : Fin d => measurableSet_Ico).preimage
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

/-- Integer translates of the half-open cell covering the ball of radius `d + 2`. -/
private def coverIndices (d : ℕ) : Finset (Fin d → ℤ) :=
  let N : ℤ := (d : ℤ) + 2
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-N - 1) N

/-- On the cutoff ball, a periodic majorant controls an `Lᵖ` norm by its norm on one cell
times the number of translates. The same cover works for scalar and operator-valued functions. -/
private lemma eLpNorm_le_card_mul_of_cover {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {V : Type*} [NormedAddCommGroup V] {f : E d → V} (hf : AEStronglyMeasurable f volume)
    (hsupp : tsupport f ⊆ closedBall (0 : E d) ((d : ℝ) + 2))
    {G : E d → ℝ} (hG_cont : Continuous G) (hG_nonneg : ∀ x, 0 ≤ G x)
    (hG_per : ∀ (k : Fin d → ℤ) (x : E d), G (x + latVec k) = G x)
    (hfg : ∀ x, ‖f x‖ ≤ G x) :
    eLpNorm f p volume ≤
      ((coverIndices d).card : ℝ≥0∞) * eLpNorm G p (volume.restrict (euclideanCell d)) := by
  classical
  let F := coverIndices d
  let S (k : Fin d → ℤ) : Set (E d) := (fun x : E d => x - latVec k) ⁻¹' cellIcoSet d
  have hS (k : Fin d → ℤ) : MeasurableSet (S k) :=
    (measurableSet_cellIcoSet d).preimage (measurable_id.sub measurable_const)
  have hpointwise (x : E d) : ‖f x‖ ≤ ∑ k ∈ F, (S k).indicator G x := by
    have hind (k : Fin d → ℤ) : 0 ≤ (S k).indicator G x :=
      Set.indicator_nonneg (fun y _ => hG_nonneg y) x
    by_cases hx_ball : x ∈ closedBall (0 : E d) ((d : ℝ) + 2)
    · have hnorm_x : ‖x‖ ≤ (d : ℝ) + 2 := by simpa [mem_closedBall_zero_iff] using hx_ball
      let N : ℤ := (d : ℤ) + 2
      let k₀ : Fin d → ℤ := fun i => ⌊x i⌋
      have hk₀ : k₀ ∈ F := by
        change k₀ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-N - 1) N)
        simp only [Fintype.mem_piFinset, Finset.mem_Icc, k₀]
        intro i
        have hxi : |x i| ≤ (N : ℝ) := by
          have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (by simpa [N] using hnorm_x)
        obtain ⟨hlo, hhi⟩ := abs_le.mp hxi
        constructor
        · have hlt : -(N : ℝ) < (⌊x i⌋ : ℝ) + 1 := hlo.trans_lt (Int.lt_floor_add_one (x i))
          have hlt_int : -N < ⌊x i⌋ + 1 := by exact_mod_cast hlt
          omega
        · exact Int.floor_le_iff.mpr (by linarith)
      have hx : x ∈ S k₀ := by
        intro i
        change x i - (⌊x i⌋ : ℝ) ∈ Ico (0 : ℝ) 1
        exact ⟨sub_nonneg.mpr (Int.floor_le (x i)),
          sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))⟩
      calc ‖f x‖ ≤ G x := hfg x
        _ = (S k₀).indicator G x := (Set.indicator_of_mem hx G).symm
        _ ≤ ∑ k ∈ F, (S k).indicator G x := Finset.single_le_sum (fun k _ => hind k) hk₀
    · have hzero : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx_ball (hsupp h)
      rw [hzero, norm_zero]
      exact Finset.sum_nonneg fun k _ => hind k
  have hterm (k : Fin d → ℤ) :
      eLpNorm ((S k).indicator G) p volume = eLpNorm G p (volume.restrict (euclideanCell d)) := by
    have hmp := measurePreserving_add_right (volume : Measure (E d)) (latVec k)
    rw [← eLpNorm_comp_measurePreserving (hG_cont.aestronglyMeasurable.indicator (hS k)) hmp]
    have hcomp : ((S k).indicator G ∘ fun z : E d => z + latVec k) =
        (cellIcoSet d).indicator G := by
      ext z
      change (S k).indicator G (z + latVec k) = (cellIcoSet d).indicator G z
      have hiff : z + latVec k ∈ S k ↔ z ∈ cellIcoSet d := by simp [S]
      by_cases hz : z ∈ cellIcoSet d
      · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz, hG_per k z]
      · have hz' : z + latVec k ∉ S k := mt hiff.mp hz
        simp [Set.indicator, hz, hz']
    rw [hcomp, eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_cellIcoSet d).nullMeasurableSet,
      cellIcoSet, cellIco_eq_Ioc d]
  calc eLpNorm f p volume
      ≤ eLpNorm (∑ k ∈ F, (S k).indicator G) p volume := by
        refine eLpNorm_mono_real hf fun x => ?_
        rw [Finset.sum_apply]
        exact hpointwise x
    _ ≤ ∑ k ∈ F, eLpNorm ((S k).indicator G) p volume := eLpNorm_sum_le hp
    _ = ∑ _k ∈ F, eLpNorm G p (volume.restrict (euclideanCell d)) :=
        Finset.sum_congr rfl fun k _ => hterm k
    _ = (F.card : ℝ≥0∞) * eLpNorm G p (volume.restrict (euclideanCell d)) := by
        simp [nsmul_eq_mul]

/-- The `Lᵖ` norm on one cell of the scalar majorant is bounded by the Sobolev graph norm. -/
private lemma eLpNorm_cell_majorant_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : SmoothPeriodic d) {K : ℝ} (hK : 0 ≤ K) :
    eLpNorm (fun x : E d => K * (‖φ x‖ + ∑ i : Fin d, ‖partialDeriv i φ x‖))
        p (volume.restrict (euclideanCell d)) ≤
      ENNReal.ofReal (K * (1 + (d : ℝ))) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
  let G_torus : UnitAddTorus (Fin d) → ℝ :=
    fun y => K * (‖φ.toTorus y‖ + ∑ i : Fin d, ‖φ.derivToTorus i y‖)
  have hlift : (fun x : E d => K * (‖φ x‖ + ∑ i : Fin d, ‖partialDeriv i φ x‖)) =
      G_torus ∘ torusQuotient d := by
    funext x
    simp only [G_torus, Function.comp_apply, φ.toTorus_lift, φ.derivToTorus_lift]
  rw [hlift, quotient_eLpNorm d G_torus p]
  have hsmul : eLpNorm G_torus p (torusMeasure d) ≤
      ENNReal.ofReal K *
        eLpNorm (fun y => ‖φ.toTorus y‖ + ∑ i : Fin d, ‖φ.derivToTorus i y‖)
          p (torusMeasure d) := by
    simpa [G_torus, Pi.smul_def, smul_eq_mul, ENNReal.ofReal_eq_coe_nnreal hK,
      Real.enorm_eq_ofReal hK] using
      (eLpNorm_const_smul_le (c := K)
        (f := fun y => ‖φ.toTorus y‖ + ∑ i : Fin d, ‖φ.derivToTorus i y‖) :
        eLpNorm _ p (torusMeasure d) ≤ _)
  have hadd :
      eLpNorm (fun y => ‖φ.toTorus y‖ + ∑ i : Fin d, ‖φ.derivToTorus i y‖)
        p (torusMeasure d) ≤
        eLpNorm (fun y => ‖φ.toTorus y‖) p (torusMeasure d) +
          ∑ i : Fin d, eLpNorm (fun y => ‖φ.derivToTorus i y‖) p (torusMeasure d) := by
    refine (eLpNorm_add_le (Fact.out : 1 ≤ p)).trans (add_le_add le_rfl ?_)
    rw [← Finset.sum_fn]
    exact eLpNorm_sum_le (Fact.out : 1 ≤ p)
  have hval_le : eLpNorm (fun y => ‖φ.toTorus y‖) p (torusMeasure d) ≤
      ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
    rw [eLpNorm_norm, ← eLpNorm_congr_ae (Torus.value_ofSmooth p φ)]
    · have h := ENNReal.ofReal_le_ofReal (Torus.norm_value_le (Torus.ofSmooth p φ))
      rwa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top] at h
    · exact φ.toTorus_memLp_top.aestronglyMeasurable
  have hgrad_le (i : Fin d) : eLpNorm (fun y => ‖φ.derivToTorus i y‖) p (torusMeasure d) ≤
      ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
    rw [eLpNorm_norm, ← eLpNorm_congr_ae (Torus.gradient_ofSmooth p φ i)]
    · have h := ENNReal.ofReal_le_ofReal (Torus.norm_gradient_le (Torus.ofSmooth p φ) i)
      rwa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top] at h
    · exact (φ.derivToTorus_memLp_top i).aestronglyMeasurable
  have htot :
      eLpNorm (fun y => ‖φ.toTorus y‖) p (torusMeasure d) +
          ∑ i : Fin d, eLpNorm (fun y => ‖φ.derivToTorus i y‖) p (torusMeasure d) ≤
        ENNReal.ofReal (1 + (d : ℝ)) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
    calc eLpNorm (fun y => ‖φ.toTorus y‖) p (torusMeasure d) +
            ∑ i : Fin d, eLpNorm (fun y => ‖φ.derivToTorus i y‖) p (torusMeasure d)
        ≤ ENNReal.ofReal ‖Torus.ofSmooth p φ‖ +
            ∑ _i : Fin d, ENNReal.ofReal ‖Torus.ofSmooth p φ‖ :=
          add_le_add hval_le (Finset.sum_le_sum fun i _ => hgrad_le i)
      _ = (1 + (d : ℝ≥0∞)) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, add_mul, one_mul]
      _ = ENNReal.ofReal (1 + (d : ℝ)) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
          rw [ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg d), ENNReal.ofReal_one,
            ENNReal.ofReal_natCast]
  calc eLpNorm G_torus p (torusMeasure d)
      ≤ ENNReal.ofReal K *
          (ENNReal.ofReal (1 + (d : ℝ)) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖) :=
        hsmul.trans (mul_le_mul le_rfl (hadd.trans htot) zero_le zero_le)
    _ = ENNReal.ofReal (K * (1 + (d : ℝ))) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hK]

/-- When `d < p < ∞`, the `L^∞` norm of every smooth periodic function is bounded by a
constant depending only on `d` and `p` times its periodic `W^{1,p}` norm. -/
theorem torus_morrey_smooth {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hdp : (d : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : SmoothPeriodic d,
      eLpNorm φ.toTorus ⊤ (torusMeasure d) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
  obtain ⟨C₀, hC₀, hMorrey⟩ := morrey_inequality_c1 hdp hp_top
  let b : ContDiffBump (0 : E d) :=
    { rIn := (d : ℝ) + 1
      rOut := (d : ℝ) + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hb : ContDiff ℝ 1 (b : E d → ℝ) := b.contDiff
  obtain ⟨M, hM⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv one_ne_zero)
  let K : ℝ := max 1 M
  have hK_one : 1 ≤ K := le_max_left _ _
  have hK : 0 < K := zero_lt_one.trans_le hK_one
  have hb_le (x : E d) : ‖b x‖ ≤ K := by
    rw [Real.norm_of_nonneg b.nonneg]
    exact b.le_one.trans hK_one
  have hDb_le (x : E d) : ‖fderiv ℝ (b : E d → ℝ) x‖ ≤ K := (hM x).trans (le_max_right _ _)
  let A : ℝ := ((coverIndices d).card : ℝ) * (K * (1 + (d : ℝ))) + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨C₀ * (A + A), mul_pos hC₀ (add_pos hA hA), fun φ => ?_⟩
  have hφ : ContDiff ℝ 1 φ := φ.smooth.of_le (by simp)
  let ψ : E d → ℝ := fun x => b x * φ x
  have hψ : ContDiff ℝ 1 ψ := hb.mul hφ
  have hsupp : tsupport ψ ⊆ closedBall (0 : E d) ((d : ℝ) + 2) := by
    refine (tsupport_mul_subset_left (f := (b : E d → ℝ)) (g := (φ : E d → ℝ))).trans ?_
    rw [tsupport, b.support_eq]
    exact closure_ball_subset_closedBall
  have hlhs : eLpNorm φ.toTorus ⊤ (torusMeasure d) ≤ ⨆ x : E d, ‖ψ x‖ₑ := by
    rw [eLpNorm_exponent_top φ.toTorus_memLp_top.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall fun y => ?_)
    let x := torusSection d y
    have hb_one : b x = 1 := by
      apply b.one_of_mem_closedBall
      simpa [dist_zero_right] using norm_le_add_one_of_mem_euclideanCell (torusSection_mem_cell d y)
    calc ‖φ.toTorus y‖ₑ = ‖ψ x‖ₑ := by
          change ‖φ x‖ₑ = ‖b x * φ x‖ₑ
          rw [hb_one, one_mul]
      _ ≤ ⨆ z : E d, ‖ψ z‖ₑ := le_iSup (fun z : E d => ‖ψ z‖ₑ) x
  -- Periodic majorants for the cutoff and its derivative.
  let H : E d → ℝ := fun x => K * ‖φ x‖
  let G : E d → ℝ := fun x => K * (‖φ x‖ + ∑ i : Fin d, ‖partialDeriv i φ x‖)
  have hH_cont : Continuous H := continuous_const.mul φ.smooth.continuous.norm
  have hG_cont : Continuous G :=
    continuous_const.mul (φ.smooth.continuous.norm.add
      (continuous_finsetSum _ fun i _ => (φ.continuous_partialDeriv i).norm))
  have hH_nonneg (x : E d) : 0 ≤ H x := mul_nonneg hK.le (norm_nonneg _)
  have hG_nonneg (x : E d) : 0 ≤ G x :=
    mul_nonneg hK.le (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hH_per (k : Fin d → ℤ) (x : E d) : H (x + latVec k) = H x := by
    simp only [H, latVec, φ.periodic k x]
  have hG_per (k : Fin d → ℤ) (x : E d) : G (x + latVec k) = G x := by
    simp only [G, latVec, φ.periodic k x, φ.periodic.partialDeriv _ k x]
  have hval (x : E d) : ‖ψ x‖ ≤ H x := by
    change ‖b x * φ x‖ ≤ K * ‖φ x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb_le x) (norm_nonneg _)
  have hder (x : E d) : ‖fderiv ℝ ψ x‖ ≤ G x := by
    have hprod : fderiv ℝ ψ x = b x • fderiv ℝ φ x + φ x • fderiv ℝ (b : E d → ℝ) x :=
      fderiv_fun_mul (hb.differentiable one_ne_zero x) (hφ.differentiable one_ne_zero x)
    calc ‖fderiv ℝ ψ x‖
        ≤ ‖b x • fderiv ℝ φ x‖ + ‖φ x • fderiv ℝ (b : E d → ℝ) x‖ := by
          rw [hprod]
          exact norm_add_le _ _
      _ = ‖b x‖ * ‖fderiv ℝ φ x‖ + ‖φ x‖ * ‖fderiv ℝ (b : E d → ℝ) x‖ := by
          rw [norm_smul, norm_smul]
      _ ≤ K * (∑ i : Fin d, ‖partialDeriv i φ x‖) + ‖φ x‖ * K :=
          add_le_add (mul_le_mul (hb_le x) (norm_fderiv_le_sum_partialDeriv φ x)
            (norm_nonneg _) hK.le) (mul_le_mul_of_nonneg_left (hDb_le x) (norm_nonneg _))
      _ = G x := by dsimp only [G]; ring
  have hval_lp := eLpNorm_le_card_mul_of_cover (Fact.out : 1 ≤ p)
    hψ.continuous.aestronglyMeasurable hsupp hH_cont hH_nonneg hH_per hval
  have hder_lp := eLpNorm_le_card_mul_of_cover (Fact.out : 1 ≤ p)
    (hψ.continuous_fderiv one_ne_zero).aestronglyMeasurable
    ((tsupport_fderiv_subset ℝ).trans hsupp) hG_cont hG_nonneg hG_per hder
  have hHG : eLpNorm H p (volume.restrict (euclideanCell d)) ≤
      eLpNorm G p (volume.restrict (euclideanCell d)) := by
    refine eLpNorm_mono_real hH_cont.aestronglyMeasurable fun x => ?_
    rw [Real.norm_of_nonneg (hH_nonneg x)]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hK.le
  have hcell : eLpNorm G p (volume.restrict (euclideanCell d)) ≤
      ENNReal.ofReal (K * (1 + (d : ℝ))) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ :=
    eLpNorm_cell_majorant_le φ hK.le
  have hcoeff : ((coverIndices d).card : ℝ≥0∞) * ENNReal.ofReal (K * (1 + (d : ℝ))) ≤
      ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  have hbound : ((coverIndices d).card : ℝ≥0∞) * eLpNorm G p (volume.restrict (euclideanCell d)) ≤
      ENNReal.ofReal A * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ :=
    (mul_le_mul' le_rfl hcell).trans ((mul_assoc _ _ _).symm.le.trans (mul_le_mul' hcoeff le_rfl))
  have hv := hval_lp.trans ((mul_le_mul' le_rfl hHG).trans hbound)
  have hd := hder_lp.trans hbound
  calc eLpNorm φ.toTorus ⊤ (torusMeasure d)
      ≤ ⨆ x : E d, ‖ψ x‖ₑ := hlhs
    _ ≤ ENNReal.ofReal C₀ * (eLpNorm ψ p volume + eLpNorm (fderiv ℝ ψ) p volume) := (hMorrey hψ).2
    _ ≤ ENNReal.ofReal C₀ *
        (ENNReal.ofReal A * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ +
          ENNReal.ofReal A * ENNReal.ofReal ‖Torus.ofSmooth p φ‖) :=
        mul_le_mul' le_rfl (add_le_add hv hd)
    _ = ENNReal.ofReal (C₀ * (A + A)) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
        rw [← add_mul, ← mul_assoc, ENNReal.ofReal_mul hC₀.le, ENNReal.ofReal_add hA.le hA.le]

end

end AnalysisBase.Sobolev
