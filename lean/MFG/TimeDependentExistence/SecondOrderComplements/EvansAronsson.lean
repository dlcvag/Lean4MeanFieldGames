/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.TimeDependentExistence.FirstOrderEnergy
import MFG.TimeDependentExistence.FirstOrderComplements
import MFG.TimeDependentExistence.SecondOrderEnergy
import PDEBase.FokkerPlanck.ClassicalBasics
import AnalysisBase.Sobolev.TorusSobolevEmbedding
import AnalysisBase.Domains.TorusCellCalculus
import MFG.TimeDependentExistence.SecondOrderComplements.DivFluxBound

/-!
# The Evans–Aronsson Lipschitz bound

Second part of `MFG.TimeDependentExistence.SecondOrderComplements`: Proposition 6.13, the
Evans–Aronsson stationary MFG Lipschitz bound.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset AnalysisBase.Domains AnalysisBase.Sobolev
open scoped ENNReal ContDiff Topology
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell measurableSet_euclideanCell)

namespace MFG.TimeDependentExistence

/-! ### Proposition 6.13: Evans–Aronsson stationary MFG Lipschitz bound -/

/-- Unified `H¹(𝕋ᵈ) ↪ L^{2θ}(𝕋ᵈ)` Sobolev inequality for smooth periodic nonnegative functions
in every positive dimension `d ≥ 1`. -/
private theorem torus_h1_embedding_smooth {d : ℕ} (hd : 1 ≤ d) :
    ∃ θ : ℝ, 1 < θ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ φ : SmoothPeriodic d, (∀ x, 0 ≤ φ x) →
        (∫ x in euclideanCell d, (φ x) ^ (2 * θ)) ^ (1 / (2 * θ)) ≤
          C * ((∫ x in euclideanCell d, (φ x) ^ 2) ^ (1 / 2 : ℝ) +
            (∫ x in euclideanCell d, ∑ i : Fin d, (partialDeriv i φ x) ^ 2) ^ (1 / 2 : ℝ)) := by
  have hnorm_ofSmooth (φ : SmoothPeriodic d) :
      ‖Torus.ofSmooth 2 φ‖ ≤
        (∫ x in euclideanCell d, (φ x) ^ 2) ^ (1 / 2 : ℝ) +
        (∫ x in euclideanCell d, ∑ i : Fin d, (partialDeriv i φ x) ^ 2) ^ (1 / 2 : ℝ) := by
    have hval : ‖Torus.value (Torus.ofSmooth 2 φ)‖ =
        (∫ x in euclideanCell d, (φ x) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [Lp.norm_def, eLpNorm_congr_ae (Torus.value_ofSmooth 2 φ),
        ← quotient_eLpNorm d φ.toTorus 2]
      have hlift_eq : (φ.toTorus ∘ torusQuotient d) = φ := funext fun x => φ.toTorus_lift x
      rw [hlift_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        φ.smooth.continuous.aestronglyMeasurable]
      rw [ENNReal.toReal_ofNat, one_div]
      have hint_eq : ∫⁻ x in euclideanCell d, ‖φ x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ x in euclideanCell d, (φ x) ^ 2) := by
        have hint_φ2 : IntegrableOn (fun x => (φ x) ^ 2) (euclideanCell d) :=
          integrableOn_euclideanCell (φ.smooth.continuous.pow 2)
        rw [ofReal_integral_eq_lintegral_ofReal hint_φ2
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          Real.rpow_two, sq_abs]
      rw [hint_eq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (by norm_num),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)]
    have hgrad : ∀ i : Fin d, ‖Torus.gradient i (Torus.ofSmooth 2 φ)‖ ≤
        (∫ x in euclideanCell d, ∑ j : Fin d, (partialDeriv j φ x) ^ 2) ^ (1 / 2 : ℝ) := by
      intro i
      have hgi : ‖Torus.gradient i (Torus.ofSmooth 2 φ)‖ =
          (∫ x in euclideanCell d, (partialDeriv i φ x) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [Lp.norm_def, eLpNorm_congr_ae (Torus.gradient_ofSmooth 2 φ i),
          ← quotient_eLpNorm d (φ.derivToTorus i) 2]
        have hlift_eq : (φ.derivToTorus i ∘ torusQuotient d) = partialDeriv i φ :=
          funext fun x => φ.derivToTorus_lift i x
        rw [hlift_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          (contDiff_partialDeriv_smooth φ.smooth i).continuous.aestronglyMeasurable]
        rw [ENNReal.toReal_ofNat, one_div]
        have hint_eq : ∫⁻ x in euclideanCell d, ‖partialDeriv i φ x‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal (∫ x in euclideanCell d, (partialDeriv i φ x) ^ 2) := by
          have hint_d2 : IntegrableOn (fun x => (partialDeriv i φ x) ^ 2) (euclideanCell d) :=
            integrableOn_euclideanCell ((contDiff_partialDeriv_smooth φ.smooth i).continuous.pow 2)
          rw [ofReal_integral_eq_lintegral_ofReal hint_d2
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
          refine lintegral_congr fun x => ?_
          rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
            Real.rpow_two, sq_abs]
        rw [hint_eq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
            (by norm_num),
          ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)]
      rw [hgi]
      refine Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) ?_ (by norm_num)
      exact setIntegral_mono_on
        (integrableOn_euclideanCell ((contDiff_partialDeriv_smooth φ.smooth i).continuous.pow 2))
        (integrableOn_euclideanCell (continuous_finsetSum Finset.univ fun j _ =>
          (contDiff_partialDeriv_smooth φ.smooth j).continuous.pow 2))
        (measurableSet_euclideanCell d) fun x _ =>
          Finset.single_le_sum (f := fun j => (partialDeriv j φ x) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hval_nn : 0 ≤ (∫ x in euclideanCell d, (φ x) ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _
    have hgrad_nn : 0 ≤ (∫ x in euclideanCell d, ∑ j : Fin d, (partialDeriv j φ x) ^ 2) ^
        (1 / 2 : ℝ) :=
      Real.rpow_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _
    have hnorm_eq : ‖Torus.ofSmooth 2 φ‖ =
        max ‖Torus.value (Torus.ofSmooth 2 φ)‖
          ‖(fun i => Torus.gradient i (Torus.ofSmooth 2 φ) : Fin d → Lp ℝ 2 (torusMeasure d))‖ := by
      exact Prod.norm_def _
    rw [hnorm_eq, max_le_iff]
    constructor
    · rw [hval]; linarith
    · rw [pi_norm_le_iff_of_nonneg (add_nonneg hval_nn hgrad_nn)]
      intro i
      linarith [hgrad i]
  have hel_to_int (φ : SmoothPeriodic d) (hφ_nn : ∀ x, 0 ≤ φ x) {r : ℝ} (hr : 1 ≤ r) :
      eLpNorm (Torus.value (Torus.ofSmooth 2 φ)) (ENNReal.ofReal r) (torusMeasure d) =
        ENNReal.ofReal ((∫ x in euclideanCell d, (φ x) ^ r) ^ (1 / r)) := by
    have hr_pos : 0 < r := by linarith
    rw [eLpNorm_congr_ae (Torus.value_ofSmooth 2 φ),
      ← quotient_eLpNorm d φ.toTorus (ENNReal.ofReal r)]
    have hlift_eq : (φ.toTorus ∘ torusQuotient d) = φ := funext fun x => φ.toTorus_lift x
    rw [hlift_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
        φ.smooth.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr_pos.le]
    have hint_eq : ∫⁻ x in euclideanCell d, ‖φ x‖ₑ ^ r =
        ENNReal.ofReal (∫ x in euclideanCell d, (φ x) ^ r) := by
      have hint_r : IntegrableOn (fun x => (φ x) ^ r) (euclideanCell d) :=
        integrableOn_euclideanCell (φ.smooth.continuous.rpow_const fun _ => Or.inr hr_pos.le)
      rw [ofReal_integral_eq_lintegral_ofReal hint_r
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hφ_nn x) r)]
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hφ_nn x),
        ENNReal.ofReal_rpow_of_nonneg (hφ_nn x) hr_pos.le]
    rw [hint_eq, ← ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (hφ_nn x) r) (by positivity)]
  rcases lt_or_ge d 3 with hd3 | hd3
  · interval_cases d
    · -- `d = 1`: `H¹(𝕋¹) ↪ L^∞(𝕋¹) ↪ L^4(𝕋¹)`, so `θ = 2`.
      obtain ⟨C, hC_pos, hemb⟩ := torus_sobolev_embedding_dim_one (p := 2)
      refine ⟨2, by norm_num, C, hC_pos, fun φ hφ_nn => ?_⟩
      have h4 : eLpNorm (Torus.value (Torus.ofSmooth 2 φ)) (ENNReal.ofReal (2 * 2)) (torusMeasure 1)
          ≤
          eLpNorm (Torus.value (Torus.ofSmooth 2 φ)) ⊤ (torusMeasure 1) := by
        have hprob : IsProbabilityMeasure (torusMeasure 1) := by
          unfold torusMeasure; infer_instance
        exact eLpNorm_le_eLpNorm_of_exponent_le le_top
      have hle := h4.trans (hemb (Torus.ofSmooth 2 φ)).2
      rw [hel_to_int φ hφ_nn (by norm_num : (1 : ℝ) ≤ 2 * 2),
        ← ENNReal.ofReal_mul hC_pos.le] at hle
      have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le (norm_nonneg _))).mp hle
      exact hreal.trans (mul_le_mul_of_nonneg_left (hnorm_ofSmooth φ) hC_pos.le)
    · -- `d = 2`: `H¹(𝕋²) ↪ L^4(𝕋²)`, so `θ = 2`.
      obtain ⟨C, hC_pos, hemb⟩ := torus_sobolev_embedding_ge_dim (d := 2) le_rfl (p := 2) (r := 4)
        (by norm_num) (by norm_num) (Or.inl (by norm_num))
      refine ⟨2, by norm_num, C, hC_pos, fun φ hφ_nn => ?_⟩
      have hle := (hemb (Torus.ofSmooth 2 φ)).2
      have h4eq : (4 : ℝ≥0∞) = ENNReal.ofReal (2 * 2) := by norm_num
      rw [h4eq, hel_to_int φ hφ_nn (by norm_num : (1 : ℝ) ≤ 2 * 2),
        ← ENNReal.ofReal_mul hC_pos.le] at hle
      have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le (norm_nonneg _))).mp hle
      exact hreal.trans (mul_le_mul_of_nonneg_left (hnorm_ofSmooth φ) hC_pos.le)
  · -- `d ≥ 3`: `H¹(𝕋ᵈ) ↪ L^{2*}(𝕋ᵈ)`, so `θ = d / (d - 2) > 1` and `2θ = 2*`.
    have hpd : (2 : ℝ≥0∞) < (d : ℝ≥0∞) := by
      have : (2 : ℕ) < d := by omega
      exact_mod_cast this
    obtain ⟨C, hC_pos, hemb⟩ := torus_sobolev_embedding_subcritical (d := d) (p := 2) hpd
    let θ : ℝ := (d : ℝ) / ((d : ℝ) - 2)
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hθ_gt1 : 1 < θ := by
      dsimp only [θ]; rw [one_lt_div (by linarith)]; linarith
    refine ⟨θ, hθ_gt1, C, hC_pos, fun φ hφ_nn => ?_⟩
    have hle := (hemb (Torus.ofSmooth 2 φ)).2
    have hstar : (d : ℝ≥0∞) * 2 / ((d : ℝ≥0∞) - 2) = ENNReal.ofReal (2 * θ) := by
      have hnum : (d : ℝ≥0∞) * 2 = ENNReal.ofReal ((d : ℝ) * 2) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]; norm_num
      have hden : (d : ℝ≥0∞) - 2 = ENNReal.ofReal ((d : ℝ) - 2) := by
        rw [ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_natCast]; norm_num
      rw [hnum, hden, ← ENNReal.ofReal_div_of_pos (by linarith : (0 : ℝ) < (d : ℝ) - 2)]
      congr 1
      dsimp only [θ]
      ring
    rw [hstar, hel_to_int φ hφ_nn (by linarith), ← ENNReal.ofReal_mul hC_pos.le] at hle
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le (norm_nonneg _))).mp hle
    exact hreal.trans (mul_le_mul_of_nonneg_left (hnorm_ofSmooth φ) hC_pos.le)

/-- Passing from uniform `L^{θ^n}` bounds on `euclideanCell d` (`θ > 1`) to a pointwise upper
bound for a continuous positive periodic function. -/
private theorem continuous_periodic_le_of_lp_pow_bound {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_cont : Continuous m) (hm_per : IsPeriodic m)
    (hm_pos : ∀ x, 0 < m x) {θ M_inf : ℝ} (hθ_gt1 : 1 < θ) (hMinf_pos : 0 < M_inf)
    (hnorm : ∀ n : ℕ, (∫ x in euclideanCell d, (m x) ^ (θ ^ n)) ^ (1 / (θ ^ n)) ≤ M_inf) :
    ∀ x, m x ≤ M_inf := by
  intro x
  by_contra hlt
  push Not at hlt
  let k : Fin d → ℤ := fun i => -⌊x i⌋
  let y : EuclideanSpace ℝ (Fin d) := x + WithLp.toLp 2 (fun i => (k i : ℝ))
  have hy_eq : m y = m x := hm_per k x
  have hy_in : ∀ i, y i ∈ Ico (0 : ℝ) 1 := by
    intro i
    change x i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Ico (0 : ℝ) 1
    push_cast
    exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
  let η : ℝ := (m y - M_inf) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hm_cont.continuousAt (x := y)) η hη_pos
  let ε : ℝ := min (1 / 2) (δ / (2 * Real.sqrt (d : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  let a : Fin d → ℝ := fun i => if y i + ε ≤ 1 then y i else y i - ε
  let Q : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i, z i ∈ Ioo (a i) (a i + ε)}
  have hQ_sub_cell : Q ⊆ euclideanCell d := by
    intro z hz i
    have hzi := hz i
    dsimp only [a] at hzi
    split_ifs at hzi with hle
    · exact ⟨lt_of_le_of_lt (hy_in i).1 hzi.1, hzi.2.le.trans hle⟩
    · push Not at hle
      have hε_le : ε ≤ 1 / 2 := min_le_left _ _
      exact ⟨by linarith [(hy_in i).2, hzi.1], by linarith [(hy_in i).2, hzi.2]⟩
  have hQ_sub_ball : Q ⊆ Metric.ball y δ := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm]
    have hcoord : ∀ i : Fin d, |z i - y i| ≤ ε := by
      intro i
      have hzi := hz i
      dsimp only [a] at hzi
      split_ifs at hzi <;> (rw [abs_le]; constructor <;> linarith [hzi.1, hzi.2])
    have hsq : ‖z - y‖ ^ 2 ≤ (d : ℝ) * ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖(z - y) i‖ ^ 2
          ≤ ∑ _i : Fin d, ε ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg ((z - y) i), hε_pos]) (hcoord i)
        _ = (d : ℝ) * ε ^ 2 := by simp
    have hnorm_zy : ‖z - y‖ ≤ Real.sqrt (d : ℝ) * ε := by
      have := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg d),
        Real.sqrt_sq hε_pos.le] at this
      exact this
    have hε_le : ε ≤ δ / (2 * Real.sqrt (d : ℝ) + 1) := min_le_right _ _
    have hden : 0 < 2 * Real.sqrt (d : ℝ) + 1 := by positivity
    have hmul : Real.sqrt (d : ℝ) * ε < δ := by
      have h1 : Real.sqrt (d : ℝ) * ε ≤ Real.sqrt (d : ℝ) * (δ / (2 * Real.sqrt (d : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hε_le (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (d : ℝ) * (δ / (2 * Real.sqrt (d : ℝ) + 1)) < δ := by
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith [Real.sqrt_nonneg (d : ℝ)]
      linarith
    linarith
  have hQ_meas : MeasurableSet Q := by
    have h := MeasurableSet.univ_pi' (fun i : Fin d =>
      (measurableSet_Ioo : MeasurableSet (Ioo (a i) (a i + ε))))
    exact h.preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  have hQ_vol_pos : 0 < volume.real Q := by
    have hpres := PiLp.volume_preserving_toLp (Fin d)
    let Qpi : Set (Fin d → ℝ) := Set.pi Set.univ fun i => Ioo (a i) (a i + ε)
    have hQ_eq : Q = (WithLp.toLp 2) '' Qpi := by
      ext z
      constructor
      · intro hz; exact ⟨WithLp.ofLp z, fun i _ => hz i, rfl⟩
      · rintro ⟨w, hw, rfl⟩ i; exact hw i trivial
    have hvol_eq : volume Q = volume Qpi := by
      rw [hQ_eq, ← hpres.measure_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
      congr 1; ext w; simp
    rw [Measure.real, hvol_eq, MeasureTheory.volume_pi_pi]
    have hprod_eq : (∏ i : Fin d, volume (Ioo (a i) (a i + ε))) = ENNReal.ofReal (ε ^ d) := by
      simp [Real.volume_Ioo, ENNReal.ofReal_pow hε_pos.le]
    rw [hprod_eq, ENNReal.toReal_ofReal (pow_nonneg hε_pos.le d)]
    exact pow_pos hε_pos d
  have hlow : ∀ n : ℕ, (M_inf + η) * (volume.real Q) ^ (1 / θ ^ n) ≤ M_inf := by
    intro n
    have hθn_pos : 0 < θ ^ n := pow_pos (by linarith) n
    have hQ_int : (M_inf + η) ^ (θ ^ n) * volume.real Q ≤
        ∫ z in euclideanCell d, (m z) ^ (θ ^ n) := by
      have h1 : (M_inf + η) ^ (θ ^ n) * volume.real Q =
          ∫ _z in Q, (M_inf + η) ^ (θ ^ n) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [h1]
      have hQ_lt_top : volume Q ≠ ⊤ := by
        have hle_cell : volume Q ≤ volume (euclideanCell d) := measure_mono hQ_sub_cell
        have hcell_ne : volume (euclideanCell d) ≠ ⊤ := by
          have := volume_real_euclideanCell d
          intro htop; rw [Measure.real, htop, ENNReal.toReal_top] at this; norm_num at this
        exact (lt_of_le_of_lt hle_cell hcell_ne.lt_top).ne
      have hint_m : IntegrableOn (fun z => (m z) ^ (θ ^ n)) (euclideanCell d) :=
        integrableOn_euclideanCell (hm_cont.rpow_const fun z => Or.inl (hm_pos z).ne')
      have h2 : (∫ _z in Q, (M_inf + η) ^ (θ ^ n)) ≤ ∫ z in Q, (m z) ^ (θ ^ n) := by
        refine setIntegral_mono_on (integrableOn_const hQ_lt_top)
          (hint_m.mono_set hQ_sub_cell) hQ_meas fun z hz => ?_
        have hmz : M_inf + η ≤ m z := by
          have hd_z := hδ (hQ_sub_ball hz)
          rw [Real.dist_eq, abs_lt] at hd_z
          dsimp only [η] at *; linarith
        exact Real.rpow_le_rpow (by positivity) hmz hθn_pos.le
      have h3 : (∫ z in Q, (m z) ^ (θ ^ n)) ≤ ∫ z in euclideanCell d, (m z) ^ (θ ^ n) :=
        setIntegral_mono_set hint_m
          (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (hm_pos z).le _)
          (Filter.Eventually.of_forall hQ_sub_cell)
      exact h2.trans h3
    have hrp := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) _) hQ_vol_pos.le)
      hQ_int (by positivity : (0 : ℝ) ≤ 1 / θ ^ n)
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hQ_vol_pos.le,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ M_inf + η),
      mul_one_div_cancel hθn_pos.ne', Real.rpow_one] at hrp
    exact hrp.trans (hnorm n)
  have htend : Tendsto (fun n : ℕ => (M_inf + η) * (volume.real Q) ^ (1 / θ ^ n)) atTop
      (𝓝 (M_inf + η)) := by
    have h0 : Tendsto (fun n : ℕ => 1 / θ ^ n) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith))
        (inv_lt_one_of_one_lt₀ hθ_gt1)
      simpa [one_div, inv_pow] using h
    have h1 : Tendsto (fun n : ℕ => (volume.real Q) ^ (1 / θ ^ n)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow hQ_vol_pos.ne').tendsto.comp h0
    simpa [mul_one] using h1.const_mul (M_inf + η)
  have hcontra : M_inf + η ≤ M_inf := le_of_tendsto htend (Filter.Eventually.of_forall hlow)
  linarith

/-- **Uniform `L^∞` gradient bound for the stationary Evans–Aronsson mean-field game** (GPV,
Chapter 6, §6.6, Proposition 6.13, printed pp. 66–67).

For any smooth periodic potential `V : SmoothPeriodic d`, there exists a constant `C > 0`
depending only on `V` and `d` such that every classical smooth periodic solution `(u, m, H)` of
the stationary Evans–Aronsson mean-field game `(6.11)`:
$$\frac{|Du|^2}{2} + V(x) = \ln m + H, \qquad -\operatorname{div}(m Du) = 0, \qquad
  m > 0, \qquad \int_{\mathbb{T}^d} m\,dx = 1$$
satisfies `‖gradient u x‖ ≤ C` for all `x ∈ ℝ^d`. -/
theorem stationary_evansAronsson_grad_u_linfty_bound {d : ℕ} (V : SmoothPeriodic d) :
    ∃ C > 0, ∀ (u m : SmoothPeriodic d) (H : ℝ),
      (∀ x, 0 < m x) →
      (∫ x in euclideanCell d, m x) = 1 →
      (∀ x, (∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 + V x = Real.log (m x) + H) →
      (∀ x, -(∑ i : Fin d, partialDeriv i (fun y => m y * partialDeriv i u y) x) = 0) →
      ∀ x, ‖gradient u x‖ ≤ C := by
  -- Handle `d = 0` separately (`gradient u x = 0`).
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine ⟨1, zero_lt_one, fun u _ _ _ _ _ _ x => ?_⟩
    have h0 : ‖gradient u x‖ ^ 2 = 0 := by simp [norm_sq_gradient_eq_sum_partialDeriv]
    have : ‖gradient u x‖ = 0 := sq_eq_zero_iff.mp h0
    linarith
  obtain ⟨MV, hMV_nn, hMV⟩ := periodic_sup_abs_bound V.smooth.continuous V.periodic
  have hdV_cont : Continuous (fun x => Real.sqrt (∑ i : Fin d, (partialDeriv i V x) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ =>
      (contDiff_partialDeriv_smooth V.smooth i).continuous.pow 2)
  have hdV_per : IsPeriodic (fun x => Real.sqrt (∑ i : Fin d, (partialDeriv i V x) ^ 2)) := by
    intro k x; dsimp only; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [V.periodic.partialDeriv i k x]
  obtain ⟨MdV, hMdV_nn, hMdV_abs⟩ := periodic_sup_abs_bound hdV_cont hdV_per
  have hMdV : ∀ x, ∑ i : Fin d, (partialDeriv i V x) ^ 2 ≤ MdV ^ 2 := by
    intro x
    have hle := hMdV_abs x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hle
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ i : Fin d, (partialDeriv i V x) ^ 2)])
        hle
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  obtain ⟨θ, hθ_gt1, CS, hCS_pos, hsob⟩ := torus_h1_embedding_smooth hd_pos
  -- Moser iteration constant `K ≥ 1` and convergent series bound `S`.
  let K : ℝ := max 1 (CS * (1 + MdV / 2))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hθ_inv_lt1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ_gt1
  have hθ_inv_nn : 0 ≤ θ⁻¹ := inv_nonneg.mpr (by linarith)
  have hsum_geom : Summable (fun k : ℕ => (θ⁻¹) ^ k) :=
    summable_geometric_of_lt_one hθ_inv_nn hθ_inv_lt1
  have hsum_kgeom : Summable (fun k : ℕ => (k : ℝ) * (θ⁻¹) ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_eq_abs, abs_of_nonneg hθ_inv_nn]; exact hθ_inv_lt1)).summable
  have hsum_moser : Summable (fun k : ℕ => (Real.log K + (k : ℝ) * Real.log θ) * (θ⁻¹) ^ k) := by
    have : (fun k : ℕ => (Real.log K + (k : ℝ) * Real.log θ) * (θ⁻¹) ^ k) =
        fun k : ℕ => Real.log K * (θ⁻¹) ^ k + Real.log θ * ((k : ℝ) * (θ⁻¹) ^ k) := by
      funext k; ring
    rw [this]
    exact (hsum_geom.mul_left _).add (hsum_kgeom.mul_left _)
  let S : ℝ := ∑' k : ℕ, (Real.log K + (k : ℝ) * Real.log θ) * (θ⁻¹) ^ k
  have hS_nn : 0 ≤ S := tsum_nonneg fun k =>
    mul_nonneg (add_nonneg (Real.log_nonneg hK_ge1)
      (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hθ_gt1.le))) (pow_nonneg hθ_inv_nn k)
  let M_inf : ℝ := Real.exp (2 * S)
  have hMinf_pos : 0 < M_inf := Real.exp_pos _
  let C_grad : ℝ := Real.sqrt (2 * (2 * S + 4 * MV + 1)) + 1
  refine ⟨C_grad, by positivity, ?_⟩
  intro u m H hm_pos hm_mass hhj hfp
  -- Step 1 & 2: For every `p ≥ 0`, prove (6.13): `∫ m^{p-1} |Dm|² ≤ MdV² ∫ m^{p+1}`.
  have hest_613 : ∀ p : ℝ, 0 ≤ p →
      (∫ x in euclideanCell d, (m x) ^ (p - 1) * (∑ i : Fin d, (partialDeriv i m x) ^ 2)) ≤
        MdV ^ 2 * ∫ x in euclideanCell d, (m x) ^ (p + 1) := by
    intro p hp
    have hmp_sm : ContDiff ℝ ∞ (fun x => (m x) ^ p) :=
      m.smooth.rpow_const_of_ne (fun x => (hm_pos x).ne')
    have hmp_per : IsPeriodic (fun x => (m x) ^ p) := fun k x => by
      dsimp only; rw [m.periodic k x]
    have hmp_deriv : ∀ i : Fin d, ∀ x,
        partialDeriv i (fun y => (m y) ^ p) x = p * (m x) ^ (p - 1) * partialDeriv i m x := by
      intro i x
      have hrp : HasDerivAt (fun z : ℝ => z ^ p) (p * (m x) ^ (p - 1)) (m x) := by
        simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl (hm_pos x).ne')
      have hcomp := hrp.comp_hasFDerivAt x (m.smooth.differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ ((fun z : ℝ => z ^ p) ∘ m) x (EuclideanSpace.single i 1) = _
      simpa [partialDeriv, smul_eq_mul, mul_assoc] using
        congrArg (fun A => A (EuclideanSpace.single i 1)) hcomp.fderiv
    -- Equation (6.12): `0 = ∫ (m^{p+1} |D²u|² + p m^{p-1} (Dm · Du)² + (p+1) m^p ∑ u_{ij} u_i
    -- m_j)`.
    have heq_612 : (∫ x in euclideanCell d,
        ((m x) ^ (p + 1) * (∑ i : Fin d, ∑ j : Fin d, (partialDeriv i (partialDeriv j u) x) ^ 2) +
          p * (m x) ^ (p - 1) * (∑ i : Fin d, partialDeriv i m x * partialDeriv i u x) ^ 2 +
          (p + 1) * (m x) ^ p * (∑ i : Fin d, ∑ j : Fin d,
            partialDeriv i (partialDeriv j u) x * partialDeriv i u x * partialDeriv j m x))) = 0 :=
                by
      -- Multiply `∑_i (m u_i)_i = 0` by `∑_j (m^p u_j)_j` and integrate by parts twice.
      let A : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x => m x * partialDeriv i u x
      let B : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j x => (m x) ^ p * partialDeriv j u x
      have hA_sm : ∀ i, ContDiff ℝ ∞ (A i) := fun i =>
        m.smooth.mul (contDiff_partialDeriv_smooth u.smooth i)
      have hB_sm : ∀ j, ContDiff ℝ ∞ (B j) := fun j =>
        hmp_sm.mul (contDiff_partialDeriv_smooth u.smooth j)
      have hA_per : ∀ i, IsPeriodic (A i) := fun i k x => by
        dsimp only [A]; rw [m.periodic k x, u.periodic.partialDeriv i k x]
      have hB_per : ∀ j, IsPeriodic (B j) := fun j k x => by
        dsimp only [B]; rw [m.periodic k x, u.periodic.partialDeriv j k x]
      have hibp_ij : ∀ i j : Fin d,
          (∫ x in euclideanCell d, partialDeriv i (A i) x * partialDeriv j (B j) x) =
          ∫ x in euclideanCell d, partialDeriv j (A i) x * partialDeriv i (B j) x := by
        intro i j
        have h1 := periodic_cell_integration_by_parts (hA_sm i)
          (contDiff_partialDeriv_smooth (hB_sm j) j) (hA_per i) ((hB_per j).partialDeriv j) i
        have h2 := periodic_cell_integration_by_parts
          (contDiff_partialDeriv_smooth (hB_sm j) i) (hA_sm i) ((hB_per j).partialDeriv i) (hA_per
              i) j
        have hcomm : ∀ x, partialDeriv i (partialDeriv j (B j)) x =
            partialDeriv j (partialDeriv i (B j)) x := fun x =>
          partialDeriv_comm_smooth (hB_sm j) i j x
        have hstep1 : (∫ x in euclideanCell d, partialDeriv i (A i) x * partialDeriv j (B j) x) =
            -(∫ x in euclideanCell d, A i x * partialDeriv j (partialDeriv i (B j)) x) := by
          rw [h1]; congr 1
          exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hcomm x])
        have hstep2 : (∫ x in euclideanCell d, A i x * partialDeriv j (partialDeriv i (B j)) x) =
            -(∫ x in euclideanCell d, partialDeriv j (A i) x * partialDeriv i (B j) x) := by
          have hcomm_mul : (∫ x in euclideanCell d,
              A i x * partialDeriv j (partialDeriv i (B j)) x) =
              ∫ x in euclideanCell d, partialDeriv j (partialDeriv i (B j)) x * A i x :=
            integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
          rw [hcomm_mul, h2]
          congr 1
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
        rw [hstep1, hstep2, neg_neg]
      have hzero_sum : (∑ i : Fin d, ∑ j : Fin d,
          ∫ x in euclideanCell d, partialDeriv i (A i) x * partialDeriv j (B j) x) = 0 := by
        have hcomb : (∑ i : Fin d, ∑ j : Fin d,
            ∫ x in euclideanCell d, partialDeriv i (A i) x * partialDeriv j (B j) x) =
            ∫ x in euclideanCell d,
              (∑ i : Fin d, partialDeriv i (A i) x) * (∑ j : Fin d, partialDeriv j (B j) x) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          have hi_ij : ∀ i j : Fin d, IntegrableOn
              (fun x => partialDeriv i (A i) x * partialDeriv j (B j) x) (euclideanCell d) :=
            fun i j => integrableOn_euclideanCell
              ((contDiff_partialDeriv_smooth (hA_sm i) i).continuous.mul
                (contDiff_partialDeriv_smooth (hB_sm j) j).continuous)
          have hi_i : ∀ i ∈ (Finset.univ : Finset (Fin d)), IntegrableOn
              (fun x => ∑ j : Fin d, partialDeriv i (A i) x * partialDeriv j (B j) x)
              (euclideanCell d) := fun i _ => integrable_finsetSum Finset.univ fun j _ => hi_ij i j
          rw [integral_finsetSum Finset.univ hi_i]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (integral_finsetSum Finset.univ fun j _ => hi_ij i j).symm
        rw [hcomb]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
        have hdiv0 : ∑ i : Fin d, partialDeriv i (A i) x = 0 := by
          dsimp only [A]; linarith [hfp x]
        rw [hdiv0, zero_mul]
      have hswap_sum : (∫ x in euclideanCell d,
          ∑ i : Fin d, ∑ j : Fin d, partialDeriv j (A i) x * partialDeriv i (B j) x) = 0 := by
        have hi_ij : ∀ i j : Fin d, IntegrableOn
            (fun x => partialDeriv j (A i) x * partialDeriv i (B j) x) (euclideanCell d) :=
          fun i j => integrableOn_euclideanCell
            ((contDiff_partialDeriv_smooth (hA_sm i) j).continuous.mul
              (contDiff_partialDeriv_smooth (hB_sm j) i).continuous)
        have hi_i : ∀ i ∈ (Finset.univ : Finset (Fin d)), IntegrableOn
            (fun x => ∑ j : Fin d, partialDeriv j (A i) x * partialDeriv i (B j) x)
            (euclideanCell d) := fun i _ => integrable_finsetSum Finset.univ fun j _ => hi_ij i j
        rw [integral_finsetSum Finset.univ hi_i]
        have h1 : (∑ i : Fin d, ∫ x in euclideanCell d,
            ∑ j : Fin d, partialDeriv j (A i) x * partialDeriv i (B j) x) =
            ∑ i : Fin d, ∑ j : Fin d,
              ∫ x in euclideanCell d, partialDeriv j (A i) x * partialDeriv i (B j) x :=
          Finset.sum_congr rfl fun i _ => integral_finsetSum Finset.univ fun j _ => hi_ij i j
        rw [h1]
        have h2 : (∑ i : Fin d, ∑ j : Fin d,
            ∫ x in euclideanCell d, partialDeriv j (A i) x * partialDeriv i (B j) x) =
            ∑ i : Fin d, ∑ j : Fin d,
              ∫ x in euclideanCell d, partialDeriv i (A i) x * partialDeriv j (B j) x :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hibp_ij i j).symm
        rw [h2]
        exact hzero_sum
      -- Match the integrand pointwise with `(6.12)`.
      rw [← hswap_sum]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hmx := hm_pos x
      have hmp1 : m x * (m x) ^ p = (m x) ^ (p + 1) := by
        rw [Real.rpow_add hmx, Real.rpow_one, mul_comm]
      have hterm : ∀ i j : Fin d,
          partialDeriv j (A i) x * partialDeriv i (B j) x =
            (m x) ^ (p + 1) * (partialDeriv i (partialDeriv j u) x) ^ 2 +
            p * (m x) ^ (p - 1) *
              ((partialDeriv i m x * partialDeriv i u x) *
                (partialDeriv j m x * partialDeriv j u x)) +
            (m x) ^ p * (partialDeriv i (partialDeriv j u) x * partialDeriv i u x * partialDeriv j m
                x) +
            p * (m x) ^ p * (partialDeriv j (partialDeriv i u) x * partialDeriv j u x * partialDeriv
                i m x) := by
        intro i j
        dsimp only [A, B]
        rw [partialDeriv_mul_smooth m.smooth (contDiff_partialDeriv_smooth u.smooth i) j x,
          partialDeriv_mul_smooth hmp_sm (contDiff_partialDeriv_smooth u.smooth j) i x,
          hmp_deriv i x, partialDeriv_comm_smooth u.smooth j i x]
        have hmp_sub : m x * (m x) ^ (p - 1) = (m x) ^ p := by
          rw [Real.rpow_sub hmx, Real.rpow_one]; field_simp [hmx.ne']
        have hcomm_uij := partialDeriv_comm_smooth u.smooth j i x
        calc (partialDeriv j m x * partialDeriv i u x + m x * partialDeriv i (partialDeriv j u) x) *
              (p * (m x) ^ (p - 1) * partialDeriv i m x * partialDeriv j u x +
                (m x) ^ p * partialDeriv i (partialDeriv j u) x)
            = (m x * (m x) ^ p) * (partialDeriv i (partialDeriv j u) x) ^ 2 +
              p * (m x) ^ (p - 1) *
                ((partialDeriv i m x * partialDeriv i u x) *
                  (partialDeriv j m x * partialDeriv j u x)) +
              (m x) ^ p * (partialDeriv i (partialDeriv j u) x * partialDeriv i u x * partialDeriv j
                  m x) +
              p * (m x * (m x) ^ (p - 1)) *
                (partialDeriv i (partialDeriv j u) x * partialDeriv j u x * partialDeriv i m x) :=
                    by
                ring
          _ = _ := by rw [hmp1, hmp_sub, ← hcomm_uij]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsym_cross :
          (∑ i : Fin d, ∑ j : Fin d, p * (m x) ^ p *
            (partialDeriv j (partialDeriv i u) x * partialDeriv j u x * partialDeriv i m x)) =
          p * (m x) ^ p * (∑ i : Fin d, ∑ j : Fin d,
            partialDeriv i (partialDeriv j u) x * partialDeriv i u x * partialDeriv j m x) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
      have hsq_dot :
          (∑ i : Fin d, ∑ j : Fin d, p * (m x) ^ (p - 1) *
            ((partialDeriv i m x * partialDeriv i u x) *
              (partialDeriv j m x * partialDeriv j u x))) =
          p * (m x) ^ (p - 1) * (∑ i : Fin d, partialDeriv i m x * partialDeriv i u x) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [hsym_cross, hsq_dot]
      simp_rw [← Finset.mul_sum]
      ring
    -- Differentiate `|Du|²/2 + V = ln m + H` in `x_j` to eliminate `∑ u_{ij} u_i m_j`.
    have hdiff_hj : ∀ j : Fin d, ∀ x,
        (∑ i : Fin d, partialDeriv i u x * partialDeriv i (partialDeriv j u) x) +
          partialDeriv j V x = partialDeriv j m x / m x := by
      intro j x
      have hlhs_hd : HasFDerivAt (fun y => (∑ i : Fin d, (partialDeriv i u y) ^ 2) / 2 + V y)
          (((1 / 2 : ℝ) • ∑ i : Fin d,
              (2 * partialDeriv i u x) • fderiv ℝ (partialDeriv i u) x) + fderiv ℝ V x) x := by
        have hsum : HasFDerivAt (fun y => ∑ i : Fin d, (partialDeriv i u y) ^ 2)
            (∑ i : Fin d, (2 * partialDeriv i u x) • fderiv ℝ (partialDeriv i u) x) x := by
          refine HasFDerivAt.fun_sum fun i _ => ?_
          have hdi := ((contDiff_partialDeriv_smooth u.smooth i).differentiable (by simp)
              x).hasFDerivAt
          have hsq := hdi.fun_mul hdi
          have hfeq : (fun y => partialDeriv i u y * partialDeriv i u y) =
              fun y => (partialDeriv i u y) ^ 2 := funext fun _ => (sq _).symm
          have hdeq : partialDeriv i u x • fderiv ℝ (partialDeriv i u) x +
              partialDeriv i u x • fderiv ℝ (partialDeriv i u) x =
              (2 * partialDeriv i u x) • fderiv ℝ (partialDeriv i u) x := by
            ext w; simp; ring
          rw [hfeq, hdeq] at hsq
          exact hsq
        have hdiv := hsum.const_mul (1 / 2 : ℝ)
        have hdeq : (fun y => (1 / 2 : ℝ) * ∑ i : Fin d, (partialDeriv i u y) ^ 2) =
            fun y => (∑ i : Fin d, (partialDeriv i u y) ^ 2) / 2 := funext fun _ => by ring
        rw [hdeq] at hdiv
        exact hdiv.fun_add (V.smooth.differentiable (by simp) x).hasFDerivAt
      have hrhs_hd : HasFDerivAt (fun y => Real.log (m y) + H)
          ((m x)⁻¹ • fderiv ℝ m x + 0) x :=
        ((Real.hasDerivAt_log (hm_pos x).ne').comp_hasFDerivAt x
          (m.smooth.differentiable (by simp) x).hasFDerivAt).fun_add (hasFDerivAt_const H x)
      have hfun_eq : (fun y => (∑ i : Fin d, (partialDeriv i u y) ^ 2) / 2 + V y) =
          fun y => Real.log (m y) + H := funext hhj
      rw [hfun_eq] at hlhs_hd
      have heq := congrArg (fun A => A (EuclideanSpace.single j 1)) (hlhs_hd.unique hrhs_hd)
      simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, add_zero] at heq
      rw [Finset.mul_sum] at heq
      have h1 : (∑ i : Fin d, (1 / 2 : ℝ) *
          (2 * partialDeriv i u x * (fderiv ℝ (partialDeriv i u) x) (EuclideanSpace.single j 1))) =
          ∑ i : Fin d, partialDeriv i u x * partialDeriv i (partialDeriv j u) x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change (1 / 2 : ℝ) * (2 * partialDeriv i u x * partialDeriv j (partialDeriv i u) x) = _
        rw [partialDeriv_comm_smooth u.smooth j i x]
        ring
      rw [h1] at heq
      change _ + partialDeriv j V x = (m x)⁻¹ * partialDeriv j m x at heq
      rw [heq, inv_mul_eq_div]
    -- Pointwise lower bound on the integrand of `(6.12)`.
    have hpt_613 : ∀ x,
        ((p + 1) / 2) * ((m x) ^ (p - 1) * (∑ j : Fin d, (partialDeriv j m x) ^ 2)) -
          ((p + 1) / 2) * (MdV ^ 2 * (m x) ^ (p + 1)) ≤
        (m x) ^ (p + 1) * (∑ i : Fin d, ∑ j : Fin d, (partialDeriv i (partialDeriv j u) x) ^ 2) +
          p * (m x) ^ (p - 1) * (∑ i : Fin d, partialDeriv i m x * partialDeriv i u x) ^ 2 +
          (p + 1) * (m x) ^ p * (∑ i : Fin d, ∑ j : Fin d,
            partialDeriv i (partialDeriv j u) x * partialDeriv i u x * partialDeriv j m x) := by
      intro x
      have hmx := hm_pos x
      have hnn1 : 0 ≤ (m x) ^ (p + 1) *
          (∑ i : Fin d, ∑ j : Fin d, (partialDeriv i (partialDeriv j u) x) ^ 2) :=
        mul_nonneg (Real.rpow_nonneg hmx.le _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hnn2 : 0 ≤ p * (m x) ^ (p - 1) *
          (∑ i : Fin d, partialDeriv i m x * partialDeriv i u x) ^ 2 :=
        mul_nonneg (mul_nonneg hp (Real.rpow_nonneg hmx.le _)) (sq_nonneg _)
      have hcross : (m x) ^ p * (∑ i : Fin d, ∑ j : Fin d,
          partialDeriv i (partialDeriv j u) x * partialDeriv i u x * partialDeriv j m x) =
          (m x) ^ (p - 1) * (∑ j : Fin d, (partialDeriv j m x) ^ 2) -
            (m x) ^ p * (∑ j : Fin d, partialDeriv j m x * partialDeriv j V x) := by
        have hswap : (∑ i : Fin d, ∑ j : Fin d,
            partialDeriv i (partialDeriv j u) x * partialDeriv i u x * partialDeriv j m x) =
            ∑ j : Fin d, (partialDeriv j m x / m x - partialDeriv j V x) * partialDeriv j m x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          have hsub : (∑ i : Fin d, partialDeriv i (partialDeriv j u) x * partialDeriv i u x) =
              ∑ i : Fin d, partialDeriv i u x * partialDeriv i (partialDeriv j u) x :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
          linarith [hdiff_hj j x]
        rw [hswap]
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
        congr 1
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.rpow_sub hmx, Real.rpow_one]
          field_simp [hmx.ne']
        · congr 1
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hyoung : (m x) ^ p * (∑ j : Fin d, partialDeriv j m x * partialDeriv j V x) ≤
          (1 / 2 : ℝ) * ((m x) ^ (p - 1) * (∑ j : Fin d, (partialDeriv j m x) ^ 2)) +
          (1 / 2 : ℝ) * (MdV ^ 2 * (m x) ^ (p + 1)) := by
        have hsum_y : ∑ j : Fin d, (m x) ^ p * (partialDeriv j m x * partialDeriv j V x) ≤
            ∑ j : Fin d,
              ((1 / 2 : ℝ) * ((m x) ^ (p - 1) * (partialDeriv j m x) ^ 2) +
                (1 / 2 : ℝ) * ((m x) ^ (p + 1) * (partialDeriv j V x) ^ 2)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsq : 0 ≤ ((m x) ^ ((p - 1) / 2) * partialDeriv j m x -
              (m x) ^ ((p + 1) / 2) * partialDeriv j V x) ^ 2 := sq_nonneg _
          have hp1 : ((m x) ^ ((p - 1) / 2)) ^ 2 = (m x) ^ (p - 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hmx.le]; congr 1; norm_num
          have hp2 : ((m x) ^ ((p + 1) / 2)) ^ 2 = (m x) ^ (p + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hmx.le]; congr 1; norm_num
          have hp3 : (m x) ^ ((p - 1) / 2) * (m x) ^ ((p + 1) / 2) = (m x) ^ p := by
            rw [← Real.rpow_add hmx]; congr 1; ring
          rw [sub_sq, mul_pow, mul_pow, hp1, hp2] at hsq
          have hmid : 2 * ((m x) ^ ((p - 1) / 2) * partialDeriv j m x) *
              ((m x) ^ ((p + 1) / 2) * partialDeriv j V x) =
              2 * ((m x) ^ p * (partialDeriv j m x * partialDeriv j V x)) := by
            rw [← hp3]; ring
          linarith
        rw [← Finset.mul_sum] at hsum_y
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum] at hsum_y
        have hVbd : (m x) ^ (p + 1) * (∑ j : Fin d, (partialDeriv j V x) ^ 2) ≤
            MdV ^ 2 * (m x) ^ (p + 1) := by
          rw [mul_comm (MdV ^ 2)]
          exact mul_le_mul_of_nonneg_left (hMdV x) (Real.rpow_nonneg hmx.le _)
        linarith
      nlinarith [hcross, hyoung]
    have hint_lhs : IntegrableOn (fun x => (m x) ^ (p - 1) * (∑ i : Fin d, (partialDeriv i m x) ^
        2))
        (euclideanCell d) :=
      integrableOn_euclideanCell
        ((m.smooth.continuous.rpow_const fun x => Or.inl (hm_pos x).ne').mul
          (continuous_finsetSum Finset.univ fun i _ =>
            (contDiff_partialDeriv_smooth m.smooth i).continuous.pow 2))
    have hint_rhs : IntegrableOn (fun x => (m x) ^ (p + 1)) (euclideanCell d) :=
      integrableOn_euclideanCell (m.smooth.continuous.rpow_const fun x => Or.inl (hm_pos x).ne')
    have hint_612 : IntegrableOn (fun x =>
        (m x) ^ (p + 1) * (∑ i : Fin d, ∑ j : Fin d, (partialDeriv i (partialDeriv j u) x) ^ 2) +
          p * (m x) ^ (p - 1) * (∑ i : Fin d, partialDeriv i m x * partialDeriv i u x) ^ 2 +
          (p + 1) * (m x) ^ p * (∑ i : Fin d, ∑ j : Fin d,
            partialDeriv i (partialDeriv j u) x * partialDeriv i u x * partialDeriv j m x))
        (euclideanCell d) :=
      integrableOn_euclideanCell
        ((((m.smooth.continuous.rpow_const fun x => Or.inl (hm_pos x).ne').mul
            (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
              (contDiff_partialDeriv_smooth (contDiff_partialDeriv_smooth u.smooth j)
                  i).continuous.pow 2)).add
          ((continuous_const.mul (m.smooth.continuous.rpow_const fun x => Or.inl (hm_pos
              x).ne')).mul
            ((continuous_finsetSum Finset.univ fun i _ =>
              (contDiff_partialDeriv_smooth m.smooth i).continuous.mul
                (contDiff_partialDeriv_smooth u.smooth i).continuous).pow 2))).add
          ((continuous_const.mul (m.smooth.continuous.rpow_const fun x => Or.inl (hm_pos
              x).ne')).mul
            (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
              ((contDiff_partialDeriv_smooth (contDiff_partialDeriv_smooth u.smooth j)
                  i).continuous.mul
                (contDiff_partialDeriv_smooth u.smooth i).continuous).mul
                (contDiff_partialDeriv_smooth m.smooth j).continuous)))
    have hint_sub : IntegrableOn (fun x =>
        ((p + 1) / 2) * ((m x) ^ (p - 1) * (∑ i : Fin d, (partialDeriv i m x) ^ 2)) -
          ((p + 1) / 2) * (MdV ^ 2 * (m x) ^ (p + 1))) (euclideanCell d) :=
      (hint_lhs.const_mul ((p + 1) / 2)).sub ((hint_rhs.const_mul (MdV ^ 2)).const_mul ((p + 1) /
          2))
    have hmono := setIntegral_mono_on hint_sub hint_612 (measurableSet_euclideanCell d)
      fun x _ => hpt_613 x
    rw [heq_612, integral_sub (hint_lhs.const_mul _) ((hint_rhs.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have hp1_pos : 0 < (p + 1) / 2 := by linarith
    nlinarith
  -- Step 3: Moser iteration step: `‖m‖_{L^{θ q}} ≤ (K * q)^{2/q} * ‖m‖_{L^q}` for all `q ≥ 1`.
  have hmoser_step : ∀ q : ℝ, 1 ≤ q →
      (∫ x in euclideanCell d, (m x) ^ (θ * q)) ^ (1 / (θ * q)) ≤
        (K * q) ^ (2 / q) * (∫ x in euclideanCell d, (m x) ^ q) ^ (1 / q) := by
    intro q hq
    have hq_pos : 0 < q := by linarith
    let w : SmoothPeriodic d :=
      ⟨fun x => (m x) ^ (q / 2),
        m.smooth.rpow_const_of_ne (fun x => (hm_pos x).ne'),
        fun k x => by dsimp only; rw [m.periodic k x]⟩
    have hw_nn : ∀ x, 0 ≤ w x := fun x => Real.rpow_nonneg (hm_pos x).le _
    have hsob_w := hsob w hw_nn
    have hw_l2 : (∫ x in euclideanCell d, (w x) ^ 2) = ∫ x in euclideanCell d, (m x) ^ q := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [w]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hm_pos x).le]
      congr 1; norm_num
    have hw_l2θ : (∫ x in euclideanCell d, (w x) ^ (2 * θ)) =
        ∫ x in euclideanCell d, (m x) ^ (θ * q) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [w]
      rw [← Real.rpow_mul (hm_pos x).le]
      congr 1; ring
    have hw_grad : (∫ x in euclideanCell d, ∑ i : Fin d, (partialDeriv i w x) ^ 2) ≤
        (q / 2 * MdV) ^ 2 * ∫ x in euclideanCell d, (m x) ^ q := by
      have hpt : ∀ x, ∑ i : Fin d, (partialDeriv i w x) ^ 2 =
          (q / 2) ^ 2 * ((m x) ^ ((q - 1) - 1) * ∑ i : Fin d, (partialDeriv i m x) ^ 2) := by
        intro x
        have hmx := hm_pos x
        have hdw : ∀ i : Fin d, partialDeriv i w x =
            (q / 2) * (m x) ^ (q / 2 - 1) * partialDeriv i m x := by
          intro i
          have hrp : HasDerivAt (fun z : ℝ => z ^ (q / 2)) ((q / 2) * (m x) ^ (q / 2 - 1)) (m x) :=
              by
            simpa using Real.hasDerivAt_rpow_const (p := q / 2) (Or.inl hmx.ne')
          have hcomp := hrp.comp_hasFDerivAt x (m.smooth.differentiable (by simp) x).hasFDerivAt
          change fderiv ℝ ((fun z : ℝ => z ^ (q / 2)) ∘ m) x (EuclideanSpace.single i 1) = _
          simpa [w, partialDeriv, smul_eq_mul, mul_assoc] using
            congrArg (fun A => A (EuclideanSpace.single i 1)) hcomp.fderiv
        have hsq_exp : ((m x) ^ (q / 2 - 1)) ^ 2 = (m x) ^ ((q - 1) - 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hmx.le]; congr 1; norm_num; ring
        simp_rw [hdw, mul_pow, hsq_exp, ← Finset.mul_sum]
        ring
      simp_rw [hpt]
      rw [integral_const_mul]
      have h613 := hest_613 (q - 1) (by linarith)
      have hqeq : (q - 1) + 1 = q := by ring
      rw [hqeq] at h613
      calc (q / 2) ^ 2 * ∫ x in euclideanCell d,
              (m x) ^ ((q - 1) - 1) * ∑ i : Fin d, (partialDeriv i m x) ^ 2
          ≤ (q / 2) ^ 2 * (MdV ^ 2 * ∫ x in euclideanCell d, (m x) ^ q) :=
            mul_le_mul_of_nonneg_left h613 (sq_nonneg _)
        _ = (q / 2 * MdV) ^ 2 * ∫ x in euclideanCell d, (m x) ^ q := by ring
    have hm_q_nn : 0 ≤ ∫ x in euclideanCell d, (m x) ^ q :=
      integral_nonneg fun x => Real.rpow_nonneg (hm_pos x).le _
    have hgrad_sqrt :
        (∫ x in euclideanCell d, ∑ i : Fin d, (partialDeriv i w x) ^ 2) ^ (1 / 2 : ℝ) ≤
          (q / 2 * MdV) * (∫ x in euclideanCell d, (m x) ^ q) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow
        (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hw_grad
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (sq_nonneg _) hm_q_nn, ← Real.rpow_natCast (q / 2 * MdV) 2,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ q / 2 * MdV)] at h1
      have h21 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h21, Real.rpow_one] at h1
      exact h1
    have hsob_simp : (∫ x in euclideanCell d, (m x) ^ (θ * q)) ^ (1 / (2 * θ)) ≤
        (K * q) * (∫ x in euclideanCell d, (m x) ^ q) ^ (1 / 2 : ℝ) := by
      rw [hw_l2θ, hw_l2] at hsob_w
      have hcoeff : CS * (1 + q / 2 * MdV) ≤ K * q := by
        have hK_ge : CS * (1 + MdV / 2) ≤ K := le_max_right _ _
        have h1 : 1 + q / 2 * MdV ≤ q * (1 + MdV / 2) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h1 hCS_pos.le]
      calc (∫ x in euclideanCell d, (m x) ^ (θ * q)) ^ (1 / (2 * θ))
          ≤ CS * ((∫ x in euclideanCell d, (m x) ^ q) ^ (1 / 2 : ℝ) +
              (q / 2 * MdV) * (∫ x in euclideanCell d, (m x) ^ q) ^ (1 / 2 : ℝ)) :=
            hsob_w.trans (mul_le_mul_of_nonneg_left (add_le_add_right hgrad_sqrt _) hCS_pos.le)
        _ = (CS * (1 + q / 2 * MdV)) * (∫ x in euclideanCell d, (m x) ^ q) ^ (1 / 2 : ℝ) := by ring
        _ ≤ (K * q) * (∫ x in euclideanCell d, (m x) ^ q) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hm_q_nn _)
    -- Raise both sides to the power `2 / q > 0`.
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hm_pos x).le _) _)
      hsob_simp (by positivity : (0 : ℝ) ≤ 2 / q)
    rw [← Real.rpow_mul (integral_nonneg fun x => Real.rpow_nonneg (hm_pos x).le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hm_q_nn _),
      ← Real.rpow_mul hm_q_nn] at hpow
    have he1 : (1 / (2 * θ)) * (2 / q) = 1 / (θ * q) := by
      field_simp [show θ ≠ 0 by linarith, hq_pos.ne']
    have he2 : (1 / 2 : ℝ) * (2 / q) = 1 / q := by field_simp [hq_pos.ne']
    rwa [he1, he2] at hpow
  -- Induct along `q_n = θ^n` to get `‖m‖_{L^{θ^n}} ≤ M_inf` for all `n`.
  have hmoser_ind : ∀ n : ℕ,
      (∫ x in euclideanCell d, (m x) ^ (θ ^ n)) ^ (1 / (θ ^ n)) ≤
        Real.exp (2 * ∑ k ∈ Finset.range n, (Real.log K + (k : ℝ) * Real.log θ) * (θ⁻¹) ^ k) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, Real.rpow_one, div_one, Finset.range_zero, Finset.sum_empty,
        mul_zero, Real.exp_zero, hm_mass, le_refl]
    | succ n ih =>
      have hqn_ge1 : (1 : ℝ) ≤ θ ^ n := one_le_pow₀ hθ_gt1.le
      have hstep := hmoser_step (θ ^ n) hqn_ge1
      have hpow_succ : θ * θ ^ n = θ ^ (n + 1) := by rw [pow_succ']
      rw [hpow_succ] at hstep
      have hfac : (K * θ ^ n) ^ (2 / θ ^ n) =
          Real.exp (2 * ((Real.log K + (n : ℝ) * Real.log θ) * (θ⁻¹) ^ n)) := by
        have hpos : 0 < K * θ ^ n := mul_pos hK_pos (pow_pos (by linarith) n)
        rw [Real.rpow_def_of_pos hpos, Real.log_mul hK_pos.ne' (pow_pos (by linarith) n).ne',
          Real.log_pow]
        congr 1
        rw [inv_pow, div_eq_mul_inv]
        ring
      rw [Finset.sum_range_succ, mul_add, Real.exp_add, ← hfac]
      calc (∫ x in euclideanCell d, (m x) ^ (θ ^ (n + 1))) ^ (1 / θ ^ (n + 1))
          ≤ (K * θ ^ n) ^ (2 / θ ^ n) *
              (∫ x in euclideanCell d, (m x) ^ (θ ^ n)) ^ (1 / θ ^ n) := hstep
        _ ≤ (K * θ ^ n) ^ (2 / θ ^ n) *
              Real.exp (2 * ∑ k ∈ Finset.range n,
                (Real.log K + (k : ℝ) * Real.log θ) * (θ⁻¹) ^ k) :=
            mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg (by positivity) _)
        _ = Real.exp (2 * ∑ k ∈ Finset.range n,
              (Real.log K + (k : ℝ) * Real.log θ) * (θ⁻¹) ^ k) *
              (K * θ ^ n) ^ (2 / θ ^ n) := mul_comm _ _
  have hnorm_le_Minf : ∀ n : ℕ,
      (∫ x in euclideanCell d, (m x) ^ (θ ^ n)) ^ (1 / (θ ^ n)) ≤ M_inf := fun n => by
    refine (hmoser_ind n).trans ?_
    dsimp only [M_inf, S]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact hsum_moser.sum_le_tsum (Finset.range n) fun k _ =>
      mul_nonneg (add_nonneg (Real.log_nonneg hK_ge1)
        (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hθ_gt1.le))) (pow_nonneg hθ_inv_nn k)
  -- Deduce `m x ≤ M_inf` for all `x` from the uniform `L^{θ^n}` bound and continuity of `m`.
  have hm_le_Minf : ∀ x, m x ≤ M_inf :=
    continuous_periodic_le_of_lp_pow_bound m.smooth.continuous m.periodic hm_pos hθ_gt1 hMinf_pos
      hnorm_le_Minf
  -- Step 4: Upper bound on `H` via stationary first-order energy identity (Proposition 6.3 / Remark
  -- 6.5).
  have hH_upper : H ≤ 3 * MV + 1 := by
    have hibp_u : (∫ x in euclideanCell d,
        m x * (∑ i : Fin d, (partialDeriv i u x) ^ 2)) = 0 := by
      have h1 : (∫ x in euclideanCell d, u x * (-(∑ i : Fin d,
          partialDeriv i (fun y => m y * partialDeriv i u y) x))) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x _ => by rw [hfp x, mul_zero]
      have h2 : (∫ x in euclideanCell d, u x * (-(∑ i : Fin d,
          partialDeriv i (fun y => m y * partialDeriv i u y) x))) =
          ∫ x in euclideanCell d, m x * (∑ i : Fin d, (partialDeriv i u x) ^ 2) := by
        simp_rw [mul_neg, Finset.mul_sum]
        have hi_fl : ∀ i ∈ (Finset.univ : Finset (Fin d)), IntegrableOn
            (fun x => u x * partialDeriv i (fun y => m y * partialDeriv i u y) x)
            (euclideanCell d) := fun i _ =>
          integrableOn_euclideanCell (u.smooth.continuous.mul
            (contDiff_partialDeriv_smooth (m.smooth.mul (contDiff_partialDeriv_smooth u.smooth i))
                i).continuous)
        have hi_sq : ∀ i ∈ (Finset.univ : Finset (Fin d)), IntegrableOn
            (fun x => m x * (partialDeriv i u x) ^ 2) (euclideanCell d) := fun i _ =>
          integrableOn_euclideanCell (m.smooth.continuous.mul
            ((contDiff_partialDeriv_smooth u.smooth i).continuous.pow 2))
        rw [integral_neg, integral_finsetSum Finset.univ hi_fl,
          integral_finsetSum Finset.univ hi_sq, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfl_sm : ContDiff ℝ ∞ (fun y => m y * partialDeriv i u y) :=
          m.smooth.mul (contDiff_partialDeriv_smooth u.smooth i)
        have hfl_per : IsPeriodic (fun y => m y * partialDeriv i u y) := fun k y => by
          dsimp only; rw [m.periodic k y, u.periodic.partialDeriv i k y]
        have hibp := periodic_cell_integration_by_parts u.smooth hfl_sm u.periodic hfl_per i
        rw [← hibp]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        ring
      linarith
    -- Multiply `|Du|²/2 + V = ln m + H` by `m - 1` and integrate.
    have hmul_id : (∫ x in euclideanCell d,
        (m x - 1) * ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 + V x)) =
        ∫ x in euclideanCell d, (m x - 1) * (Real.log (m x) + H) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hhj x])
    have hlog_cont : Continuous (fun x => Real.log (m x)) :=
      Real.continuousOn_log.comp_continuous m.smooth.continuous fun x => (hm_pos x).ne'
    have hdu2_cont : Continuous (fun x => (∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2) :=
      (continuous_finsetSum Finset.univ fun i _ =>
        (contDiff_partialDeriv_smooth u.smooth i).continuous.pow 2).div_const 2
    -- Integrate the HJ equation directly: `H = ∫ (|Du|²/2 + V - ln m)`.
    have hH_eq : H = ∫ x in euclideanCell d,
        ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 + V x - Real.log (m x)) := by
      have h1 : ∀ x, H = (∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 + V x - Real.log (m x) :=
        fun x => by linarith [hhj x]
      have hconst : (∫ _x in euclideanCell d, H) = H := by
        rw [setIntegral_const, volume_real_euclideanCell d, smul_eq_mul, one_mul]
      rw [← hconst]
      exact integral_congr_ae (Filter.Eventually.of_forall h1)
    -- From `hmul_id` and `hibp_u`: `∫ (|Du|²/2 - ln m) = ∫ (V (m - 1) - m ln m) ≤ 2 MV + 1`.
    have hdiff_id : (∫ x in euclideanCell d,
        ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 - Real.log (m x))) =
        ∫ x in euclideanCell d, (V x * (m x - 1) - m x * Real.log (m x)) := by
      have hi_L : IntegrableOn (fun x =>
          (m x - 1) * ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 + V x)) (euclideanCell d) :=
        integrableOn_euclideanCell ((m.smooth.continuous.sub continuous_const).mul
          (hdu2_cont.add V.smooth.continuous))
      have hi_R : IntegrableOn (fun x => (m x - 1) * (Real.log (m x) + H)) (euclideanCell d) :=
        integrableOn_euclideanCell ((m.smooth.continuous.sub continuous_const).mul
          (hlog_cont.add continuous_const))
      have hsub : (∫ x in euclideanCell d,
          ((m x - 1) * ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 + V x) -
            (m x - 1) * (Real.log (m x) + H))) = 0 := by
        rw [integral_sub hi_L hi_R, hmul_id, sub_self]
      have hH_zero : (∫ x in euclideanCell d, (m x - 1) * H) = 0 := by
        rw [integral_mul_const, integral_sub (integrableOn_euclideanCell m.smooth.continuous)
          (integrableOn_euclideanCell continuous_const), hm_mass, setIntegral_const,
          volume_real_euclideanCell d, smul_eq_mul, one_mul, sub_self, zero_mul]
      have hmdu_zero : (∫ x in euclideanCell d,
          m x * ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2)) = 0 := by
        have heq : (fun x => m x * ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2)) =
            fun x => (m x * (∑ i : Fin d, (partialDeriv i u x) ^ 2)) / 2 :=
          funext fun _ => by ring
        rw [heq, integral_div, hibp_u, zero_div]
      have hrew : ∀ x,
          (m x - 1) * ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 + V x) -
            (m x - 1) * (Real.log (m x) + H) =
          (m x * ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2) - (m x - 1) * H) +
          ((V x * (m x - 1) - m x * Real.log (m x)) -
            ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 - Real.log (m x))) := fun x => by ring
      simp_rw [hrew] at hsub
      have hi_a1 : IntegrableOn (fun x => m x * ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2))
          (euclideanCell d) := integrableOn_euclideanCell (m.smooth.continuous.mul hdu2_cont)
      have hi_a2 : IntegrableOn (fun x => (m x - 1) * H) (euclideanCell d) :=
        integrableOn_euclideanCell ((m.smooth.continuous.sub continuous_const).mul continuous_const)
      have hi_a : IntegrableOn (fun x => m x * ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2) -
          (m x - 1) * H) (euclideanCell d) := hi_a1.sub hi_a2
      have hi_b : IntegrableOn (fun x => V x * (m x - 1) - m x * Real.log (m x)) (euclideanCell
          d) :=
        integrableOn_euclideanCell ((V.smooth.continuous.mul
          (m.smooth.continuous.sub continuous_const)).sub (m.smooth.continuous.mul hlog_cont))
      have hi_c : IntegrableOn (fun x => (∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 -
          Real.log (m x)) (euclideanCell d) :=
        integrableOn_euclideanCell (hdu2_cont.sub hlog_cont)
      have hi_bc : IntegrableOn (fun x => (V x * (m x - 1) - m x * Real.log (m x)) -
          ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 - Real.log (m x))) (euclideanCell d) :=
        hi_b.sub hi_c
      rw [integral_add hi_a hi_bc, integral_sub hi_a1 hi_a2, hmdu_zero, hH_zero, sub_self,
        zero_add, integral_sub hi_b hi_c] at hsub
      linarith
    have h1 : (∫ x in euclideanCell d, (V x * (m x - 1) - m x * Real.log (m x))) ≤ 2 * MV + 1 := by
      have hpt : ∀ x, V x * (m x - 1) - m x * Real.log (m x) ≤ MV * (m x + 1) + 1 := by
        intro x
        have h1 : V x * (m x - 1) ≤ |V x| * (m x + 1) := by
          calc V x * (m x - 1) ≤ |V x * (m x - 1)| := le_abs_self _
            _ = |V x| * |m x - 1| := abs_mul _ _
            _ ≤ |V x| * (m x + 1) := mul_le_mul_of_nonneg_left
                (by rw [abs_le]; constructor <;> linarith [hm_pos x]) (abs_nonneg _)
        have h2 : |V x| * (m x + 1) ≤ MV * (m x + 1) :=
          mul_le_mul_of_nonneg_right (hMV x) (by linarith [hm_pos x])
        linarith [neg_one_le_mul_log (hm_pos x)]
      have hi_lhs : IntegrableOn (fun x => V x * (m x - 1) - m x * Real.log (m x))
          (euclideanCell d) :=
        integrableOn_euclideanCell ((V.smooth.continuous.mul
          (m.smooth.continuous.sub continuous_const)).sub (m.smooth.continuous.mul hlog_cont))
      have hi_rhs1 : IntegrableOn (fun x => MV * (m x + 1)) (euclideanCell d) :=
        integrableOn_euclideanCell (continuous_const.mul (m.smooth.continuous.add continuous_const))
      have hi_rhs : IntegrableOn (fun x => MV * (m x + 1) + 1) (euclideanCell d) :=
        hi_rhs1.add (integrableOn_euclideanCell continuous_const)
      have hmono := setIntegral_mono_on hi_lhs hi_rhs (measurableSet_euclideanCell d)
        fun x _ => hpt x
      have hrhs : (∫ x in euclideanCell d, (MV * (m x + 1) + 1)) = 2 * MV + 1 := by
        rw [integral_add hi_rhs1 (integrableOn_euclideanCell continuous_const),
          integral_const_mul,
          integral_add (integrableOn_euclideanCell m.smooth.continuous)
            (integrableOn_euclideanCell continuous_const),
          hm_mass, setIntegral_const, volume_real_euclideanCell d, smul_eq_mul, one_mul]
        ring
      linarith
    have hV_int : (∫ x in euclideanCell d, V x) ≤ MV := by
      have hmono := setIntegral_mono_on (integrableOn_euclideanCell V.smooth.continuous)
        (integrableOn_euclideanCell continuous_const) (measurableSet_euclideanCell d)
        fun x _ => (le_abs_self (V x)).trans (hMV x)
      simpa [volume_real_euclideanCell d] using hmono
    have hH_split : H = (∫ x in euclideanCell d,
        ((∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 - Real.log (m x))) +
        ∫ x in euclideanCell d, V x := by
      have hi_c : IntegrableOn (fun x => (∑ i : Fin d, (partialDeriv i u x) ^ 2) / 2 -
          Real.log (m x)) (euclideanCell d) :=
        integrableOn_euclideanCell (hdu2_cont.sub hlog_cont)
      rw [hH_eq, ← integral_add hi_c (integrableOn_euclideanCell V.smooth.continuous)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    linarith [hH_split, hdiff_id, h1, hV_int]
  -- Step 5: Conclude `‖gradient u x‖ ≤ C_grad` from `|Du|²/2 = ln m + H - V`.
  intro x
  have hlog_le : Real.log (m x) ≤ 2 * S := by
    have h1 := Real.log_le_log (hm_pos x) (hm_le_Minf x)
    simpa [M_inf] using h1
  have hVx : -V x ≤ MV := by linarith [(abs_le.mp (hMV x)).1]
  have hsq_le : ‖gradient u x‖ ^ 2 ≤ 2 * (2 * S + 4 * MV + 1) := by
    rw [norm_sq_gradient_eq_sum_partialDeriv]
    linarith [hhj x]
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  dsimp only [C_grad]
  linarith

end MFG.TimeDependentExistence
