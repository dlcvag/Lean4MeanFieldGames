/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Lq
import AnalysisBase.BoundedVariation.HalfMollifierAeLimit

/-!
# Step 2: almost everywhere convergence of `I_n` (`I.n-converges-ae`)

Gomes and Üçer, `main.tex` 2473-2492: with `θ = Dυ - Du_T` (extended by `0` for `t > T`) and
`F(z, s) = H(z, s + Du_T(x), μ(z))`,

* `tendsto_jensen_ae`: `∫ F(z, θ(z + v)) K_n(v) dv → F(z, θ(z)) = H(z, Dυ(z), μ(z))` for a.e. `z`,
  by `lem:mollification-convergence-with-adapted.Lebesgue` with `σ = α` (here the function `G`
  depends on `z`; the Lebesgue point of `θ` does not);
* `tendsto_Hext_ae`: `K_n * (H(·, Dυ + ℓ, μ)*) → H(z, Dυ(z) + ℓ(z), μ(z))` for a.e. `z`
  (the `L¹` function of `main.tex` 2487).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Domains.Periodization
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Conv

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- A vector with coordinates in `L^p` is in `L^p`. -/
theorem memLp_euclid {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : X → EuclideanSpace ℝ (Fin d)} (h : ∀ i, MemLp (fun x => f x i) p μ) :
    MemLp f p μ := by
  refine MemLp.of_le (g := fun x => ∑ i, ‖f x i‖) ?_
    (aesm_euclid fun i => (h i).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  · exact memLp_finsetSum _ fun i _ => (h i).norm
  · simp only [Real.norm_eq_abs]
    exact (norm_le_sum_abs (f x)).trans (le_abs_self _)

theorem Mollifiers.exists_bound_t (M : Mollifiers d) : ∃ Mt : ℝ, ∀ s, M.ζt s ≤ Mt := by
  obtain ⟨Mt, hMt⟩ := M.smooth_t.continuous.bddAbove_range_of_hasCompactSupport M.cs_t
  exact ⟨Mt, fun s => hMt ⟨s, rfl⟩⟩

variable {m : Q d → ℝ} {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- `θ = Dυ* - Du_T` (`main.tex` 2477). -/
def thetaFun (gυ : Q d → E d) (z : Q d) : E d := gradExtV D gυ z - duTV D z.2

theorem memLp_thetaFun (hT : 0 < T) (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) :
    MemLp (thetaFun D gυ) (ENNReal.ofReal α)
      ((volume.restrict (Ioo (-2) (T + 2))).prod (torusMeasure d)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := ENNReal.one_le_ofReal.2 D.hα.le
  obtain ⟨B, hB0, hB⟩ := exists_bound_duTV D
  refine memLp_euclid hp1 fun i => ?_
  have h1 := memLp_gradExt D hT hg i
  have h2 : MemLp (fun z : Q d => duT D i z.2) (ENNReal.ofReal α)
      ((volume.restrict (Ioo (-2) (T + 2))).prod (torusMeasure d)) := by
    refine MemLp.of_bound ((measurable_duT D i).comp measurable_snd).aestronglyMeasurable B
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact abs_duT_le D B hB i _
  exact h1.sub h2

/-- **`F(z, θ(z + v))` converges** (`main.tex` 2478-2492, second integral): for a.e. `z`,
`∫ H(z, Dυ*(z+v) + Du_T(x) - Du_T(x+v₂), μ(z)) K_n(v) dv → H(z, Dυ(z), μ(z))`. -/
theorem tendsto_jensen_ae (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) (μt : Q d → ℝ) :
    ∀ᵐ z ∂cylinderMeasure d T, Tendsto (fun n =>
      ∫ v, Kn M P n v * D.H z (jensenPt D gυ z v) (Real.toNNReal (μt z))) atTop
      (𝓝 (D.H z (gυ z) (Real.toNNReal (μt z)))) := by
  have hα := D.hα
  obtain ⟨C', hC'0, hC'⟩ := H_abs_le D
  obtain ⟨B, hB0, hB⟩ := exists_bound_duTV D
  obtain ⟨Mt, hMt⟩ := M.exists_bound_t
  obtain ⟨Mx, hMx⟩ := M.bdd_x
  have hθL := memLp_thetaFun D hT hg
  have hleb := lebesgue_point_cylinder P.ξ_anti P.τ_anti P.ξ_pos P.τ_pos P.ξ_tendsto P.τ_tendsto
    (σ := α) hα.le hθL
  have hext : AEStronglyMeasurable (gradExtV D gυ) (volume.prod (torusMeasure d)) :=
    aesm_euclid fun i => aesm_gradExt D hT hg.aestronglyMeasurable i
  have hθae : AEStronglyMeasurable (thetaFun D gυ) (volume.prod (torusMeasure d)) :=
    hext.sub (measurable_duTV D |>.comp measurable_snd).aestronglyMeasurable
  have hθm : AEStronglyMeasurable (fun p : ℝ × E d => thetaFun D gυ (p.1, torusQuotient d p.2))
      volume := (aemeasurable_liftMap hθae.aemeasurable).aestronglyMeasurable
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hleb, ht, hC', D.continuous_HG, D.potential_one] with z hz hz1 hbd hcont hV1
  set mm : ℝ≥0 := Real.toNNReal (μt z) with hmm
  set G : E d → ℝ := fun s => D.H z (s + duTV D z.2) mm with hG
  have hGc : Continuous G := hcont.1.comp ((continuous_id.add continuous_const).prodMk
    continuous_const)
  set A : ℝ := C' * (2 ^ (α - 1) + 2 ^ (α - 1) * B ^ α + (mm : ℝ) ^ (β - 1) + D.V z) with hA
  have h2p : (0 : ℝ) ≤ 2 ^ (α - 1) := Real.rpow_nonneg (by norm_num) _
  have hBα : (0 : ℝ) ≤ B ^ α := Real.rpow_nonneg hB0 _
  have hmβ : (0 : ℝ) ≤ (mm : ℝ) ^ (β - 1) := Real.rpow_nonneg mm.2 _
  have hVz : 0 ≤ D.V z := by linarith
  have hA0 : 0 ≤ A := by
    refine mul_nonneg hC'0.le ?_
    have := mul_nonneg h2p hBα
    linarith
  have hGA : ∀ s, |G s| ≤ A * (1 + ‖s‖ ^ α) := by
    intro s
    have h1 := hbd (s + duTV D z.2) mm
    have hn : ‖s + duTV D z.2‖ ≤ ‖s‖ + B := (norm_add_le _ _).trans (by linarith [hB z.2])
    have h2 : ‖s + duTV D z.2‖ ^ α ≤ 2 ^ (α - 1) * (‖s‖ ^ α + B ^ α) :=
      (Real.rpow_le_rpow (norm_nonneg _) hn (by linarith)).trans
        (rpow_add_le_two_pow hα.le (norm_nonneg _) hB0)
    have hxα : 0 ≤ ‖s‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have h3 : 2 ^ (α - 1) * (‖s‖ ^ α + B ^ α) + (mm : ℝ) ^ (β - 1) + D.V z ≤
        (2 ^ (α - 1) + 2 ^ (α - 1) * B ^ α + (mm : ℝ) ^ (β - 1) + D.V z) * (1 + ‖s‖ ^ α) := by
      nlinarith [mul_nonneg hxα (add_nonneg (mul_nonneg h2p hBα) (add_nonneg hmβ hVz))]
    calc |G s| ≤ C' * (‖s + duTV D z.2‖ ^ α + (mm : ℝ) ^ (β - 1) + D.V z) := h1
      _ ≤ C' * (2 ^ (α - 1) * (‖s‖ ^ α + B ^ α) + (mm : ℝ) ^ (β - 1) + D.V z) :=
          mul_le_mul_of_nonneg_left (by linarith) hC'0.le
      _ ≤ C' * ((2 ^ (α - 1) + 2 ^ (α - 1) * B ^ α + (mm : ℝ) ^ (β - 1) + D.V z) *
            (1 + ‖s‖ ^ α)) := mul_le_mul_of_nonneg_left h3 hC'0.le
      _ = A * (1 + ‖s‖ ^ α) := by rw [hA]; ring
  have hlift : thetaFun D gυ ((cylinderSection d z).1, torusQuotient d (cylinderSection d z).2) =
      thetaFun D gυ z := by
    simp only [cylinderSection]
    rw [show torusQuotient d (torusSection d z.2) = z.2 from
      AnalysisBase.Domains.PeriodicYoung.quotient_section d z.2]
  have key := tendsto_halfMollify_halfKernel_comp P.ξ_pos P.τ_pos (σ := α) (by linarith) hθm hGc
    hA0 hGA M.supp_t M.supp_x M.nonneg_t M.nonneg_x hMt hMx M.smooth_t.continuous
    M.smooth_x.continuous M.int_t M.int_x (cylinderSection d z) (by simpa only [hlift] using hz)
  rw [hlift] at key
  have e1 : G (thetaFun D gυ z) = D.H z (gυ z) mm := by
    have : gradExtV D gυ z = gυ z := by
      ext i
      simp [gradExtV, gradExt, extendTerminal_of_mem hz1.1 hz1.2]
    simp only [hG, thetaFun, this, sub_add_cancel]
  have e2 : ∀ n, halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
      (fun q => G (thetaFun D gυ q)) (cylinderSection d z) =
      ∫ v, Kn M P n v * D.H z (jensenPt D gυ z v) mm := by
    intro n
    unfold halfMollify
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have e3 : thetaFun D gυ (shiftPt d z v) + duTV D z.2 = jensenPt D gυ z v := by
      simp only [thetaFun, jensenPt]
      abel
    have e4 : periodicLift (fun q => G (thetaFun D gυ q)) (cylinderSection d z + v) =
        D.H z (jensenPt D gυ z v) mm := by
      show D.H z (thetaFun D gυ (shiftPt d z v) + duTV D z.2) mm = _
      rw [e3]
    show periodicLift (fun q => G (thetaFun D gυ q)) (cylinderSection d z + v) *
      Kn M P n v = Kn M P n v * D.H z (jensenPt D gυ z v) mm
    rw [e4, mul_comm]
  rw [e1] at key
  exact key.congr e2

end Conv

end

end Papers.GomesUcer2026
