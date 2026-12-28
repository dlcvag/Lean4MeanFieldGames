/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifier
import AnalysisBase.Lp.AdaptedMaximalComposition

/-!
# The half mollification of a composition at a Lebesgue point

`lem:mollification-convergence-with-adapted.Lebesgue` of Gomes–Üçer (`main.tex` 1286–1335) for the
half kernel `K_{ξₙ,τₙ}` and a function `θ` on the periodic cylinder: at every `z` that is an
`L^σ`-Lebesgue point of the lift `θ̃` along the cylinders `C_{ξₙ,τₙ}(z)`
(a.e. `z` by `adaptedMax_lebesgue`), and for every continuous `G` with `σ`-growth,
`halfMollify K_{ξₙ,τₙ} (G ∘ θ) z → G (θ̃ z)`. The paper's `F(t,x,·)` is `G`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains
open AnalysisBase.Lp.AdaptedMaximal
open scoped ENNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

theorem continuous_halfKernel {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {τ ξ : ℝ}
    (hζt : Continuous ζt) (hζx : Continuous ζx) : Continuous (halfKernel ζt ζx τ ξ) := by
  unfold halfKernel
  exact (continuous_const.mul (hζt.comp (continuous_fst.div_const τ))).mul
    (continuous_const.mul (hζx.comp (continuous_snd.const_smul ξ⁻¹)))

/-- The half kernel is carried by the cylinder `C_{ξ,τ}(z) - z = [0,τ) × closedBall 0 ξ`. -/
theorem halfKernel_mem_halfCylinder {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {τ ξ : ℝ}
    (hζt : Function.support ζt ⊆ Ioo 0 1) (hζx : Function.support ζx ⊆ Metric.closedBall 0 1)
    (hτ : 0 < τ) (hξ : 0 < ξ) {v : ℝ × EuclideanSpace ℝ (Fin d)}
    (hv : halfKernel ζt ζx τ ξ v ≠ 0) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    z + v ∈ halfCylinder τ ξ z := by
  have hbd := halfKernel_eq_zero hζt hζx hτ hξ hv
  unfold halfKernel at hv
  have h1' : ζt (v.1 / τ) ≠ 0 := right_ne_zero_of_mul (mul_ne_zero_iff.1 hv).1
  obtain ⟨ha, hb⟩ := hζt h1'
  have hv0 : 0 ≤ v.1 := hbd.1.1
  have hvτ : v.1 < τ := (div_lt_one hτ).1 hb
  refine ⟨⟨by simp only [Prod.fst_add]; linarith, by simp only [Prod.fst_add]; linarith⟩, ?_⟩
  rw [Metric.mem_closedBall, Prod.snd_add, dist_self_add_left]
  exact hbd.2

/-- Pointwise bound of the half kernel by `c / |C_{ξ,τ}(z)|`, `c = M_t M_x |B₁(0)|`. -/
theorem halfKernel_le_div {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {τ ξ Mt Mx : ℝ}
    (hτ : 0 < τ) (hξ : 0 < ξ) (hMt : ∀ s, ζt s ≤ Mt) (hMx : ∀ y, ζx y ≤ Mx)
    (hζt0 : ∀ s, 0 ≤ ζt s) (hζx0 : ∀ y, 0 ≤ ζx y) (z v : ℝ × EuclideanSpace ℝ (Fin d)) :
    halfKernel ζt ζx τ ξ v ≤
      (Mt * Mx * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) /
        (volume (halfCylinder τ ξ z)).toReal := by
  have hball : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hvol : (volume (halfCylinder τ ξ z)).toReal =
      τ * (ξ ^ d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) := by
    rw [volume_halfCylinder hξ.le, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hτ.le, ENNReal.toReal_ofReal (pow_pos hξ d).le]
  have hξd : 0 < ξ ^ d := pow_pos hξ d
  have hMt0 : 0 ≤ Mt := (hζt0 0).trans (hMt 0)
  have hMx0 : 0 ≤ Mx := (hζx0 0).trans (hMx 0)
  rw [hvol]
  unfold halfKernel
  have e1 : τ⁻¹ * ζt (v.1 / τ) ≤ τ⁻¹ * Mt := mul_le_mul_of_nonneg_left (hMt _) (inv_nonneg.2 hτ.le)
  have e2 : (ξ ^ d)⁻¹ * ζx (ξ⁻¹ • v.2) ≤ (ξ ^ d)⁻¹ * Mx :=
    mul_le_mul_of_nonneg_left (hMx _) (inv_nonneg.2 hξd.le)
  have e0 : 0 ≤ τ⁻¹ * ζt (v.1 / τ) := mul_nonneg (inv_nonneg.2 hτ.le) (hζt0 _)
  calc τ⁻¹ * ζt (v.1 / τ) * ((ξ ^ d)⁻¹ * ζx (ξ⁻¹ • v.2))
      ≤ (τ⁻¹ * Mt) * ((ξ ^ d)⁻¹ * Mx) := mul_le_mul e1 e2
          (mul_nonneg (inv_nonneg.2 hξd.le) (hζx0 _)) (by positivity)
    _ = _ := by field_simp

/-- **The Lebesgue-point lemma for the half kernel** (`main.tex` 1286–1335, second half). Here
`θ̃ = θ ∘ (id × [·])` is the lift of `θ` on the cylinder, `z` is an `L^σ`-Lebesgue point of `θ̃`
along the cylinders, and `G` is continuous with `σ`-growth. -/
theorem tendsto_halfMollify_halfKernel_comp {ξ τ : ℕ → ℝ} (hξ0 : ∀ n, 0 < ξ n) (hτ0 : ∀ n, 0 < τ n)
    {σ : ℝ} (hσ : 0 < σ) {F : Type*} [NormedAddCommGroup F]
    {θ : ℝ × UnitAddTorus (Fin d) → F}
    (hθm : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      θ (p.1, torusQuotient d p.2)) volume)
    {G : F → ℝ} (hG : Continuous G) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ s, |G s| ≤ A * (1 + ‖s‖ ^ σ))
    {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {Mt Mx : ℝ}
    (hζt : Function.support ζt ⊆ Ioo 0 1) (hζx : Function.support ζx ⊆ Metric.closedBall 0 1)
    (hζt0 : ∀ s, 0 ≤ ζt s) (hζx0 : ∀ y, 0 ≤ ζx y) (hMt : ∀ s, ζt s ≤ Mt) (hMx : ∀ y, ζx y ≤ Mx)
    (hζtc : Continuous ζt) (hζxc : Continuous ζx) (hζt1 : ∫ s, ζt s = 1) (hζx1 : ∫ y, ζx y = 1)
    (z : ℝ × EuclideanSpace ℝ (Fin d))
    (hz : Tendsto (fun n => cylAvg ξ τ (fun w => ‖θ (w.1, torusQuotient d w.2) -
      θ (z.1, torusQuotient d z.2)‖ₑ ^ σ) n z) atTop (𝓝 0)) :
    Tendsto (fun n => halfMollify (halfKernel ζt ζx (τ n) (ξ n)) (fun q => G (θ q)) z)
      atTop (𝓝 (G (θ (z.1, torusQuotient d z.2)))) := by
  have key := tendsto_integral_comp_kernel hξ0 hτ0 hσ hθm hG hA0 hA z hz
    (k := fun n => halfKernel ζt ζx (τ n) (ξ n))
    (fun n v => halfKernel_nonneg hζt0 hζx0 (hτ0 n) (hξ0 n) v)
    (fun n => (continuous_halfKernel hζtc hζxc).measurable)
    (fun n => integral_halfKernel hζt1 hζx1 (hτ0 n) (hξ0 n))
    (fun n v hv => halfKernel_mem_halfCylinder hζt hζx (hτ0 n) (hξ0 n) hv z)
    (c := Mt * Mx * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)
    (fun n v => halfKernel_le_div (hτ0 n) (hξ0 n) hMt hMx hζt0 hζx0 z v)
  exact key

end

end AnalysisBase.BoundedVariation
