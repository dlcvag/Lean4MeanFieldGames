/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationC1Field

/-!
# The strain in a direction is controlled by the total deformation

For a `C^∞` field `w : ℝ^d → ℝ^d` with compact support and a vector `v`, the `L¹` norm of the
directional strain `⟪Dw v, v⟫` is at most `‖v‖² |ε(w)|(ℝ^d)`.

The test fields are `Φᵢⱼ = ψ vᵢ vⱼ / ‖v‖²`, which are symmetric with Frobenius norm `|ψ|`. For
`ψ = -g / √(g² + δ²)`, where `g = ⟪Dw v, v⟫`, integration by parts gives the pairing
`‖v‖⁻² ∫ g² / √(g² + δ²)`, and `δ → 0`.

* `StraussWhole.inner_fderiv_eq_sum`: `⟪Dw v, v⟫ = ∑ᵢⱼ vᵢ vⱼ ∂ⱼ wᵢ`.
* `StraussWhole.lintegral_strain_le`: the main result.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation.StraussWhole

variable {d : ℕ}

/-- The directional strain `⟪Dw v, v⟫` is `∑ᵢⱼ vᵢ vⱼ ∂ⱼ wᵢ`. -/
theorem inner_fderiv_eq_sum {w : E d → E d} {x : E d} (hw : DifferentiableAt ℝ w x) (v : E d) :
    ⟪fderiv ℝ w x v, v⟫ = ∑ i, ∑ j, v i * v j * coordDeriv (fun y => w y i) j x := by
  have hcomp : ∀ i j, coordDeriv (fun y => w y i) j x =
      fderiv ℝ w x (EuclideanSpace.single j 1) i := by
    intro i j
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hw.hasFDerivAt
    unfold coordDeriv
    rw [show (fun y => w y i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ w from rfl, h.fderiv]
    rfl
  have hv : v = ∑ j, v j • (EuclideanSpace.single j (1 : ℝ) : E d) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hD : fderiv ℝ w x v = ∑ j, v j • fderiv ℝ w x (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul]
  simp only [hcomp]
  rw [hD, PiLp.inner_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The regularised absolute value stays below the absolute value, up to `δ`. -/
theorem sub_le_mul_inv_sqrt {t δ : ℝ} (hδ : 0 < δ) :
    |t| - δ ≤ t ^ 2 * (√(t ^ 2 + δ ^ 2))⁻¹ := by
  have hpos : 0 < √(t ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have hle : √(t ^ 2 + δ ^ 2) ≤ |t| + δ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |t| + δ)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs t, abs_nonneg t])
  rcases le_or_gt (|t| - δ) 0 with hneg | hpos'
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg hpos.le) (sq_nonneg t)
  · calc (|t| - δ) * √(t ^ 2 + δ ^ 2) ≤ (|t| - δ) * (|t| + δ) :=
          mul_le_mul_of_nonneg_left hle hpos'.le
      _ = |t| ^ 2 - δ ^ 2 := by ring
      _ ≤ t ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg δ]

/-- The regularised sign has absolute value at most one. -/
theorem abs_mul_inv_sqrt_le_one (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |t * (√(t ^ 2 + δ ^ 2))⁻¹| ≤ 1 := by
  have hpos : 0 < √(t ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), ← div_eq_mul_inv, div_le_one hpos,
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])

/-- The regularised pairing of a `C^∞` field with compact support is bounded by the total
deformation. -/
theorem pairing_strain_le {w : E d → E d} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {v : E d} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hfin : deformationVariation univ w ≠ ⊤) :
    ∫ x, ⟪fderiv ℝ w x v, v⟫ ^ 2 * (√(⟪fderiv ℝ w x v, v⟫ ^ 2 + δ ^ 2))⁻¹ ≤
      ‖v‖ ^ 2 * (deformationVariation univ w).toReal := by
  set s : ℝ := ‖v‖ ^ 2 with hsdef
  have hs : 0 < s := by positivity
  set g : E d → ℝ := fun x => ⟪fderiv ℝ w x v, v⟫ with hg
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast le_top)
  have hfd : ContDiff ℝ ∞ (fderiv ℝ w) := (contDiff_infty_iff_fderiv.mp hw).2
  have hgs : ContDiff ℝ ∞ g := (hfd.clm_apply contDiff_const).inner ℝ contDiff_const
  have hgc : HasCompactSupport g :=
    (hc.fderiv_apply ℝ v).comp_left (g := fun u : E d => ⟪u, v⟫) (by simp)
  set r : E d → ℝ := fun x => (√(g x ^ 2 + δ ^ 2))⁻¹ with hr
  have hrs : ContDiff ℝ ∞ r :=
    (((hgs.pow 2).add contDiff_const).sqrt fun x => by positivity).inv fun x =>
      (Real.sqrt_pos.mpr (by positivity)).ne'
  set ψ : E d → ℝ := fun x => -(g x * r x) with hψdef
  have hψ : ContDiff ℝ ∞ ψ := (hgs.mul hrs).neg
  have hψc : HasCompactSupport ψ := by
    refine hgc.mono' fun x hx => subset_tsupport g fun h0 => hx ?_
    simp [hψdef, h0]
  have hψb : ∀ x, |ψ x| ≤ 1 := fun x => by
    simpa [hψdef, hr, abs_neg] using abs_mul_inv_sqrt_le_one (g x) hδ
  have hsum : ∑ i, v i ^ 2 = s := (EuclideanSpace.real_norm_sq_eq v).symm
  let Φ : SymUnitTensorField d univ :=
    { val := fun i j x => ψ x * (v i * v j / s)
      smooth := fun i j => hψ.mul contDiff_const
      compact := fun i j => hψc.mul_right
      inside := fun _ _ => subset_univ _
      symm := fun i j => by funext x; simp only; rw [mul_comm (v i) (v j)]
      bound := fun x => by
        calc ∑ i, ∑ j, (ψ x * (v i * v j / s)) ^ 2
            = ψ x ^ 2 / s ^ 2 * ((∑ i, v i ^ 2) * (∑ j, v j ^ 2)) := by
              rw [Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              field_simp
          _ = ψ x ^ 2 := by rw [hsum]; field_simp
          _ ≤ 1 := by nlinarith [abs_le.mp (hψb x), sq_abs (ψ x)] }
  have hu' : Integrable w (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact hw1.continuous.integrable_of_hasCompactSupport hc
  have hint (i j : Fin d) : Integrable
      (fun x => coordDeriv (fun y => w y i) j x * Φ.val i j x) := by
    refine Continuous.integrable_of_hasCompactSupport
      ((continuous_coordDeriv_component hw1 i j).mul (Φ.contDiff_one i j).continuous) ?_
    exact (Φ.compact i j).mul_left
  have h3 : ∀ x, ∑ i, ∑ j, coordDeriv (fun y => w y i) j x * Φ.val i j x =
      -(g x ^ 2 * r x) / s := by
    intro x
    have h := inner_fderiv_eq_sum (hw1.differentiable (by simp) x) v
    calc ∑ i, ∑ j, coordDeriv (fun y => w y i) j x * Φ.val i j x
        = ψ x / s * ∑ i, ∑ j, v i * v j * coordDeriv (fun y => w y i) j x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Φ]
          ring
      _ = -(g x ^ 2 * r x) / s := by
          rw [← h]
          simp only [hψdef, hg]
          ring
  have hP : (∫ x in univ, ∑ i, ∑ j, w x i * coordDeriv (Φ.val i j) j x) =
      (∫ x, g x ^ 2 * r x) / s := by
    rw [integral_pairing_eq_sum hu']
    have h1 : ∀ i j, (∫ x in univ, w x i * coordDeriv (Φ.val i j) j x) =
        -∫ x, coordDeriv (fun y => w y i) j x * Φ.val i j x := fun i j => by
      have h := integral_component_mul_coordDeriv_eq (Ω := univ) hw1 (Φ.test i j) i j
      rw [setIntegral_univ, setIntegral_univ] at h
      rw [setIntegral_univ]
      exact h
    simp_rw [h1]
    simp only [Finset.sum_neg_distrib]
    have h2 : ∑ i, ∑ j, (∫ x, coordDeriv (fun y => w y i) j x * Φ.val i j x) =
        ∫ x, ∑ i, ∑ j, coordDeriv (fun y => w y i) j x * Φ.val i j x := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hint i j)]
    rw [h2]
    simp_rw [h3]
    rw [integral_div, integral_neg, neg_div, neg_neg]
  have hle := le_deformationVariation Φ w
  have hle' := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  rw [hP, div_le_iff₀ hs] at hle'
  linarith

/-- **The strain in a direction is controlled by the total deformation.** For a `C^∞` field `w`
with compact support and a vector `v`, `∫ |⟪Dw v, v⟫| ≤ ‖v‖² |ε(w)|(ℝ^d)`. -/
theorem lintegral_strain_le {w : E d → E d} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (v : E d) :
    ∫⁻ x, ‖⟪fderiv ℝ w x v, v⟫‖ₑ ≤ ‖v‖ₑ ^ 2 * deformationVariation univ w := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne (deformationVariation univ w) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (by simpa using hv)]
    exact le_top
  set g : E d → ℝ := fun x => ⟪fderiv ℝ w x v, v⟫ with hg
  have hfd : ContDiff ℝ ∞ (fderiv ℝ w) := (contDiff_infty_iff_fderiv.mp hw).2
  have hgs : ContDiff ℝ ∞ g := (hfd.clm_apply contDiff_const).inner ℝ contDiff_const
  have hgc : HasCompactSupport g :=
    (hc.fderiv_apply ℝ v).comp_left (g := fun u : E d => ⟪u, v⟫) (by simp)
  have hgcont : Continuous g := hgs.continuous
  set K : Set (E d) := tsupport g
  have hKc : IsCompact K := hgc
  have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hbound : ∀ δ : ℝ, 0 < δ → ∫⁻ x, ‖g x‖ₑ ≤
      ‖v‖ₑ ^ 2 * deformationVariation univ w + ENNReal.ofReal δ * volume K := by
    intro δ hδ
    set F : E d → ℝ := fun x => g x ^ 2 * (√(g x ^ 2 + δ ^ 2))⁻¹ with hF
    have hFc : Continuous F := by
      refine (hgcont.pow 2).mul (Continuous.inv₀ (Real.continuous_sqrt.comp
        ((hgcont.pow 2).add continuous_const)) fun x => (Real.sqrt_pos.mpr (by positivity)).ne')
    have hFcs : HasCompactSupport F := hgc.mono' fun x hx => subset_tsupport g fun h0 => hx (by
      simp [hF, h0])
    have hFi : Integrable F := hFc.integrable_of_hasCompactSupport hFcs
    have hpt : ∀ x, ‖g x‖ₑ ≤ ENNReal.ofReal (F x) + ENNReal.ofReal δ * K.indicator 1 x := by
      intro x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, ← ENNReal.ofReal_add
          (by positivity) hδ.le, ← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (by linarith [sub_le_mul_inv_sqrt (t := g x) hδ])
      · have h0 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [h0]
    have hmeas : Measurable (K.indicator (1 : E d → ℝ≥0∞)) :=
      measurable_one.indicator hKc.isClosed.measurableSet
    calc ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, (ENNReal.ofReal (F x) + ENNReal.ofReal δ * K.indicator 1 x) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (∫ x, F x) + ENNReal.ofReal δ * volume K := by
          rw [lintegral_add_left (f := fun x => ENNReal.ofReal (F x))
              (ENNReal.measurable_ofReal.comp hFc.measurable),
            lintegral_const_mul _ hmeas, lintegral_indicator_one hKc.isClosed.measurableSet,
            ofReal_integral_eq_lintegral_ofReal hFi
              (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _)
                (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          have := pairing_strain_le hw hc hv hδ hfin
          calc ENNReal.ofReal (∫ x, F x)
              ≤ ENNReal.ofReal (‖v‖ ^ 2 * (deformationVariation univ w).toReal) :=
                ENNReal.ofReal_le_ofReal this
            _ = _ := by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin,
                  ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  set m : ℝ := (volume K).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  refine (hbound ((ε : ℝ) / (m + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_toReal hKfin, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  simp only [ENNReal.coe_toReal]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [NNReal.coe_nonneg ε]

end AnalysisBase.BoundedVariation.StraussWhole
