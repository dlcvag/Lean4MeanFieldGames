/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.Generator

/-! # The second-order operator of an Itô diffusion

Elementary facts about the operator `L` of (7.3.3) in Øksendal, *Stochastic Differential
Equations*,
`L f(x) = ∑_i b_i(x) ∂_i f(x) + ½ ∑_{i,j} (σ σᵀ)_{ij}(x) ∂_ij f(x)`,
for coefficients with the Lipschitz condition (7.1.5) and a `C²` function `f`.

## Main results

* `AnalysisBase.Stochastic.continuous_of_lipschitz`: Lipschitz coefficients are continuous.
* `AnalysisBase.Stochastic.exists_forall_abs_le_of_mem_tsupport`: continuous coefficients are
  bounded on the support of `f`, if it is compact.
* `AnalysisBase.Stochastic.continuous_diffusionOperator`: `L f` is continuous.
* `AnalysisBase.Stochastic.hasCompactSupport_diffusionOperator`: `L f` has compact support if `f`
  has.
* `AnalysisBase.Stochastic.diffusionOperator_congr`: `L f(x)` depends only on `f` near `x`.
* `AnalysisBase.Stochastic.exists_contDiff_hasCompactSupport_eventuallyEq`: a `C²` function on an
  open set agrees near a compact subset with a `C²` function with compact support. -/

open scoped NNReal Topology

namespace AnalysisBase.Stochastic

variable {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **The Lipschitz condition (7.1.5) gives continuity** of the coefficients `b` and `σ`. -/
theorem continuous_of_lipschitz {D : ℝ}
    (hD : ∀ x y, ‖b x - b y‖ + Real.sqrt (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) ≤ D * ‖x - y‖) :
    Continuous b ∧ ∀ i j, Continuous fun x ↦ σ x i j := by
  refine ⟨(LipschitzWith.of_dist_le' (K := D) fun x y ↦ ?_).continuous,
    fun i j ↦ (LipschitzWith.of_dist_le' (K := D) fun x y ↦ ?_).continuous⟩
  · rw [dist_eq_norm, dist_eq_norm]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hD x y)
  · rw [Real.dist_eq, dist_eq_norm]
    refine (Real.abs_le_sqrt ?_).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (hD x y))
    exact (Finset.single_le_sum (f := fun j ↦ (σ x i j - σ y i j) ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ j, (σ x i j - σ y i j) ^ 2)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- **Continuous coefficients are bounded on the support of `f`**, if it is compact. -/
theorem exists_forall_abs_le_of_mem_tsupport (hb : Continuous b)
    (hσ : ∀ i j, Continuous fun x ↦ σ x i j) (hfc : HasCompactSupport f) :
    ∃ C, ∀ y ∈ tsupport f, (∀ i, |b y i| ≤ C) ∧ ∀ i l, |σ y i l| ≤ C := by
  have hc : Continuous fun y ↦ ‖b y‖ + ∑ i, ∑ l, |σ y i l| :=
    hb.norm.add (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun l _ ↦ (hσ i l).abs)
  obtain ⟨C, hC⟩ := hfc.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun y hy ↦ ?_⟩
  have h : ‖b y‖ + ∑ i, ∑ l, |σ y i l| ≤ C := (le_abs_self _).trans (hC y hy)
  have h0 : 0 ≤ ∑ i, ∑ l, |σ y i l| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨fun i ↦ ?_, fun i l ↦ ?_⟩
  · have h1 : |b y i| ≤ ‖b y‖ := PiLp.norm_apply_le (b y) i
    linarith
  · have h1 : |σ y i l| ≤ ∑ i, ∑ l, |σ y i l| :=
      (Finset.single_le_sum (f := fun l ↦ |σ y i l|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun i ↦ ∑ l, |σ y i l|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    linarith [norm_nonneg (b y)]

/-- **`L f` is continuous** (for (7.3.3)), if the coefficients are and `f` is `C²`. -/
theorem continuous_diffusionOperator (hb : Continuous b) (hσ : ∀ i j, Continuous fun x ↦ σ x i j)
    (hf : ContDiff ℝ 2 f) : Continuous (diffusionOperator b σ f) := by
  have h1 : ∀ i, ContDiff ℝ 1 fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) := fun i ↦
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hbi : ∀ i, Continuous fun x ↦ b x i := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp hb
  unfold diffusionOperator
  refine (continuous_finsetSum _ fun i _ ↦ (hbi i).mul (h1 i).continuous).add
    ((continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_finsetSum _ fun l _ ↦ (hσ i l).mul (hσ j l)).mul ?_).div_const 2)
  exact ((h1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- **`L f` vanishes off the support of `f`.** -/
theorem diffusionOperator_eq_zero_of_notMem_tsupport {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ tsupport f) : diffusionOperator b σ f x = 0 := by
  have h1 : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ hx
  have h2 : ∀ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x = 0 := fun i ↦
    fderiv_of_notMem_tsupport ℝ fun h ↦ hx (tsupport_fderiv_apply_subset ℝ _ h)
  simp [diffusionOperator, h1, h2]

/-- **`L f` has compact support** if `f` has. -/
theorem hasCompactSupport_diffusionOperator (hfc : HasCompactSupport f) :
    HasCompactSupport (diffusionOperator b σ f) :=
  HasCompactSupport.intro hfc.isCompact fun _ hx ↦
    diffusionOperator_eq_zero_of_notMem_tsupport hx

/-- **`L f(x)` depends only on `f` near `x`.** -/
theorem diffusionOperator_congr {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : g =ᶠ[𝓝 x] f) : diffusionOperator b σ g x = diffusionOperator b σ f x := by
  have h2 : ∀ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x := fun i ↦ by
    have h3 : (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) :=
      (h.fderiv (𝕜 := ℝ)).mono fun y hy ↦ by simp only [hy]
    exact h3.fderiv_eq
  simp only [diffusionOperator, h.fderiv_eq, h2]

/-- **Localization of a `C²` function**: if `f` is `C²` on an open set `U` and `K ⊆ U` is compact,
there is a `C²` function with compact support that agrees with `f` near every point of `K`. -/
theorem exists_contDiff_hasCompactSupport_eventuallyEq {K U : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 2 f U) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      ∀ y ∈ K, g =ᶠ[𝓝 y] f := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  -- a smooth cut-off that is `1` near `K` and vanishes off `L`
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) (n := 2) hK.isClosed hKL
  refine ⟨fun y ↦ χ y * f y, contDiff_iff_contDiffAt.2 fun y ↦ ?_,
    HasCompactSupport.intro hL fun z hz ↦ by rw [hχ0 z hz, zero_mul], fun y hy ↦ ?_⟩
  · by_cases hy : y ∈ U
    · exact χ.contMDiff.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hy))
    · have h0 : (fun z ↦ χ z * f z) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h ↦ hy (hLU h)] with z hz
        rw [hχ0 z hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · exact (eventually_nhdsSet_iff_forall.1 hχ1 y hy).mono fun z hz ↦ by simp only [hz, one_mul]

end AnalysisBase.Stochastic
