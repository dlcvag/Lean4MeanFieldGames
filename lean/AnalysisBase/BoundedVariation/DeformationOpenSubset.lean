/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationC1Field
import AnalysisBase.BoundedVariation.DeformationCutoff
import AnalysisBase.BoundedVariation.DeformationTensor

/-! # The total deformation on open subsets

The total deformation `|ε(u)|(Ω)` is a supremum of pairings with test fields, so it is monotone
and superadditive on disjoint open subsets, and a smooth cutoff multiplies it by at most `1`,
up to an `L¹` error that depends on the cutoff only (Temam and Strang, *Functions of bounded
deformation* (1980), the localization used for continuity of the trace for strict convergence).

* `SymUnitTensorField.smul`, `SymUnitTensorField.mono`, `SymUnitTensorField.disjSum`: operations on
  test fields.
* `deformationVariation_neg`, `deformationVariation_sub_le`: signs.
* `deformationVariation_mono`: monotone in the open set.
* `deformationVariation_add_le_of_disjoint`: superadditive on disjoint open subsets.
* `deformationVariation_cutoff_local_le`: the cutoff estimate localized to an open subset.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

section Fields

variable {Ω A B : Set (E d)}

/-- A test field times a scalar of modulus at most `1`. -/
def SymUnitTensorField.smul (s : ℝ) (hs : |s| ≤ 1) (Φ : SymUnitTensorField d Ω) :
    SymUnitTensorField d Ω where
  val i j x := s * Φ.val i j x
  smooth i j := contDiff_const.mul (Φ.smooth i j)
  compact i j := (Φ.compact i j).mul_left
  inside i j := (tsupport_mul_subset_right).trans (Φ.inside i j)
  symm i j := by funext x; simp [Φ.symm i j]
  bound x := by
    have h1 : ∀ i j, (s * Φ.val i j x) ^ 2 = s ^ 2 * Φ.val i j x ^ 2 := fun i j => by ring
    simp_rw [h1, ← Finset.mul_sum]
    have h2 : s ^ 2 ≤ 1 := by nlinarith [abs_nonneg s, sq_abs s]
    calc s ^ 2 * ∑ i, ∑ j, Φ.val i j x ^ 2 ≤ 1 * 1 :=
          mul_le_mul h2 (Φ.bound x) (Finset.sum_nonneg fun i _ =>
            Finset.sum_nonneg fun j _ => sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- The pairing `∫_Ω ∑ᵢⱼ uᵢ ∂ⱼΦᵢⱼ` of a field with a test field. -/
def defPair (Ω : Set (E d)) (u : E d → E d) (Φ : SymUnitTensorField d Ω) : ℝ :=
  ∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x

theorem defPair_smul (u : E d → E d) (Φ : SymUnitTensorField d Ω) {s : ℝ} (hs : |s| ≤ 1) :
    defPair Ω u (Φ.smul s hs) = s * defPair Ω u Φ := by
  unfold defPair
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [SymUnitTensorField.smul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coordDeriv_const_mul s ((Φ.smooth i j).differentiable (by simp) x)]
  ring

theorem defPair_neg_field (u : E d → E d) (Φ : SymUnitTensorField d Ω) :
    defPair Ω (fun x => -u x) Φ = defPair Ω u (Φ.smul (-1) (by simp)) := by
  rw [defPair_smul]
  unfold defPair
  rw [neg_one_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Finset.sum_neg_distrib]

/-- **The total deformation of `-u`** equals that of `u`. -/
theorem deformationVariation_neg_le (u : E d → E d) :
    deformationVariation Ω (fun x => -u x) ≤ deformationVariation Ω u := by
  refine iSup_le fun Φ => ?_
  have h := defPair_neg_field u Φ
  unfold defPair at h
  rw [h]
  exact le_deformationVariation (Φ.smul (-1) (by simp)) u

theorem deformationVariation_neg (u : E d → E d) :
    deformationVariation Ω (fun x => -u x) = deformationVariation Ω u := by
  refine le_antisymm (deformationVariation_neg_le u) ?_
  simpa using deformationVariation_neg_le (Ω := Ω) (fun x => -u x)

/-- The total deformation of a difference. -/
theorem deformationVariation_sub_le {u v : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (hv : Integrable v (volume.restrict Ω)) :
    deformationVariation Ω (fun x => u x - v x) ≤
      deformationVariation Ω u + deformationVariation Ω v := by
  have h := deformationVariation_add_le hu (show Integrable (fun x => -v x) _ from hv.neg)
  rw [deformationVariation_neg] at h
  simpa [sub_eq_add_neg] using h

/-- The zero test field. -/
instance : Nonempty (SymUnitTensorField d Ω) :=
  ⟨{ val := fun _ _ _ => 0
     smooth := fun _ _ => contDiff_const
     compact := fun _ _ => HasCompactSupport.zero
     inside := fun _ _ => by simp
     symm := fun _ _ => rfl
     bound := fun x => by simp }⟩

/-- A test field on `A ⊆ Ω` is a test field on `Ω`. -/
def SymUnitTensorField.mono (h : A ⊆ Ω) (Φ : SymUnitTensorField d A) :
    SymUnitTensorField d Ω where
  val := Φ.val
  smooth := Φ.smooth
  compact := Φ.compact
  inside i j := (Φ.inside i j).trans h
  symm := Φ.symm
  bound := Φ.bound

/-- A test field of `Ω` supported in `A` is a test field of `A`. -/
def SymUnitTensorField.restrictTo (Φ : SymUnitTensorField d Ω)
    (h : ∀ i j, tsupport (Φ.val i j) ⊆ A) : SymUnitTensorField d A where
  val := Φ.val
  smooth := Φ.smooth
  compact := Φ.compact
  inside := h
  symm := Φ.symm
  bound := Φ.bound

theorem defPair_mono (hΩ : MeasurableSet Ω) (h : A ⊆ Ω) (u : E d → E d)
    (Φ : SymUnitTensorField d A) : defPair Ω u (Φ.mono h) = defPair A u Φ := by
  unfold defPair
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ h fun x hx => ?_
  have : ∀ i j, coordDeriv (Φ.val i j) j x = 0 := fun i j =>
    coordDeriv_eq_zero_of_notMem_tsupport (fun h' => hx.2 (Φ.inside i j h')) j
  simp [SymUnitTensorField.mono, this]

/-- The total deformation is monotone in the open set. -/
theorem deformationVariation_mono (hΩ : MeasurableSet Ω) (h : A ⊆ Ω) (u : E d → E d) :
    deformationVariation A u ≤ deformationVariation Ω u := by
  refine iSup_le fun Φ => ?_
  have := defPair_mono hΩ h u Φ
  unfold defPair at this
  rw [← this]
  exact le_deformationVariation (Φ.mono h) u

/-- The sum of two test fields with supports in disjoint sets. -/
def SymUnitTensorField.disjSum (hAB : Disjoint A B) (Φ₁ Φ₂ : SymUnitTensorField d Ω)
    (h₁ : ∀ i j, tsupport (Φ₁.val i j) ⊆ A) (h₂ : ∀ i j, tsupport (Φ₂.val i j) ⊆ B) :
    SymUnitTensorField d Ω where
  val i j x := Φ₁.val i j x + Φ₂.val i j x
  smooth i j := (Φ₁.smooth i j).add (Φ₂.smooth i j)
  compact i j := (Φ₁.compact i j).add (Φ₂.compact i j)
  inside i j := (tsupport_add _ _).trans (union_subset (Φ₁.inside i j) (Φ₂.inside i j))
  symm i j := by funext x; simp [Φ₁.symm i j, Φ₂.symm i j]
  bound x := by
    by_cases hx : x ∈ A
    · have h0 : ∀ i j, Φ₂.val i j x = 0 := fun i j =>
        image_eq_zero_of_notMem_tsupport fun hm => hAB.le_bot ⟨hx, h₂ i j hm⟩
      simpa [h0] using Φ₁.bound x
    · have h0 : ∀ i j, Φ₁.val i j x = 0 := fun i j =>
        image_eq_zero_of_notMem_tsupport fun hm => hx (h₁ i j hm)
      simpa [h0] using Φ₂.bound x

theorem defPair_disjSum {u : E d → E d} (hu : Integrable u (volume.restrict Ω)) (hAB : Disjoint A B)
    (Φ₁ Φ₂ : SymUnitTensorField d Ω) (h₁ : ∀ i j, tsupport (Φ₁.val i j) ⊆ A)
    (h₂ : ∀ i j, tsupport (Φ₂.val i j) ⊆ B) :
    defPair Ω u (Φ₁.disjSum hAB Φ₂ h₁ h₂) = defPair Ω u Φ₁ + defPair Ω u Φ₂ := by
  unfold defPair
  have hi : ∀ Φ : SymUnitTensorField d Ω,
      Integrable (fun x => ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x) (volume.restrict Ω) :=
    fun Φ => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_pairing_term hu Φ i j
  rw [← integral_add (hi Φ₁) (hi Φ₂)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [SymUnitTensorField.disjSum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coordDeriv_add ((Φ₁.smooth i j).differentiable (by simp) x)
    ((Φ₂.smooth i j).differentiable (by simp) x)]
  ring

/-- A test field of `A ⊆ Ω` can be replaced by one of `Ω` supported in `A` whose pairing is the
absolute value of its pairing. -/
theorem exists_abs_field (hΩ : MeasurableSet Ω) (hA : A ⊆ Ω) (u : E d → E d)
    (Φ : SymUnitTensorField d A) :
    ∃ Ψ : SymUnitTensorField d Ω, (∀ i j, tsupport (Ψ.val i j) ⊆ A) ∧
      defPair Ω u Ψ = |defPair A u Φ| := by
  by_cases h : 0 ≤ defPair A u Φ
  · refine ⟨(Φ.mono hA).smul 1 (by simp), fun i j => ?_, ?_⟩
    · exact (tsupport_mul_subset_right).trans (Φ.inside i j)
    · rw [defPair_smul, defPair_mono hΩ hA, abs_of_nonneg h, one_mul]
  · refine ⟨(Φ.mono hA).smul (-1) (by simp), fun i j => ?_, ?_⟩
    · exact (tsupport_mul_subset_right).trans (Φ.inside i j)
    · rw [defPair_smul, defPair_mono hΩ hA, abs_of_neg (not_le.1 h)]
      ring

/-- **Superadditivity** of the total deformation on disjoint open subsets. -/
theorem deformationVariation_add_le_of_disjoint (hΩ : MeasurableSet Ω) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (hA : A ⊆ Ω) (hB : B ⊆ Ω) (hAB : Disjoint A B) :
    deformationVariation A u + deformationVariation B u ≤ deformationVariation Ω u := by
  refine ENNReal.iSup_add_iSup_le fun Φ₁ Φ₂ => ?_
  obtain ⟨Ψ₁, h₁, e₁⟩ := exists_abs_field hΩ hA u Φ₁
  obtain ⟨Ψ₂, h₂, e₂⟩ := exists_abs_field hΩ hB u Φ₂
  have h := defPair_disjSum hu hAB Ψ₁ Ψ₂ h₁ h₂
  rw [e₁, e₂] at h
  have hle := le_deformationVariation (Ψ₁.disjSum hAB Ψ₂ h₁ h₂) u
  change ENNReal.ofReal (defPair Ω u _) ≤ _ at hle
  rw [h] at hle
  calc ENNReal.ofReal (∫ x in A, ∑ i, ∑ j, u x i * coordDeriv (Φ₁.val i j) j x) +
        ENNReal.ofReal (∫ x in B, ∑ i, ∑ j, u x i * coordDeriv (Φ₂.val i j) j x)
      ≤ ENNReal.ofReal |defPair A u Φ₁| + ENNReal.ofReal |defPair B u Φ₂| :=
        add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _))
          (ENNReal.ofReal_le_ofReal (le_abs_self _))
    _ = ENNReal.ofReal (|defPair A u Φ₁| + |defPair B u Φ₂|) :=
        (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).symm
    _ ≤ _ := hle

end Fields

section Cutoff

variable {Ω B : Set (E d)}

/-- The product of a cutoff and a test field of `Ω`, a test field of `Ω`. -/
def SymUnitTensorField.cutoffIn {ζ : E d → ℝ} (hζ : IsCutoff (univ : Set (E d)) ζ)
    (Ψ : SymUnitTensorField d Ω) : SymUnitTensorField d Ω where
  val i j x := ζ x * Ψ.val i j x
  smooth i j := hζ.smooth.mul (Ψ.smooth i j)
  compact i j := (Ψ.compact i j).mul_left
  inside i j := (tsupport_mul_subset_right).trans (Ψ.inside i j)
  symm i j := by funext x; simp [Ψ.symm i j]
  bound x := by
    have h1 : ∀ i j, (ζ x * Ψ.val i j x) ^ 2 = ζ x ^ 2 * Ψ.val i j x ^ 2 := fun i j => by ring
    simp_rw [h1, ← Finset.mul_sum]
    have h2 : ζ x ^ 2 ≤ 1 := by nlinarith [hζ.nonneg x, hζ.le_one x]
    calc ζ x ^ 2 * ∑ i, ∑ j, Ψ.val i j x ^ 2 ≤ 1 * 1 :=
          mul_le_mul h2 (Ψ.bound x) (Finset.sum_nonneg fun i _ =>
            Finset.sum_nonneg fun j _ => sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Pointwise bound on the error term of the cutoff, for a test field of any open set. -/
theorem abs_cutoff_error_le' {K : ℝ} {χ : E d → ℝ} (Ψ : SymUnitTensorField d Ω) (u : E d)
    (x : E d) (hK : ∑ j, |coordDeriv χ j x| ≤ K) :
    |∑ i, ∑ j, u i * (Ψ.val i j x * coordDeriv χ j x)| ≤ d * K * ‖u‖ := by
  have hi : ∀ i : Fin d, |∑ j, u i * (Ψ.val i j x * coordDeriv χ j x)| ≤ ‖u‖ * K := fun i => by
    calc |∑ j, u i * (Ψ.val i j x * coordDeriv χ j x)|
        ≤ ∑ j, |u i * (Ψ.val i j x * coordDeriv χ j x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ‖u‖ * |coordDeriv χ j x| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_mul]
          have h1 : |u i| ≤ ‖u‖ := by simpa using PiLp.norm_apply_le u i
          have h2 := Ψ.abs_le_one i j x
          calc |u i| * (|Ψ.val i j x| * |coordDeriv χ j x|)
              ≤ ‖u‖ * (1 * |coordDeriv χ j x|) := by gcongr
            _ = ‖u‖ * |coordDeriv χ j x| := by rw [one_mul]
      _ = ‖u‖ * ∑ j, |coordDeriv χ j x| := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖u‖ * K := by gcongr
  calc |∑ i, ∑ j, u i * (Ψ.val i j x * coordDeriv χ j x)|
      ≤ ∑ i, |∑ j, u i * (Ψ.val i j x * coordDeriv χ j x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖u‖ * K := Finset.sum_le_sum fun i _ => hi i
    _ = d * K * ‖u‖ := by simp; ring

/-- **The cutoff estimate, localized.** If `ζ` is a cutoff and `tsupport ζ ∩ Ω ⊆ B ⊆ Ω`, then
`|ε(ζ u)|(Ω) ≤ |ε(u)|(B) + c ∫_Ω |u|`, with `c` depending only on `∇ζ`. -/
theorem deformationVariation_cutoff_local_le {ζ : E d → ℝ} (hζ : IsCutoff (univ : Set (E d)) ζ)
    (hΩ : MeasurableSet Ω) (hBΩ : B ⊆ Ω) (hsupp : tsupport ζ ∩ Ω ⊆ B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : E d → E d, Integrable u (volume.restrict Ω) →
      deformationVariation Ω (fun x => ζ x • u x) ≤
        deformationVariation B u + ENNReal.ofReal (c * ∫ x in Ω, ‖u x‖) := by
  obtain ⟨K, hK0, hK⟩ := hζ.exists_gradient_bound
  refine ⟨d * K, by positivity, fun u hu => ?_⟩
  have hζ1 : ContDiff ℝ 1 ζ := by simpa using contDiff_infty.1 hζ.smooth 1
  refine iSup_le fun Ψ => ?_
  set Φ := SymUnitTensorField.cutoffIn hζ Ψ with hΦ
  have hΨ1 := Ψ.contDiff_one
  have hΦB : ∀ i j, tsupport (Φ.val i j) ⊆ B := fun i j =>
    fun x hx => hsupp ⟨(tsupport_mul_subset_left) hx, Φ.inside i j hx⟩
  set g : E d → ℝ := fun x => ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x with hg
  set h : E d → ℝ := fun x => ∑ i, ∑ j, u x i * (Ψ.val i j x * coordDeriv ζ j x) with hh
  have hgi : Integrable g (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_pairing_term hu Φ i j
  have hhi : Integrable h (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrableOn_mul_of_compact (integrable_component hu i)
        ((Ψ.smooth i j).continuous.mul (continuous_coordDeriv_of_contDiff hζ1 j))
        ((hζ.compact.fderiv_apply ℝ _).mul_left)
  have hpt : ∀ x, ∑ i, ∑ j, (ζ x • u x) i * coordDeriv (Ψ.val i j) j x = g x - h x := by
    intro x
    simp only [hg, hh, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := coordDeriv_cutoff_mul hζ1 (hΨ1 i j) j x
    simp only [hΦ, SymUnitTensorField.cutoffIn, this, PiLp.smul_apply, smul_eq_mul]
    ring
  have hint : (∫ x in Ω, ∑ i, ∑ j, (ζ x • u x) i * coordDeriv (Ψ.val i j) j x) =
      (∫ x in Ω, g x) - ∫ x in Ω, h x := by
    simp_rw [hpt]
    exact integral_sub hgi hhi
  have hgB : (∫ x in Ω, g x) = defPair B u (Φ.restrictTo hΦB) := by
    rw [← defPair_mono hΩ hBΩ]
    rfl
  rw [hint, hgB]
  have hB' : ‖∫ x in Ω, h x‖ ≤ d * K * ∫ x in Ω, ‖u x‖ := by
    have := norm_integral_le_of_norm_le (μ := volume.restrict Ω) (f := h)
      (g := fun x => d * K * ‖u x‖) (hu.norm.const_mul _)
      (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using abs_cutoff_error_le' Ψ (u x) x (hK x))
    rwa [integral_const_mul] at this
  have hA : ENNReal.ofReal (defPair B u (Φ.restrictTo hΦB)) ≤ deformationVariation B u :=
    le_deformationVariation (Φ.restrictTo hΦB) u
  calc ENNReal.ofReal (defPair B u (Φ.restrictTo hΦB) - ∫ x in Ω, h x)
      = ENNReal.ofReal (defPair B u (Φ.restrictTo hΦB) + -∫ x in Ω, h x) := by
        rw [sub_eq_add_neg]
    _ ≤ ENNReal.ofReal (defPair B u (Φ.restrictTo hΦB)) + ENNReal.ofReal (-∫ x in Ω, h x) :=
        ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add hA (ENNReal.ofReal_le_ofReal
        ((neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hB')))

end Cutoff

section Exhaustion

variable {Ω : Set (E d)}

/-- **Inner regularity of the total deformation.** Every value below `|ε(u)|(Ω)` is exceeded by
`|ε(u)|` of the part of `Ω` at distance more than `δ` from the boundary, for some `δ > 0`. -/
theorem exists_lt_deformationVariation_inner (hΩ : IsOpen Ω) {u : E d → E d} {c : ℝ≥0∞}
    (hc : c < deformationVariation Ω u) :
    ∃ δ : ℝ, 0 < δ ∧
      c < deformationVariation (Ω \ Metric.cthickening δ (frontier Ω)) u := by
  obtain ⟨Φ, hΦ⟩ := lt_iSup_iff.1 hc
  set K : Set (E d) := ⋃ i, ⋃ j, tsupport (Φ.val i j) with hK
  have hKc : IsCompact K :=
    isCompact_iUnion fun i => isCompact_iUnion fun j => (Φ.compact i j).isCompact
  have hKΩ : K ⊆ Ω := iUnion_subset fun i => iUnion_subset fun j => Φ.inside i j
  have hdis : Disjoint K (frontier Ω) := by
    refine disjoint_left.2 fun x hx hxf => ?_
    rw [hΩ.frontier_eq] at hxf
    exact hxf.2 (hKΩ hx)
  obtain ⟨δ, hδ, hδd⟩ := hdis.exists_cthickenings hKc isClosed_frontier
  have hsub : ∀ i j, tsupport (Φ.val i j) ⊆ Ω \ Metric.cthickening δ (frontier Ω) := by
    intro i j x hx
    have hxK : x ∈ K := mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, hx⟩⟩
    exact ⟨hKΩ hxK, fun hxc => hδd.le_bot ⟨Metric.self_subset_cthickening _ hxK, hxc⟩⟩
  refine ⟨δ, hδ, lt_of_lt_of_le hΦ ?_⟩
  have hAΩ : Ω \ Metric.cthickening δ (frontier Ω) ⊆ Ω := sdiff_subset
  have h1 := defPair_mono hΩ.measurableSet hAΩ u (Φ.restrictTo hsub)
  have h2 : ENNReal.ofReal (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x) =
      ENNReal.ofReal (defPair _ u (Φ.restrictTo hsub)) := congrArg _ h1
  exact h2.le.trans (le_deformationVariation (Φ.restrictTo hsub) u)

/-- The part of the total deformation near the boundary is small for small `δ`. -/
theorem exists_sub_deformationVariation_inner_le (hΩ : IsOpen Ω) {u : E d → E d}
    (hfin : deformationVariation Ω u ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ deformationVariation Ω u -
      deformationVariation (Ω \ Metric.cthickening δ (frontier Ω)) u ≤ ε := by
  by_cases h : deformationVariation Ω u ≤ ε
  · exact ⟨1, one_pos, tsub_le_self.trans h⟩
  · rw [not_le] at h
    have hlt : deformationVariation Ω u - ε < deformationVariation Ω u :=
      ENNReal.sub_lt_self hfin (lt_of_le_of_lt bot_le h).ne' hε.ne'
    obtain ⟨δ, hδ, hδlt⟩ := exists_lt_deformationVariation_inner hΩ hlt
    refine ⟨δ, hδ, ?_⟩
    rw [tsub_le_iff_right]
    have := hδlt.le
    rwa [tsub_le_iff_right, add_comm] at this

end Exhaustion

end

end AnalysisBase.BoundedVariation
