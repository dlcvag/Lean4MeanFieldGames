/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.Sobolev.OpenWeakSobolev

/-! # Elementary properties of bounded deformation

Following Temam, *Mathematical Problems in Plasticity*, Chapter II, §1:

* `deformationVariation_congr_ae`: the total deformation depends only on the class of `u`.
* `deformationVariation_lowerSemicontinuous`: lower semicontinuity under `L¹(Ω)` convergence.
* `deformationVariation_le_lintegral_sym`, `deformationVariation_le_lintegral_grad`:
  a field with an integrable weak gradient `G` has `|ε(u)|(Ω) ≤ ∫_Ω |(G + Gᵀ)/2| ≤ ∫_Ω |G|`,
  so `W^{1,1}(Ω; ℝ^d) ⊆ BD(Ω)`.
* `deformationVariation_le_sum_variation`: `|ε(u)|(Ω) ≤ ∑ᵢ |Duᵢ|(Ω)`, so `BV ⊆ BD`.
* `deformationVariation_rigid`: rigid displacements have zero deformation.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-! ### Test-field calculus -/

theorem SymUnitTensorField.contDiff_one {Ω : Set (E d)} (Φ : SymUnitTensorField d Ω)
    (i j : Fin d) : ContDiff ℝ 1 (Φ.val i j) := by
  simpa using contDiff_infty.1 (Φ.smooth i j) 1

theorem SmoothTest.contDiff_one {Ω : Set (E d)} (φ : SmoothTest d Ω) : ContDiff ℝ 1 φ.val := by
  simpa using contDiff_infty.1 φ.smooth 1

/-- A component of a symmetric unit tensor field is a smooth test. -/
def SymUnitTensorField.test {Ω : Set (E d)} (Φ : SymUnitTensorField d Ω) (i j : Fin d) :
    SmoothTest d Ω :=
  ⟨Φ.val i j, Φ.smooth i j, Φ.compact i j, Φ.inside i j⟩

theorem continuous_coordDeriv_of_contDiff {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin d) :
    Continuous (coordDeriv f j) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem SymUnitTensorField.abs_le_one {Ω : Set (E d)} (Φ : SymUnitTensorField d Ω)
    (i j : Fin d) (x : E d) : |Φ.val i j x| ≤ 1 := by
  have h1 : Φ.val i j x ^ 2 ≤ ∑ k, Φ.val i k x ^ 2 :=
    Finset.single_le_sum (f := fun k => Φ.val i k x ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)
  have h2 : ∑ k, Φ.val i k x ^ 2 ≤ ∑ l, ∑ k, Φ.val l k x ^ 2 :=
    Finset.single_le_sum (f := fun l => ∑ k, Φ.val l k x ^ 2)
      (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h := (h1.trans h2).trans (Φ.bound x)
  have : |Φ.val i j x| ^ 2 ≤ 1 := by rwa [sq_abs]
  nlinarith [abs_nonneg (Φ.val i j x)]

/-- A function integrable on `Ω` times a continuous compactly supported function. -/
theorem integrableOn_mul_of_compact {Ω : Set (E d)} {f g : E d → ℝ}
    (hf : Integrable f (volume.restrict Ω)) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => f x * g x) (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
  exact hf.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hC)

theorem integrable_component {Ω : Set (E d)} {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (i : Fin d) :
    Integrable (fun x => u x i) (volume.restrict Ω) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu

/-- Each term of a tensor pairing is integrable on `Ω`. -/
theorem integrable_pairing_term {Ω : Set (E d)} {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (Φ : SymUnitTensorField d Ω) (i j : Fin d) :
    Integrable (fun x => u x i * coordDeriv (Φ.val i j) j x) (volume.restrict Ω) :=
  integrableOn_mul_of_compact (integrable_component hu i)
    (continuous_coordDeriv_of_contDiff (Φ.contDiff_one i j) j)
    ((Φ.compact i j).fderiv_apply ℝ _)

/-- The tensor pairing splits into its terms. -/
theorem integral_pairing_eq_sum {Ω : Set (E d)} {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (Φ : SymUnitTensorField d Ω) :
    (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x) =
      ∑ i, ∑ j, ∫ x in Ω, u x i * coordDeriv (Φ.val i j) j x := by
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_pairing_term hu Φ i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_pairing_term hu Φ i j]

/-! ### Invariance and lower semicontinuity -/

/-- The total deformation depends only on the almost-everywhere class of `u` on `Ω`. -/
theorem deformationVariation_congr_ae {Ω : Set (E d)} {u v : E d → E d}
    (h : u =ᵐ[volume.restrict Ω] v) : deformationVariation Ω u = deformationVariation Ω v := by
  unfold deformationVariation
  congr 1
  funext Φ
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp [hx]

private theorem tendsto_pairing {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : ℕ → E d → E d} {v : E d → E d}
    (hu : ∀ n, Integrable (u n) (volume.restrict Ω)) (hv : Integrable v (volume.restrict Ω))
    (hconv : Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict Ω)) atTop (𝓝 0))
    (Φ : SymUnitTensorField d Ω) :
    Tendsto (fun n => ∫ x in Ω, ∑ i, ∑ j, u n x i * coordDeriv (Φ.val i j) j x) atTop
      (𝓝 (∫ x in Ω, ∑ i, ∑ j, v x i * coordDeriv (Φ.val i j) j x)) := by
  simp_rw [integral_pairing_eq_sum (hu _) Φ, integral_pairing_eq_sum hv Φ]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have hci (n : ℕ) : eLpNorm ((fun x => u n x i) - fun x => v x i) 1 (volume.restrict Ω) ≤
      eLpNorm (u n - v) 1 (volume.restrict Ω) := by
    refine eLpNorm_mono (((integrable_component (hu n) i).sub
      (integrable_component hv i)).aestronglyMeasurable) fun x => ?_
    simpa using PiLp.norm_apply_le (u n x - v x) i
  have hc : Tendsto (fun n => eLpNorm ((fun x => u n x i) - fun x => v x i) 1
      (volume.restrict Ω)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => zero_le) hci
  exact AnalysisBase.Sobolev.OpenWeak.tendsto_setIntegral_mul_of_tendsto_eLpNorm (μ := volume)
    hΩ le_rfl
    (fun n => IntegrableOn.locallyIntegrableOn (integrable_component (hu n) i))
    (IntegrableOn.locallyIntegrableOn (integrable_component hv i)) hc
    (continuous_coordDeriv_of_contDiff (Φ.contDiff_one i j) j)
    ((Φ.compact i j).fderiv_apply ℝ _)
    ((tsupport_fderiv_apply_subset ℝ _).trans (Φ.inside i j))

/-- **Lower semicontinuity of the total deformation** under `L¹(Ω)` convergence. -/
theorem deformationVariation_lowerSemicontinuous {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : ℕ → E d → E d} {v : E d → E d}
    (hu : ∀ n, Integrable (u n) (volume.restrict Ω)) (hv : Integrable v (volume.restrict Ω))
    (hconv : Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict Ω)) atTop (𝓝 0)) :
    deformationVariation Ω v ≤ Filter.liminf (fun n => deformationVariation Ω (u n)) atTop := by
  unfold deformationVariation
  apply iSup_le
  intro Φ
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_pairing hΩ hu hv hconv Φ)
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => le_iSup
    (fun Ψ : SymUnitTensorField d Ω =>
      ENNReal.ofReal (∫ x in Ω, ∑ i, ∑ j, u n x i * coordDeriv (Ψ.val i j) j x)) Φ)

/-! ### Sobolev fields -/

private theorem abs_sum_mul_le (a b : Fin d → Fin d → ℝ) (hb : ∑ i, ∑ j, b i j ^ 2 ≤ 1) :
    |∑ i, ∑ j, a i j * b i j| ≤ √(∑ i, ∑ j, a i j ^ 2) := by
  have key : ∀ c : Fin d → Fin d → ℝ, ∑ i, ∑ j, c i j * b i j ≤
      √(∑ i, ∑ j, c i j ^ 2) := by
    intro c
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
      (fun p => c p.1 p.2) (fun p => b p.1 p.2)
    simp only [Finset.univ_product_univ.symm, Finset.sum_product] at h
    calc ∑ i, ∑ j, c i j * b i j ≤ √(∑ i, ∑ j, c i j ^ 2) * √(∑ i, ∑ j, b i j ^ 2) := h
      _ ≤ √(∑ i, ∑ j, c i j ^ 2) * 1 := by
          gcongr
          exact Real.sqrt_le_one.mpr hb
      _ = _ := mul_one _
  rw [abs_le]
  constructor
  · have h := key (fun i j => -a i j)
    simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at h
    linarith
  · exact key a

private theorem sum_mul_sym (G b : Fin d → Fin d → ℝ) (hb : ∀ i j, b i j = b j i) :
    ∑ i, ∑ j, G i j * b i j = ∑ i, ∑ j, (G i j + G j i) / 2 * b i j := by
  have h : ∑ i, ∑ j, G j i * b i j = ∑ i, ∑ j, G i j * b i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hb]
  have e : ∑ i, ∑ j, (G i j + G j i) / 2 * b i j =
      (∑ i, ∑ j, G i j * b i j + ∑ i, ∑ j, G j i * b i j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, h]
  ring

/-- **Sobolev fields have bounded deformation.** If `G i j` is an integrable weak derivative
`∂ⱼuᵢ` on `Ω`, then `|ε(u)|(Ω) ≤ ∫_Ω |(G + Gᵀ)/2|`, with the Frobenius norm. -/
theorem deformationVariation_le_lintegral_sym {Ω : Set (E d)} {u : E d → E d}
    {G : Fin d → Fin d → E d → ℝ} (hu : Integrable u (volume.restrict Ω))
    (hG : ∀ i j, Integrable (G i j) (volume.restrict Ω))
    (hweak : ∀ φ : SmoothTest d Ω, ∀ i j,
      (∫ x in Ω, u x i * coordDeriv φ.val j x) = -∫ x in Ω, G i j x * φ.val x) :
    deformationVariation Ω u ≤
      ∫⁻ x in Ω, ENNReal.ofReal (√(∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2)) := by
  unfold deformationVariation
  apply iSup_le
  intro Φ
  have hGΦ (i j : Fin d) : Integrable (fun x => G i j x * Φ.val i j x) (volume.restrict Ω) :=
    integrableOn_mul_of_compact (hG i j) (Φ.contDiff_one i j).continuous (Φ.compact i j)
  have heq : (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x) =
      ∫ x in Ω, -(∑ i, ∑ j, G i j x * Φ.val i j x) := by
    rw [integral_pairing_eq_sum hu Φ, integral_neg,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hGΦ i j,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hGΦ i j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact hweak (Φ.test i j) i j
  rw [heq]
  calc ENNReal.ofReal (∫ x in Ω, -(∑ i, ∑ j, G i j x * Φ.val i j x))
      ≤ ‖∫ x in Ω, -(∑ i, ∑ j, G i j x * Φ.val i j x)‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ x in Ω, ‖-(∑ i, ∑ j, G i j x * Φ.val i j x)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ _ := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [enorm_neg, Real.enorm_eq_ofReal_abs]
        apply ENNReal.ofReal_le_ofReal
        rw [sum_mul_sym (fun i j => G i j x) (fun i j => Φ.val i j x)
          (fun i j => by rw [Φ.symm i j])]
        exact abs_sum_mul_le _ _ (Φ.bound x)

/-- **`W^{1,1}(Ω; ℝ^d) ⊆ BD(Ω)`**, with `|ε(u)|(Ω) ≤ ∫_Ω |∇u|` (Frobenius norm). -/
theorem deformationVariation_le_lintegral_grad {Ω : Set (E d)} {u : E d → E d}
    {G : Fin d → Fin d → E d → ℝ} (hu : Integrable u (volume.restrict Ω))
    (hG : ∀ i j, Integrable (G i j) (volume.restrict Ω))
    (hweak : ∀ φ : SmoothTest d Ω, ∀ i j,
      (∫ x in Ω, u x i * coordDeriv φ.val j x) = -∫ x in Ω, G i j x * φ.val x) :
    deformationVariation Ω u ≤ ∫⁻ x in Ω, ENNReal.ofReal (√(∑ i, ∑ j, G i j x ^ 2)) := by
  refine (deformationVariation_le_lintegral_sym hu hG hweak).trans (lintegral_mono fun x => ?_)
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have h1 : ∀ i j, ((G i j x + G j i x) / 2) ^ 2 ≤ (G i j x ^ 2 + G j i x ^ 2) / 2 :=
    fun i j => by nlinarith [sq_nonneg (G i j x - G j i x)]
  have h2 : ∑ i, ∑ j, G j i x ^ 2 = ∑ i, ∑ j, G i j x ^ 2 := Finset.sum_comm
  calc ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2
      ≤ ∑ i, ∑ j, (G i j x ^ 2 + G j i x ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = (∑ i, ∑ j, G i j x ^ 2 + ∑ i, ∑ j, G j i x ^ 2) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ = ∑ i, ∑ j, G i j x ^ 2 := by rw [h2]; ring

/-- `W^{1,1}(Ω; ℝ^d) ⊆ BD(Ω)`: a field with integrable weak gradient has bounded deformation. -/
theorem memBD_of_weakGradient {Ω : Set (E d)} {u : E d → E d}
    {G : Fin d → Fin d → E d → ℝ} (hu : Integrable u (volume.restrict Ω))
    (hG : ∀ i j, Integrable (G i j) (volume.restrict Ω))
    (hweak : ∀ φ : SmoothTest d Ω, ∀ i j,
      (∫ x in Ω, u x i * coordDeriv φ.val j x) = -∫ x in Ω, G i j x * φ.val x) :
    MemBD Ω u := by
  refine ⟨hu, (deformationVariation_le_lintegral_grad hu hG hweak).trans_lt ?_⟩
  have hint : Integrable (fun x => ∑ i, ∑ j, |G i j x|) (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hG i j).abs
  refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
    hint.lintegral_lt_top
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)]
  have hsq : ∀ (s : Finset (Fin d)) (f : Fin d → ℝ), (∀ k, 0 ≤ f k) →
      ∑ k ∈ s, f k ^ 2 ≤ (∑ k ∈ s, f k) ^ 2 := fun s f hf =>
    Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => hf k
  calc ∑ i, ∑ j, G i j x ^ 2 = ∑ i, ∑ j, |G i j x| ^ 2 := by simp [sq_abs]
    _ ≤ ∑ i, (∑ j, |G i j x|) ^ 2 :=
        Finset.sum_le_sum fun i _ => hsq _ _ fun j => abs_nonneg _
    _ ≤ (∑ i, ∑ j, |G i j x|) ^ 2 :=
        hsq _ _ fun i => Finset.sum_nonneg fun j _ => abs_nonneg _

/-! ### Fields of bounded variation -/

private theorem ofReal_sum_le (s : Finset (Fin d)) (f : Fin d → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.ofReal_add_le).trans (add_le_add le_rfl ih)

private theorem tsupport_row_subset {Ω : Set (E d)} (Φ : SymUnitTensorField d Ω) (i : Fin d) :
    tsupport (fun x => WithLp.toLp 2 (fun k => Φ.val i k x) : E d → E d) ⊆
      ⋃ k, tsupport (Φ.val i k) := by
  refine closure_minimal ?_ (isClosed_iUnion_of_finite fun k => isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  simp only [mem_iUnion, not_exists] at hn
  have h0 : ∀ k, Φ.val i k x = 0 := fun k => image_eq_zero_of_notMem_tsupport (hn k)
  ext k
  simp [h0]

/-- The `i`th row of a symmetric unit tensor field, as a unit vector test field. -/
noncomputable def SymUnitTensorField.row {Ω : Set (E d)} (Φ : SymUnitTensorField d Ω)
    (i : Fin d) : UnitField d Ω where
  val x := WithLp.toLp 2 (fun k => Φ.val i k x)
  regular := contDiff_piLp' (p := 2) fun k => Φ.contDiff_one i k
  compact := IsCompact.of_isClosed_subset (isCompact_iUnion fun k => Φ.compact i k)
    (isClosed_tsupport _) (tsupport_row_subset Φ i)
  inside := (tsupport_row_subset Φ i).trans (iUnion_subset fun k => Φ.inside i k)
  bound x := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    have h : ∑ k, Φ.val i k x ^ 2 ≤ ∑ l, ∑ k, Φ.val l k x ^ 2 :=
      Finset.single_le_sum (f := fun l => ∑ k, Φ.val l k x ^ 2)
        (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
    simpa using h.trans (Φ.bound x)

theorem SymUnitTensorField.div_row {Ω : Set (E d)} (Φ : SymUnitTensorField d Ω) (i : Fin d)
    (x : E d) : div (Φ.row i).val x = ∑ j, coordDeriv (Φ.val i j) j x := rfl

/-- **`BV ⊆ BD`.** The total deformation is at most the sum of the variations of the
components. -/
theorem deformationVariation_le_sum_variation {Ω : Set (E d)} {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) :
    deformationVariation Ω u ≤ ∑ i, variation Ω (fun x => u x i) := by
  unfold deformationVariation
  apply iSup_le
  intro Φ
  have hrow (i : Fin d) : (∫ x in Ω, u x i * div (Φ.row i).val x) =
      ∑ j, ∫ x in Ω, u x i * coordDeriv (Φ.val i j) j x := by
    simp_rw [Φ.div_row, Finset.mul_sum]
    exact integral_finsetSum _ fun j _ => integrable_pairing_term hu Φ i j
  rw [integral_pairing_eq_sum hu Φ]
  simp_rw [← hrow]
  refine (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact le_iSup (fun ψ : UnitField d Ω =>
    ENNReal.ofReal (∫ x in Ω, u x i * div ψ.val x)) (Φ.row i)

/-- A field whose components are BV has bounded deformation. -/
theorem memBD_of_memBV {Ω : Set (E d)} {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (hbv : ∀ i, MemBV Ω (fun x => u x i)) :
    MemBD Ω u :=
  ⟨hu, (deformationVariation_le_sum_variation hu).trans_lt
    (ENNReal.sum_lt_top.mpr fun i _ => (hbv i).2)⟩

/-! ### Rigid displacements -/

/-- **Rigid displacements have zero deformation** on every open set. -/
theorem deformationVariation_rigid {Ω : Set (E d)} {r : E d → E d} (hr : IsRigidMotion r) :
    deformationVariation Ω r = 0 := by
  obtain ⟨a, B, hB, hrB⟩ := hr
  have hrf : r = fun x => a + B x := funext hrB
  subst hrf
  refine le_antisymm (iSup_le fun Φ => ?_) zero_le
  set b : Fin d → Fin d → ℝ := fun i j => B (EuclideanSpace.single j 1) i with hb
  have hcomp (i : Fin d) : (fun x => (a + B x) i) =
      fun x => a i + (EuclideanSpace.proj (𝕜 := ℝ) i ∘L B) x := by
    funext x; simp
  have hdiff (i : Fin d) : Differentiable ℝ (fun x => (a + B x) i) := by
    rw [hcomp]; fun_prop
  have hderiv (i j : Fin d) (x : E d) :
      fderiv ℝ (fun x => (a + B x) i) x (EuclideanSpace.single j 1) = b i j := by
    rw [hcomp, fderiv_const_add, ContinuousLinearMap.fderiv]; simp [hb]
  have hcont (i : Fin d) : Continuous (fun x => (a + B x) i) := (hdiff i).continuous
  have hterm (i j : Fin d) : (∫ x in Ω, (a + B x) i * coordDeriv (Φ.val i j) j x) =
      -(b i j * ∫ x in Ω, Φ.val i j x) := by
    have hs : tsupport (Φ.val i j) ⊆ Ω := Φ.inside i j
    have hcd : Continuous (coordDeriv (Φ.val i j) j) :=
      continuous_coordDeriv_of_contDiff (Φ.contDiff_one i j) j
    have hcc : HasCompactSupport (coordDeriv (Φ.val i j) j) := (Φ.compact i j).fderiv_apply ℝ _
    set f : E d → ℝ := fun x => (a + B x) i with hf
    have hfd : ∀ x, fderiv ℝ f x (EuclideanSpace.single j 1) = b i j := hderiv i j
    have h1 : Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single j 1) * Φ.val i j x) := by
      simp_rw [hfd]
      exact ((Φ.contDiff_one i j).continuous.integrable_of_hasCompactSupport
        (Φ.compact i j)).const_mul _
    have h2 : Integrable (fun x => f x * fderiv ℝ (Φ.val i j) x (EuclideanSpace.single j 1)) :=
      ((hcont i).mul hcd).integrable_of_hasCompactSupport hcc.mul_left
    have h3 : Integrable (fun x => f x * Φ.val i j x) :=
      ((hcont i).mul (Φ.contDiff_one i j).continuous).integrable_of_hasCompactSupport
        (Φ.compact i j).mul_left
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun x _ => hdiff i x) (fun x _ => (Φ.contDiff_one i j).differentiable (by simp) x)
    simp_rw [hfd] at hibp
    rw [integral_const_mul] at hibp
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact hibp
    · intro x hx
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
    · intro x hx
      have : x ∉ tsupport (coordDeriv (Φ.val i j) j) :=
        fun h => hx (hs ((tsupport_fderiv_apply_subset ℝ _) h))
      simp [image_eq_zero_of_notMem_tsupport this]
  have hint (i j : Fin d) :
      Integrable (fun x => (a + B x) i * coordDeriv (Φ.val i j) j x) (volume.restrict Ω) :=
    (((hcont i).mul (continuous_coordDeriv_of_contDiff (Φ.contDiff_one i j) j))
      |>.integrable_of_hasCompactSupport ((Φ.compact i j).fderiv_apply ℝ _).mul_left).restrict
  have hskew (i j : Fin d) : b i j = -b j i := by
    have h := hB (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    simpa [hb, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] using h
  have hsum : (∑ i, ∑ j, b i j * ∫ x in Ω, Φ.val i j x) = 0 := by
    have h1 : (∑ i, ∑ j, b i j * ∫ x in Ω, Φ.val i j x) =
        ∑ i, ∑ j, b j i * ∫ x in Ω, Φ.val j i x := Finset.sum_comm
    have h2 : (∑ i, ∑ j, b j i * ∫ x in Ω, Φ.val j i x) =
        -(∑ i, ∑ j, b i j * ∫ x in Ω, Φ.val i j x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hskew j i, Φ.symm j i]; ring
    linarith
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp_rw [fun i => integral_finsetSum (μ := volume.restrict Ω) Finset.univ
    (fun j _ => hint i j), hterm, Finset.sum_neg_distrib, hsum]
  simp

end AnalysisBase.BoundedVariation

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-! ### Behaviour evidence for the definitions -/

/-- A rigid displacement has bounded deformation on every bounded set. In particular nonzero
constant fields are BD on the unit ball, so `MemBD` admits nonzero fields. -/
theorem memBD_rigid_of_isBounded {Ω : Set (E d)} (hb : Bornology.IsBounded Ω)
    {r : E d → E d} (hr : IsRigidMotion r) : MemBD Ω r := by
  obtain ⟨a, B, _, hrB⟩ := hr
  have hc : Continuous r := by
    rw [show r = fun x => a + B x from funext hrB]; fun_prop
  refine ⟨?_, by rw [deformationVariation_rigid ⟨a, B, ‹_›, hrB⟩]; exact ENNReal.zero_lt_top⟩
  exact (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem isRigidMotion_const (a : E d) : IsRigidMotion (fun _ : E d => a) :=
  ⟨a, 0, by simp, by simp⟩

/-- The zero family of measures is the symmetric gradient of the zero field on every set. -/
theorem hasBDDerivative_zero (Ω : Set (E d)) :
    HasBDDerivative Ω (0 : E d → E d) (fun _ _ => 0) := by
  refine ⟨integrable_zero _ _ _, fun _ _ => rfl, fun _ _ => by simp, fun _ _ => by simp,
    fun φ i j => ⟨by simp, by simp⟩⟩

end AnalysisBase.BoundedVariation
