/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.TestFieldCalculus

/-!
# Elementary algebraic and geometric properties of variation

This file establishes the elementary properties of the total variation and the space `BV(Ω)` from
Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(`evansgariepy2015`, Section 5.1, printed pp. 193–194):
- `variation_seminorm` (`Variation-Seminorm`): subadditivity `V_Ω(u + v) ≤ V_Ω(u) + V_Ω(v)` and
  absolute homogeneity `V_Ω(c • u) = |c| V_Ω(u)` on open sets for locally integrable functions.
- `bv_linear_space` (`BV-Linear-Space`): `BV(Ω)` is closed under addition and scalar
  multiplication.
- `variation_monotone_domain` (`Variation-Monotone-Domain`): `V_{Ω'}(u) ≤ V_Ω(u)` for open
  `Ω' ⊆ Ω`.
- `variation_translation_invariance` (`Variation-Translation-Invariance`): translation and
  reflection invariance of the variation.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

private theorem setIntegral_mul_div_eq_integral {d : ℕ} {Ω : Set (E d)}
    (u : E d → ℝ) (φ : UnitField d Ω) :
    (∫ x in Ω, u x * div φ.val x) = ∫ x, u x * div φ.val x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have hnot : x ∉ tsupport φ.val := fun h => hx (φ.inside h)
  simp [div_eq_zero_of_notMem_tsupport_field hnot]

private theorem integrableOn_mul_div {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} (hu : LocallyIntegrableOn u Ω volume) (φ : UnitField d Ω) :
    IntegrableOn (fun x => u x * div φ.val x) Ω volume := by
  let K := tsupport φ.val
  have huK : IntegrableOn u K volume :=
    (hu.mono_set φ.inside).integrableOn_isCompact φ.compact
  obtain ⟨M, hM⟩ := φ.compact.exists_bound_of_continuousOn
    (continuous_div_of_contDiff φ.regular).continuousOn
  have hK_int : IntegrableOn (fun x => u x * div φ.val x) K volume := by
    have h1 : IntegrableOn (fun x => div φ.val x * u x) K volume :=
      huK.bdd_mul (continuous_div_of_contDiff φ.regular).aestronglyMeasurable
        ((ae_restrict_mem (isClosed_tsupport _).measurableSet).mono fun x hx => hM x hx)
    exact h1.congr_fun (fun x _ => mul_comm _ _) (isClosed_tsupport _).measurableSet
  have h_ind : K.indicator (fun x => u x * div φ.val x) = fun x => u x * div φ.val x := by
    ext x
    by_cases hx : x ∈ K
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, div_eq_zero_of_notMem_tsupport_field hx, mul_zero]
  have h_glob : Integrable (fun x => u x * div φ.val x) volume := by
    rw [← h_ind]
    exact (integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr hK_int
  exact h_glob.integrableOn

private def negUnitField {d : ℕ} {Ω : Set (E d)} (φ : UnitField d Ω) : UnitField d Ω where
  val := fun x => -φ.val x
  regular := φ.regular.neg
  compact := φ.compact.neg
  inside := by
    have h : tsupport (fun x => -φ.val x) = tsupport φ.val := tsupport_neg φ.val
    rw [h]
    exact φ.inside
  bound := fun x => by simpa using φ.bound x

private theorem div_negUnitField {d : ℕ} {Ω : Set (E d)} (φ : UnitField d Ω) (x : E d) :
    div (negUnitField φ).val x = -div φ.val x := by
  simp only [div, coordDeriv, negUnitField]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_eq : (fun y : E d => (-φ.val y) i) = -(fun y : E d => φ.val y i) := rfl
  rw [h_eq, fderiv_neg, neg_apply]

private theorem variation_neg_le {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) :
    variation Ω (-u) ≤ variation Ω u := by
  refine iSup_le fun φ => ?_
  have h_eq : (∫ x in Ω, (-u) x * div φ.val x) =
      ∫ x in Ω, u x * div (negUnitField φ).val x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp
    rw [div_negUnitField, mul_neg, neg_mul]
  rw [h_eq]
  exact le_iSup (fun ψ : UnitField d Ω => ENNReal.ofReal (∫ x in Ω, u x * div ψ.val x))
    (negUnitField φ)

private theorem variation_neg {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) :
    variation Ω (-u) = variation Ω u :=
  le_antisymm (variation_neg_le Ω u) (by simpa using variation_neg_le Ω (-u))

private theorem variation_smul_nonneg {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    variation Ω (c • u) = ENNReal.ofReal c * variation Ω u := by
  unfold variation
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun φ => ?_
  have h_int : (∫ x in Ω, (c • u) x * div φ.val x) = c * ∫ x in Ω, u x * div φ.val x := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul c _
  rw [h_int, ENNReal.ofReal_mul hc]

private theorem variation_smul_eq {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) (c : ℝ) :
    variation Ω (c • u) = ENNReal.ofReal |c| * variation Ω u := by
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc, variation_smul_nonneg Ω u hc]
  · have h_neg : c • u = (-c) • (-u) := by ext x; simp
    have h_pos : 0 ≤ -c := by linarith
    rw [h_neg, variation_smul_nonneg Ω (-u) h_pos, variation_neg, abs_of_neg hc]

/-- **Seminorm properties of the variation** (`Variation-Seminorm`, `evansgariepy2015`, Section 5.1,
pp. 193–194): on an open set $\Omega \subset \mathbb{R}^d$, for locally integrable functions
$u, v \in L^1_{\mathrm{loc}}(\Omega)$ and $c \in \mathbb{R}$,
$V_\Omega(u + v) \le V_\Omega(u) + V_\Omega(v)$ and $V_\Omega(c u) = |c| V_\Omega(u)$. -/
theorem variation_seminorm {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u v : E d → ℝ} (hu : LocallyIntegrableOn u Ω volume)
    (hv : LocallyIntegrableOn v Ω volume) (c : ℝ) :
    variation Ω (u + v) ≤ variation Ω u + variation Ω v ∧
      variation Ω (c • u) = ENNReal.ofReal |c| * variation Ω u := by
  have _ := hΩ
  refine ⟨iSup_le fun φ => ?_, variation_smul_eq Ω u c⟩
  simp_rw [Pi.add_apply, add_mul]
  rw [integral_add (integrableOn_mul_div hu φ) (integrableOn_mul_div hv φ)]
  refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ ?_)
  · exact le_iSup (fun ψ : UnitField d Ω => ENNReal.ofReal (∫ x in Ω, u x * div ψ.val x)) φ
  · exact le_iSup (fun ψ : UnitField d Ω => ENNReal.ofReal (∫ x in Ω, v x * div ψ.val x)) φ

/-- **Linearity of $BV(\Omega)$** (`BV-Linear-Space`, `evansgariepy2015`, Section 5.1,
pp. 193–194): on an open set $\Omega \subset \mathbb{R}^d$, if $u, v \in BV(\Omega)$ and
$c \in \mathbb{R}$, then $u + v \in BV(\Omega)$ and $c u \in BV(\Omega)$. -/
theorem bv_linear_space {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u v : E d → ℝ} (hu : MemBV Ω u) (hv : MemBV Ω v) (c : ℝ) :
    MemBV Ω (u + v) ∧ MemBV Ω (c • u) := by
  have hu_loc : LocallyIntegrableOn u Ω volume := IntegrableOn.locallyIntegrableOn hu.1
  have hv_loc : LocallyIntegrableOn v Ω volume := IntegrableOn.locallyIntegrableOn hv.1
  obtain ⟨h_subadd, h_smul⟩ := variation_seminorm hΩ hu_loc hv_loc c
  refine ⟨⟨hu.1.add hv.1, h_subadd.trans_lt (ENNReal.add_lt_top.mpr ⟨hu.2, hv.2⟩)⟩,
    ⟨hu.1.smul c, ?_⟩⟩
  rw [h_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2

/-- **Domain monotonicity of the variation** (`Variation-Monotone-Domain`, `evansgariepy2015`,
Section 5.1, pp. 193–194): for open sets $\Omega' \subseteq \Omega \subset \mathbb{R}^d$ and
$u \in L^1(\Omega)$, $V_{\Omega'}(u) \le V_\Omega(u)$. -/
theorem variation_monotone_domain {d : ℕ} {Ω' Ω : Set (E d)}
    (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω) (hsub : Ω' ⊆ Ω)
    {u : E d → ℝ} (hu : IntegrableOn u Ω volume) :
    variation Ω' u ≤ variation Ω u := by
  have _ := hΩ'
  have _ := hΩ
  have _ := hu
  refine iSup_le fun φ => ?_
  let φ' : UnitField d Ω :=
    ⟨φ.val, φ.regular, φ.compact, φ.inside.trans hsub, φ.bound⟩
  have h_eq : (∫ x in Ω', u x * div φ.val x) = ∫ x in Ω, u x * div φ'.val x := by
    rw [setIntegral_mul_div_eq_integral u φ, setIntegral_mul_div_eq_integral u φ']
  rw [h_eq]
  exact le_iSup (fun ψ : UnitField d Ω => ENNReal.ofReal (∫ x in Ω, u x * div ψ.val x)) φ'

private theorem div_shift {d : ℕ} (ψ : E d → E d) (h x : E d) :
    div (fun y => ψ (y - h)) x = div ψ (x - h) := by
  simp only [div, coordDeriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_eq : (fun y : E d => ψ (y - h) i) = fun y => ψ (y + (-h)) i := by
    ext y; simp [sub_eq_add_neg]
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : E d => ψ y i) (x := x) (-h)
  rw [h_eq, hd, ← sub_eq_add_neg]

private theorem variation_shift_le {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) (h : E d) :
    variation ((fun x => x + h) ⁻¹' Ω) (fun x => u (x + h)) ≤ variation Ω u := by
  refine iSup_le fun φ => ?_
  let ψ_val : E d → E d := fun y => φ.val (y - h)
  have hψ_reg : ContDiff ℝ 1 ψ_val :=
    φ.regular.comp (contDiff_id.sub contDiff_const)
  have hψ_cpt : HasCompactSupport ψ_val :=
    φ.compact.comp_homeomorph (Homeomorph.subRight h)
  have hψ_in : tsupport ψ_val ⊆ Ω := by
    intro y hy
    have hy' : y ∈ tsupport (φ.val ∘ Homeomorph.subRight h) := hy
    rw [tsupport_comp_eq_preimage φ.val (Homeomorph.subRight h)] at hy'
    have hmem := φ.inside hy'
    simpa [mem_preimage, sub_add_cancel] using hmem
  have hψ_bnd : ∀ y, ‖ψ_val y‖ ≤ 1 := fun y => φ.bound (y - h)
  let ψ : UnitField d Ω := ⟨ψ_val, hψ_reg, hψ_cpt, hψ_in, hψ_bnd⟩
  have h_eq : (∫ x in (fun x => x + h) ⁻¹' Ω, u (x + h) * div φ.val x) =
      ∫ y in Ω, u y * div ψ.val y := by
    rw [setIntegral_mul_div_eq_integral _ φ, setIntegral_mul_div_eq_integral _ ψ]
    have h_div : ∀ x : E d, u (x + h) * div φ.val x = u (x + h) * div ψ.val (x + h) := fun x => by
      dsimp [ψ, ψ_val]
      rw [div_shift φ.val h (x + h), add_sub_cancel_right]
    simp_rw [h_div]
    exact integral_add_right_eq_self (μ := (volume : Measure (E d)))
      (fun y => u y * div ψ.val y) h
  rw [h_eq]
  exact le_iSup (fun χ : UnitField d Ω => ENNReal.ofReal (∫ y in Ω, u y * div χ.val y)) ψ

private theorem div_reflect {d : ℕ} {Ω : Set (E d)} (φ : UnitField d Ω) (y : E d) :
    div (fun z => -φ.val (-z)) y = div φ.val (-y) := by
  simp only [div, coordDeriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  let g : E d → ℝ := fun z => φ.val z i
  have hg_diff : Differentiable ℝ g :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp φ.regular).differentiable one_ne_zero
  have hd1 : HasFDerivAt (fun z : E d => g (-z))
      ((fderiv ℝ g (-y)).comp (-ContinuousLinearMap.id ℝ (E d))) y :=
    (hg_diff (-y)).hasFDerivAt.comp y (hasFDerivAt_id y).neg
  have hd2 : HasFDerivAt (fun z : E d => -g (-z))
      (-((fderiv ℝ g (-y)).comp (-ContinuousLinearMap.id ℝ (E d)))) y := hd1.neg
  have h_fn : (fun z : E d => (-φ.val (-z)) i) = fun z => -g (-z) := rfl
  rw [h_fn, hd2.fderiv]
  simp [g]

private theorem variation_reflect_le {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) :
    variation ((fun x => -x) ⁻¹' Ω) (fun x => u (-x)) ≤ variation Ω u := by
  refine iSup_le fun φ => ?_
  let ψ_val : E d → E d := fun y => -φ.val (-y)
  have hψ_reg : ContDiff ℝ 1 ψ_val := (φ.regular.comp contDiff_neg).neg
  have hψ_cpt : HasCompactSupport ψ_val :=
    (φ.compact.comp_homeomorph (Homeomorph.neg (E d))).neg
  have hψ_in : tsupport ψ_val ⊆ Ω := by
    intro y hy
    have h_ts : tsupport ψ_val = tsupport (φ.val ∘ Homeomorph.neg (E d)) :=
      tsupport_neg (φ.val ∘ Homeomorph.neg (E d))
    rw [h_ts, tsupport_comp_eq_preimage φ.val (Homeomorph.neg (E d))] at hy
    have hmem := φ.inside hy
    simpa [mem_preimage] using hmem
  have hψ_bnd : ∀ y, ‖ψ_val y‖ ≤ 1 := fun y => by simpa [ψ_val] using φ.bound (-y)
  let ψ : UnitField d Ω := ⟨ψ_val, hψ_reg, hψ_cpt, hψ_in, hψ_bnd⟩
  have h_eq : (∫ x in (fun x => -x) ⁻¹' Ω, u (-x) * div φ.val x) =
      ∫ y in Ω, u y * div ψ.val y := by
    rw [setIntegral_mul_div_eq_integral _ φ, setIntegral_mul_div_eq_integral _ ψ]
    have h_div : ∀ x : E d, u (-x) * div φ.val x = u (-x) * div ψ.val (-x) := fun x => by
      dsimp [ψ, ψ_val]
      rw [div_reflect φ (-x), neg_neg]
    simp_rw [h_div]
    exact MeasureTheory.integral_neg_eq_self (fun y => u y * div ψ.val y)
      (volume : Measure (E d))
  rw [h_eq]
  exact le_iSup (fun χ : UnitField d Ω => ENNReal.ofReal (∫ y in Ω, u y * div χ.val y)) ψ

/-- **Translation and reflection invariance of the variation**
(`Variation-Translation-Invariance`, `evansgariepy2015`, Section 5.1, pp. 193–194): for an open
set $\Omega \subset \mathbb{R}^d$, $u : \mathbb{R}^d \to \mathbb{R}$, and $h \in \mathbb{R}^d$,
$V_{\Omega - h}(u(\cdot + h)) = V_\Omega(u)$ and $V_{-\Omega}(u(-\,\cdot)) = V_\Omega(u)$. -/
theorem variation_translation_invariance {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (u : E d → ℝ) (h : E d) :
    variation ((fun x => x + h) ⁻¹' Ω) (fun x => u (x + h)) = variation Ω u ∧
      variation ((fun x => -x) ⁻¹' Ω) (fun x => u (-x)) = variation Ω u := by
  have _ := hΩ
  refine ⟨le_antisymm (variation_shift_le Ω u h) ?_,
    le_antisymm (variation_reflect_le Ω u) ?_⟩
  · have h_inv := variation_shift_le ((fun x => x + h) ⁻¹' Ω) (fun x => u (x + h)) (-h)
    have h_set : (fun x : E d => x + -h) ⁻¹' ((fun x => x + h) ⁻¹' Ω) = Ω := by
      ext x; simp
    have h_fn : (fun x : E d => u (x + -h + h)) = u := by
      ext x; simp
    simpa [h_set, h_fn] using h_inv
  · have h_inv := variation_reflect_le ((fun x => -x) ⁻¹' Ω) (fun x => u (-x))
    have h_set : (fun x : E d => -x) ⁻¹' ((fun x => -x) ⁻¹' Ω) = Ω := by
      ext x; simp
    have h_fn : (fun x : E d => u (- -x)) = u := by
      ext x; simp
    simpa [h_set, h_fn] using h_inv

end

end AnalysisBase.BoundedVariation
