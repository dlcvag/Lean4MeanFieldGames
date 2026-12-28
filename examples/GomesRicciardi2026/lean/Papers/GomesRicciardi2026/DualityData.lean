/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityProblems
import Papers.GomesRicciardi2026.Instances

/-!
# The linear functional `Λ` of the initial and lateral terms (paper 1144, `gap:data-spaces`)

Record: `docs/proposals/GR-DUALITY-2.md`. The affine part of the paper's `𝓕` is
`-Λ`, with `Λ v = ∫ v(0,x) m₀ dx + ∫∫ j v dx dt` (1144). The paper never says in which space this is
continuous. Here, on the Banach space `C¹(Q̄_T)` of `C¹` pairs, it is a continuous linear
functional under the **bounds of `HypothesisPositive`** (`m₀ ≤ Cd` on `Ω`, `j ≤ Cd` on the
lateral set): this is the only place where these upper bounds are used in this file.

* `lateralMeasure_compl_null`: the lateral measure `dt ⊗ dσ` lives on the lateral set;
* `lateralMeasure` and `boxMeasure` are finite;
* `Lam`: `Λ`, as a continuous linear functional, with its formula (`Lam_apply`);
* `terminalDatum`: the terminal datum `(t,x) ↦ u_T(x)` as an element of `C¹(Q̄_T)`, with the
  derivative `(0, ∇u_T)` (`ContDiffOn ℝ 1 u_T` on the closed box, `UniqueDiffOn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-! ### Measures -/

theorem measurableSet_boxOpen (a b : Point N) : MeasurableSet (boxOpen a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem isClosed_boxClosed (a b : Point N) : IsClosed (boxClosed a b) :=
  isClosed_set_pi fun _ _ => isClosed_Icc

theorem measurableSet_lateralSet (a b : Point N) (T : ℝ) : MeasurableSet (lateralSet a b T) :=
  measurableSet_Icc.prod ((isClosed_boxClosed a b).measurableSet.diff (measurableSet_boxOpen a b))

theorem lateralSet_subset (a b : Point N) (T : ℝ) : lateralSet a b T ⊆ closedCylinder a b T :=
  Set.prod_mono subset_rfl sdiff_subset

local instance faceFactor_finite (a b : Point N) (i k : Fin N) (c : ℝ) :
    IsFiniteMeasure (if k = i then Measure.dirac c else volume.restrict (Ioo (a k) (b k))) := by
  by_cases h : k = i
  · simp only [h, ite_true]; infer_instance
  · simp only [h, ite_false]; exact ⟨by simp⟩

local instance (a b : Point N) (i : Fin N) (c : ℝ) : IsFiniteMeasure (faceMeasure a b i c) := by
  unfold faceMeasure
  infer_instance

theorem boxOpen_subset (a b : Point N) : boxOpen a b ⊆ boxClosed a b :=
  Set.pi_mono fun _ _ => Ioo_subset_Icc_self

theorem isCompact_boxClosed (a b : Point N) : IsCompact (boxClosed a b) :=
  isCompact_univ_pi fun _ => isCompact_Icc

instance (a b : Point N) : IsFiniteMeasure (surfaceMeasure a b) := by
  unfold surfaceMeasure
  infer_instance

instance (a b : Point N) (T : ℝ) : IsFiniteMeasure (lateralMeasure a b T) := by
  unfold lateralMeasure
  infer_instance

/-- A face `{x_i = c}` with `c` an endpoint carries its measure inside the boundary. -/
theorem faceMeasure_compl_null (a b : Point N) (i : Fin N) {c : ℝ} (hc : c ∈ Icc (a i) (b i))
    (hc' : c ∉ Ioo (a i) (b i)) :
    faceMeasure a b i c (boxClosed a b \ boxOpen a b)ᶜ = 0 := by
  classical
  set S : Set (Point N) := Set.pi univ (fun k => if k = i then {c} else Ioo (a k) (b k)) with hS
  have hSsub : S ⊆ boxClosed a b \ boxOpen a b := by
    intro x hx
    have hx' : ∀ k, x k ∈ (if k = i then {c} else Ioo (a k) (b k)) := fun k => hx k (mem_univ k)
    refine ⟨fun k _ => ?_, fun hopen => ?_⟩
    · by_cases hk : k = i
      · have := hx' k; simp only [hk, ite_true, mem_singleton_iff] at this
        subst hk; rw [this]; exact hc
      · have := hx' k; simp only [hk, ite_false] at this; exact Ioo_subset_Icc_self this
    · have h1 := hopen i (mem_univ i)
      have h2 := hx' i
      simp only [ite_true, mem_singleton_iff] at h2
      rw [h2] at h1; exact hc' h1
  have hSm : MeasurableSet S :=
    MeasurableSet.univ_pi fun k => by split_ifs <;> simp [measurableSet_Ioo]
  have hfull : faceMeasure a b i c S = faceMeasure a b i c univ := by
    unfold faceMeasure
    rw [hS, Measure.pi_pi, Measure.pi_univ]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · simp [hk]
    · simp only [hk, ite_false]
      rw [Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioo, inter_self]
  have hSc : faceMeasure a b i c Sᶜ = 0 := by
    rw [measure_compl hSm (measure_ne_top _ _), hfull]; simp
  exact measure_mono_null (compl_subset_compl.mpr hSsub) hSc

theorem surfaceMeasure_compl_null (a b : Point N) (hab : ∀ i, a i ≤ b i) :
    surfaceMeasure a b (boxClosed a b \ boxOpen a b)ᶜ = 0 := by
  unfold surfaceMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.add_apply, faceMeasure_compl_null a b i ⟨le_rfl, hab i⟩ (fun h => lt_irrefl _ h.1),
    faceMeasure_compl_null a b i ⟨hab i, le_rfl⟩ (fun h => lt_irrefl _ h.2), add_zero]

/-- The lateral measure `dt ⊗ dσ` lives on the lateral set `[0,T] × ∂Ω`. -/
theorem lateralMeasure_compl_null (a b : Point N) (T : ℝ) (hab : ∀ i, a i ≤ b i) :
    lateralMeasure a b T (lateralSet a b T)ᶜ = 0 := by
  have hsub : (lateralSet a b T)ᶜ ⊆
      (Ioo 0 T)ᶜ ×ˢ (univ : Set (Point N)) ∪ (univ : Set ℝ) ×ˢ (boxClosed a b \ boxOpen a b)ᶜ := by
    intro z hz
    by_contra hcon
    simp only [mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and, not_or,
      not_not] at hcon
    exact hz ⟨Ioo_subset_Icc_self hcon.1, hcon.2⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · unfold lateralMeasure
    rw [Measure.prod_prod]
    simp [Measure.restrict_apply measurableSet_Ioo.compl]
  · unfold lateralMeasure
    rw [Measure.prod_prod, surfaceMeasure_compl_null a b hab]
    simp

theorem ae_lateralSet (a b : Point N) (T : ℝ) (hab : ∀ i, a i ≤ b i) :
    ∀ᵐ z ∂(lateralMeasure a b T), z ∈ lateralSet a b T := by
  have := (measure_eq_zero_iff_ae_notMem.mp (lateralMeasure_compl_null a b T hab))
  filter_upwards [this] with z hz using not_not.mp hz

theorem ae_boxOpen (a b : Point N) : ∀ᵐ x ∂(boxMeasure a b), x ∈ boxOpen a b :=
  ae_restrict_mem (measurableSet_boxOpen a b)

/-! ### The values of a `C¹` pair -/

theorem C1Cyl.val_of_mem (v : C1Cyl a b T) {z : SpaceTime N} (hz : z ∈ closedCylinder a b T) :
    v.val z = v.1.1 ⟨z, hz⟩ := extendByZero_of_mem _ _ hz

theorem C1Cyl.continuousOn_val (v : C1Cyl a b T) : ContinuousOn v.val (closedCylinder a b T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (closedCylinder a b T).domRestrict v.val = v.1.1 := by
    funext z; exact C1Cyl.val_of_mem v z.2
  rw [this]; exact v.1.1.continuous

theorem C1Cyl.abs_val_le (v : C1Cyl a b T) {z : SpaceTime N} (hz : z ∈ closedCylinder a b T) :
    |v.val z| ≤ ‖v‖ := by
  rw [C1Cyl.val_of_mem v hz, ← Real.norm_eq_abs]
  calc ‖v.1.1 ⟨z, hz⟩‖ ≤ ‖v.1.1‖ := v.1.1.norm_coe_le_norm _
    _ ≤ ‖v.1‖ := norm_fst_le v.1
    _ = ‖v‖ := rfl

theorem C1Cyl.val_add (v w : C1Cyl a b T) (z : SpaceTime N) :
    (v + w).val z = v.val z + w.val z := by
  by_cases hz : z ∈ closedCylinder a b T <;> simp [C1Cyl.val, extendByZero, hz]

theorem C1Cyl.val_smul (c : ℝ) (v : C1Cyl a b T) (z : SpaceTime N) :
    (c • v).val z = c * v.val z := by
  by_cases hz : z ∈ closedCylinder a b T <;> simp [C1Cyl.val, extendByZero, hz]

/-! ### The functional `Λ` -/

/-- The value of `Λ`: `∫ v(0,x) m₀ dx + ∫∫ j v dx dt`. -/
def lamFun (a b : Point N) (T : ℝ) (m0 : Point N → ℝ) (j : SpaceTime N → ℝ)
    (v : C1Cyl a b T) : ℝ :=
  (∫ x, v.val (0, x) * m0 x ∂(boxMeasure a b)) + ∫ z, j z * v.val z ∂(lateralMeasure a b T)

section Lam

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)

include hp hpos

theorem lam_integrable_init (v : C1Cyl a b T) :
    Integrable (fun x => v.val (0, x) * m0 x) (boxMeasure a b) := by
  have hmeas : AEStronglyMeasurable (fun x => v.val (0, x) * m0 x) (boxMeasure a b) := by
    refine ContinuousOn.aestronglyMeasurable (s := boxOpen a b) ?_ (measurableSet_boxOpen a b)
    refine ContinuousOn.mul ?_ hp.m0_continuous
    refine (v.continuousOn_val.comp (continuous_const.prodMk continuous_id).continuousOn ?_)
    intro x hx
    exact ⟨⟨le_rfl, hp.time_pos.le⟩, fun i _ => Ioo_subset_Icc_self (hx i (mem_univ i))⟩
  refine Integrable.of_bound hmeas (‖v‖ * Cd) ?_
  filter_upwards [ae_boxOpen a b] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  have h0 : |v.val (0, x)| ≤ ‖v‖ := v.abs_val_le
    ⟨⟨le_rfl, hp.time_pos.le⟩, fun i _ => Ioo_subset_Icc_self (hx i (mem_univ i))⟩
  have h1 : |m0 x| ≤ Cd := by
    rw [abs_of_nonneg (hp.m0_nonneg x hx)]; exact (hpos.m0_bounds x hx).2
  exact mul_le_mul h0 h1 (abs_nonneg _) (norm_nonneg _)

theorem lam_integrable_lateral (v : C1Cyl a b T) :
    Integrable (fun z => j z * v.val z) (lateralMeasure a b T) := by
  have hab : ∀ i, a i ≤ b i := fun i => (hp.box_nondeg i).le
  have hmeas : AEStronglyMeasurable (fun z => j z * v.val z) (lateralMeasure a b T) := by
    have h := ContinuousOn.aestronglyMeasurable (μ := lateralMeasure a b T)
      (hp.j_continuous.mul (v.continuousOn_val.mono (lateralSet_subset a b T)))
      (measurableSet_lateralSet a b T)
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_lateralSet a b T hab)] at h
  refine Integrable.of_bound hmeas (‖v‖ * Cd) ?_
  filter_upwards [ae_lateralSet a b T hab] with z hz
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  have h0 : |v.val z| ≤ ‖v‖ := v.abs_val_le (lateralSet_subset a b T hz)
  have h1 : |j z| ≤ Cd := by
    rw [abs_of_nonneg (hp.j_nonneg z hz)]; exact (hpos.j_bounds z hz).2
  exact mul_le_mul h0 h1 (abs_nonneg _) (norm_nonneg _)

/-- **`Λ` is a continuous linear functional on `C¹(Q̄_T)`** (1144; `gap:data-spaces`), with the
formula `Λ v = ∫ v(0,x) m₀ dx + ∫∫ j v dx dt`. It uses `m₀ ≤ Cd` and `j ≤ Cd` from
`HypothesisPositive`, and nothing else beyond `Hypothesis`. -/
theorem exists_Lam :
    ∃ Λ : StrongDual ℝ (C1Cyl a b T), ∀ v, Λ v = lamFun a b T m0 j v := by
  have hab : ∀ i, a i ≤ b i := fun i => (hp.box_nondeg i).le
  have hadd : ∀ v w : C1Cyl a b T, lamFun a b T m0 j (v + w) =
      lamFun a b T m0 j v + lamFun a b T m0 j w := by
    intro v w
    unfold lamFun
    have e1 : (fun x => (v + w).val (0, x) * m0 x) =
        fun x => v.val (0, x) * m0 x + w.val (0, x) * m0 x := by
      funext x; rw [C1Cyl.val_add, add_mul]
    have e2 : (fun z => j z * (v + w).val z) = fun z => j z * v.val z + j z * w.val z := by
      funext z; rw [C1Cyl.val_add, mul_add]
    rw [e1, e2, integral_add (lam_integrable_init hp hpos v) (lam_integrable_init hp hpos w),
      integral_add (lam_integrable_lateral hp hpos v) (lam_integrable_lateral hp hpos w)]
    ring
  have hsmul : ∀ (c : ℝ) (v : C1Cyl a b T),
      lamFun a b T m0 j (c • v) = c * lamFun a b T m0 j v := by
    intro c v
    unfold lamFun
    have e1 : (fun x => (c • v).val (0, x) * m0 x) = fun x => c * (v.val (0, x) * m0 x) := by
      funext x; rw [C1Cyl.val_smul, mul_assoc]
    have e2 : (fun z => j z * (c • v).val z) = fun z => c * (j z * v.val z) := by
      funext z; rw [C1Cyl.val_smul]; ring
    rw [e1, e2, integral_const_mul, integral_const_mul]; ring
  set B : ℝ := Cd * (boxMeasure a b).real univ + Cd * (lateralMeasure a b T).real univ with hB
  have hbound : ∀ v : C1Cyl a b T, ‖lamFun a b T m0 j v‖ ≤ B * ‖v‖ := by
    intro v
    have h1 : ‖∫ x, v.val (0, x) * m0 x ∂(boxMeasure a b)‖ ≤
        (‖v‖ * Cd) * (boxMeasure a b).real univ := by
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards [ae_boxOpen a b] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have h0 : |v.val (0, x)| ≤ ‖v‖ := v.abs_val_le
        ⟨⟨le_rfl, hp.time_pos.le⟩, fun i _ => Ioo_subset_Icc_self (hx i (mem_univ i))⟩
      have h1 : |m0 x| ≤ Cd := by
        rw [abs_of_nonneg (hp.m0_nonneg x hx)]; exact (hpos.m0_bounds x hx).2
      exact mul_le_mul h0 h1 (abs_nonneg _) (norm_nonneg _)
    have h2 : ‖∫ z, j z * v.val z ∂(lateralMeasure a b T)‖ ≤
        (‖v‖ * Cd) * (lateralMeasure a b T).real univ := by
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards [ae_lateralSet a b T hab] with z hz
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      have h0 : |v.val z| ≤ ‖v‖ := v.abs_val_le (lateralSet_subset a b T hz)
      have h1 : |j z| ≤ Cd := by
        rw [abs_of_nonneg (hp.j_nonneg z hz)]; exact (hpos.j_bounds z hz).2
      exact mul_le_mul h0 h1 (abs_nonneg _) (norm_nonneg _)
    calc ‖lamFun a b T m0 j v‖ ≤ _ := norm_add_le _ _
      _ ≤ (‖v‖ * Cd) * (boxMeasure a b).real univ +
          (‖v‖ * Cd) * (lateralMeasure a b T).real univ := add_le_add h1 h2
      _ = B * ‖v‖ := by rw [hB]; ring
  refine ⟨LinearMap.mkContinuous
    { toFun := lamFun a b T m0 j, map_add' := hadd, map_smul' := hsmul } B hbound, fun v => rfl⟩

end Lam

/-! ### The terminal datum as an element of `C¹(Q̄_T)` -/

theorem isOpen_boxOpen (a b : Point N) : IsOpen (boxOpen a b) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

theorem interior_boxClosed (a b : Point N) : interior (boxClosed a b) = boxOpen a b := by
  unfold boxClosed boxOpen
  rw [interior_pi_set Set.finite_univ]
  simp

theorem uniqueDiffOn_boxClosed (hab : ∀ i, a i < b i) : UniqueDiffOn ℝ (boxClosed a b) :=
  UniqueDiffOn.univ_pi fun i => uniqueDiffOn_Icc (hab i)

theorem interior_closedCylinder (a b : Point N) (T : ℝ) :
    interior (closedCylinder a b T) = Ioo 0 T ×ˢ boxOpen a b := by
  unfold closedCylinder
  rw [interior_prod_eq, interior_boxClosed, interior_Icc]

section Terminal

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)

include hp

/-- **The terminal datum** (1144, the function `v(t,x) = u_T(x)`): there is an element `x₀` of
`C¹(Q̄_T)` with value `u_T(x)` on the closed cylinder, time derivative `0`, and spatial gradient
`∇u_T` in the open cylinder. -/
theorem exists_terminalDatum : ∃ x₀ : C1Cyl a b T,
    (∀ z ∈ closedCylinder a b T, x₀.val z = uT z.2) ∧
    (∀ z ∈ closedCylinder a b T, x₀.dt z = 0) ∧
    (∀ z ∈ cylinder a b T, x₀.grad z = gradField uT z.2) := by
  classical
  have hU : UniqueDiffOn ℝ (boxClosed a b) := uniqueDiffOn_boxClosed hp.box_nondeg
  have hmemB : ∀ z : CylK a b T, z.1.2 ∈ boxClosed a b := fun z => (show z.1 ∈ _ from z.2).2
  set D : Point N → (Point N →L[ℝ] ℝ) := fderivWithin ℝ uT (boxClosed a b) with hD
  have hDc : ContinuousOn D (boxClosed a b) := hp.uT_c1.continuousOn_fderivWithin hU le_rfl
  let v : C(CylK a b T, ℝ) :=
    ⟨fun z => uT z.1.2, hp.uT_c1.continuousOn.comp_continuous
      (continuous_snd.comp continuous_subtype_val) hmemB⟩
  let sn : (Point N →L[ℝ] ℝ) →L[ℝ] (SpaceTime N →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (SpaceTime N) (Point N) ℝ).flip (ContinuousLinearMap.snd ℝ ℝ _)
  let d : C(CylK a b T, SpaceTime N →L[ℝ] ℝ) :=
    ⟨fun z => sn (D z.1.2), sn.continuous.comp
      (hDc.comp_continuous (continuous_snd.comp continuous_subtype_val) hmemB)⟩
  have hpair : IsC1Pair (closedCylinder a b T) (v, d) := by
    intro y hy
    rw [interior_closedCylinder] at hy
    have hyK : y ∈ closedCylinder a b T := cylinder_subset_closedCylinder a b T hy
    have hxo : y.2 ∈ boxOpen a b := hy.2
    have hnhB : boxClosed a b ∈ 𝓝 y.2 :=
      mem_of_superset ((isOpen_boxOpen a b).mem_nhds hxo) (boxOpen_subset a b)
    have hdiff : HasFDerivAt uT (D y.2) y.2 :=
      ((hp.uT_c1.differentiableOn (by norm_num)) y.2
        (boxOpen_subset a b hxo)).hasFDerivWithinAt.hasFDerivAt
        hnhB
    have hKn : closedCylinder a b T ∈ 𝓝 y := by
      rw [← interior_closedCylinder] at hy
      exact mem_interior_iff_mem_nhds.mp hy
    have hcomp : HasFDerivAt (fun z : SpaceTime N => uT z.2) (sn (D y.2)) y := by
      have := hdiff.comp y (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
      exact this
    have heq : extendByZero (closedCylinder a b T) (v, d).1 =ᶠ[𝓝 y]
        fun z : SpaceTime N => uT z.2 := by
      filter_upwards [hKn] with z hz
      exact extendByZero_of_mem _ _ hz
    have hder : extendDeriv (closedCylinder a b T) (v, d).2 y = sn (D y.2) := by
      simp [extendDeriv, hyK, d]
    rw [hder]
    exact hcomp.congr_of_eventuallyEq heq
  refine ⟨⟨(v, d), hpair⟩, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact extendByZero_of_mem _ _ hz
  · have hd : C1Cyl.der (⟨(v, d), hpair⟩ : C1Cyl a b T) z = sn (D z.2) := by
      simp [C1Cyl.der, extendDeriv, hz, d]
    simp [C1Cyl.dt, hd, sn]
  · have hd : C1Cyl.der (⟨(v, d), hpair⟩ : C1Cyl a b T) z = sn (D z.2) := by
      simp [C1Cyl.der, extendDeriv, cylinder_subset_closedCylinder a b T hz, d]
    funext i
    have hxo : z.2 ∈ boxOpen a b := hz.2
    have hnhB : boxClosed a b ∈ 𝓝 z.2 :=
      mem_of_superset ((isOpen_boxOpen a b).mem_nhds hxo) (boxOpen_subset a b)
    simp [C1Cyl.grad, hd, sn, gradField, hD, fderivWithin_of_mem_nhds hnhB]

end Terminal

end GomesRicciardiChallenge
end
