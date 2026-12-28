/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.TestFieldCalculus
import AnalysisBase.BoundedVariation.SmoothVariationLemmas
import AnalysisBase.Lp.KolmogorovRiesz
import AnalysisBase.BoundedVariation.BVTranslationEstimates

/-! # Compactness of BV functions on boxes and locally on open sets

This module proves the **compactness theorem for `BV` functions** (Evans and Gariepy,
*Measure Theory and Fine Properties of Functions*, revised edition, §5.2.3, Theorem 5.5, p. 203)
in two forms:

* `AnalysisBase.BoundedVariation.bv_local_compactness`: on any open set `Ω ⊆ E d`, a sequence in
  `MemBV Ω` with uniformly bounded `L¹(Ω)` norm and variation has a subsequence converging in
  `L¹(K)` on every compact subset `K ⊆ Ω` to some `v ∈ MemBV Ω`, with
  `variation Ω v ≤ liminf (variation Ω (u (φ k)))`.
* `AnalysisBase.BoundedVariation.bv_box_compactness`: on an open box
  `Q = {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)}`, such a sequence has a subsequence converging
  globally in `L¹(Q)` to some `v ∈ MemBV Q`, with
  `variation Q v ≤ liminf (variation Q (u (φ k)))`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

open SmoothVariationLemmas

noncomputable section

/-! ### Local BV compactness on open sets -/

/-- **Local BV compactness on open sets** (`evansgariepy2015`, Section 5.2.3, printed p. 203).
Any sequence in `BV(Ω)` on an open set `Ω ⊆ ℝᵈ` with uniformly bounded `L¹` norm and total
variation admits a subsequence converging in `L¹(K)` on every compact subset `K ⊆ Ω` to a
limit `v ∈ BV(Ω)` whose total variation satisfies
`variation Ω v ≤ liminf (k → ∞) (variation Ω (u (φ k)))`. -/
theorem bv_local_compactness {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : ℕ → E d → ℝ} (hu : ∀ k, MemBV Ω (u k))
    (hbound : (⨆ k, (eLpNorm (u k) 1 (volume.restrict Ω) + variation Ω (u k))) < ⊤) :
    ∃ (v : E d → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      MemBV Ω v ∧
      (∀ K ⊆ Ω, IsCompact K →
        Tendsto (fun k => eLpNorm (u (φ k) - v) 1 (volume.restrict K)) atTop (𝓝 0)) ∧
      variation Ω v ≤ Filter.liminf (fun k => variation Ω (u (φ k))) atTop := by
  set S_top : ℝ≥0∞ := ⨆ k, (eLpNorm (u k) 1 (volume.restrict Ω) + variation Ω (u k))
  set C : ℝ := S_top.toReal + 1
  have hC_pos : 0 < C := by positivity
  have hC : ∀ k, eLpNorm (u k) 1 (volume.restrict Ω) + variation Ω (u k) ≤ ENNReal.ofReal C :=
    fun k => (le_iSup (fun j => eLpNorm (u j) 1 (volume.restrict Ω) + variation Ω (u j)) k).trans
      (by
        change S_top ≤ ENNReal.ofReal C
        rw [← ENNReal.ofReal_toReal hbound.ne]
        exact ENNReal.ofReal_le_ofReal (by linarith))
  choose χ hχ_reg hχ_comp hχ_supp hχ_01 hχ_K using fun m =>
    smooth_compact_cutoff_one (isCompact_openExhaustion Ω m) hΩ (openExhaustion_subset Ω m)
  have hf : ∀ m k, MemLp (fun x => χ m x * u k x) 1 volume :=
    fun m k => memLp_cutoff_mul hΩ (hχ_reg m).continuous (hχ_supp m) (hχ_01 m) (hu k).1
  set F : ℕ → ℕ → Lp ℝ 1 (volume : Measure (E d)) :=
    fun k m => (hf m k).toLp (fun x => χ m x * u k x)
  have h_comp : IsCompact (Set.pi Set.univ fun m => closure (Set.range fun k => F k m)) :=
    isCompact_univ_pi fun m =>
      isCompact_iff_totallyBounded_isComplete.mpr
        ⟨(totallyBounded_cutoff_mul hΩ (hχ_reg m) (hχ_comp m) (hχ_supp m) (hχ_01 m)
          hu hC_pos hC).closure, isClosed_closure.isComplete⟩
  obtain ⟨g, _, φ, hφ_mono, hφ_tendsto⟩ :=
    h_comp.tendsto_subseq (fun k m _ => subset_closure ⟨k, rfl⟩)
  have h_tendsto_m : ∀ m, Tendsto (fun k => F (φ k) m) atTop (𝓝 (g m)) :=
    tendsto_pi_nhds.mp hφ_tendsto
  have h_lp_m : ∀ m,
      Tendsto (fun k => eLpNorm (u (φ k) - ⇑(g m)) 1 (volume.restrict (openExhaustion Ω m)))
        atTop (𝓝 0) := fun m => by
    have h_lim : Tendsto (fun k => ENNReal.ofReal ‖F (φ k) m - g m‖) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.tendsto 0 |>.comp
        (tendsto_iff_norm_sub_tendsto_zero.mp (h_tendsto_m m))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim
      (fun _ => zero_le) (fun k => ?_)
    have h_ae : (u (φ k) - ⇑(g m)) =ᵐ[volume.restrict (openExhaustion Ω m)]
        ⇑(F (φ k) m - g m) := by
      filter_upwards [ae_restrict_mem (isCompact_openExhaustion Ω m).measurableSet,
        ae_restrict_of_ae (Lp.coeFn_sub (F (φ k) m) (g m)),
        ae_restrict_of_ae (hf m (φ k)).coeFn_toLp] with x hx hx_sub hx_toLp
      rw [Pi.sub_apply, hx_sub, Pi.sub_apply, hx_toLp, hχ_K m x hx, one_mul]
    rw [eLpNorm_congr_ae h_ae, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (F (φ k) m - g m))]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h_compat : ∀ {m n}, m ≤ n →
      ⇑(g m) =ᵐ[volume.restrict (openExhaustion Ω m)] ⇑(g n) := by
    intro m n hmn
    set μ_m := volume.restrict (openExhaustion Ω m)
    have h_zero : eLpNorm (⇑(g m) - ⇑(g n)) 1 μ_m = 0 := by
      refine le_antisymm ?_ zero_le
      have h_lim : Tendsto (fun k =>
          eLpNorm (u (φ k) - ⇑(g m)) 1 μ_m +
          eLpNorm (u (φ k) - ⇑(g n)) 1 (volume.restrict (openExhaustion Ω n))) atTop (𝓝 0) := by
        simpa using (h_lp_m m).add (h_lp_m n)
      refine ge_of_tendsto' h_lim fun k => ?_
      have h_eq : (⇑(g m) - ⇑(g n)) = (⇑(g m) - u (φ k)) + (u (φ k) - ⇑(g n)) := by
        ext x; simp
      have h_neg : (⇑(g m) - u (φ k)) = -(u (φ k) - ⇑(g m)) := by ext x; simp
      calc eLpNorm (⇑(g m) - ⇑(g n)) 1 μ_m
          ≤ eLpNorm (⇑(g m) - u (φ k)) 1 μ_m + eLpNorm (u (φ k) - ⇑(g n)) 1 μ_m := by
            rw [h_eq]; exact eLpNorm_add_le le_rfl
        _ ≤ eLpNorm (u (φ k) - ⇑(g m)) 1 μ_m +
              eLpNorm (u (φ k) - ⇑(g n)) 1 (volume.restrict (openExhaustion Ω n)) := by
            rw [h_neg, eLpNorm_neg]
            exact add_le_add le_rfl (eLpNorm_mono_measure _
              (Measure.restrict_mono (monotone_openExhaustion Ω hmn) le_rfl))
    have h_meas : AEStronglyMeasurable (⇑(g m) - ⇑(g n)) μ_m :=
      ((Lp.aestronglyMeasurable (g m)).sub (Lp.aestronglyMeasurable (g n))).restrict
    rw [eLpNorm_one_eq_lintegral_enorm h_meas, lintegral_eq_zero_iff' h_meas.enorm] at h_zero
    filter_upwards [h_zero] with x hx
    exact sub_eq_zero.mp (enorm_eq_zero.mp hx)
  classical
  set v : E d → ℝ := fun x =>
    if h : ∃ m, x ∈ openExhaustion Ω m then g (Nat.find h) x else 0
  have hv_ae : ∀ m, v =ᵐ[volume.restrict (openExhaustion Ω m)] ⇑(g m) := fun m => by
    have h_all : ∀ᵐ x ∂volume, ∀ j ∈ Finset.range (m + 1),
        x ∈ openExhaustion Ω j → g j x = g m x := by
      rw [Finset.eventually_all]
      intro j hj
      rw [← ae_restrict_iff' (isCompact_openExhaustion Ω j).measurableSet]
      exact h_compat (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    change ∀ᵐ x ∂volume.restrict (openExhaustion Ω m), v x = g m x
    rw [ae_restrict_iff' (isCompact_openExhaustion Ω m).measurableSet]
    filter_upwards [h_all] with x hx_all hx_m
    have h : ∃ n, x ∈ openExhaustion Ω n := ⟨m, hx_m⟩
    simp only [v, h, ↓reduceDIte]
    exact hx_all (Nat.find h) (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' h hx_m)))
      (Nat.find_spec h)
  have h_loc_conv : ∀ K ⊆ Ω, IsCompact K →
      Tendsto (fun k => eLpNorm (u (φ k) - v) 1 (volume.restrict K)) atTop (𝓝 0) := by
    intro K hKΩ hK
    obtain ⟨m, hm⟩ := exists_subset_openExhaustion hΩ hK hKΩ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h_lp_m m)
      (fun _ => zero_le) (fun k => ?_)
    have h_ae : (u (φ k) - v) =ᵐ[volume.restrict K] (u (φ k) - ⇑(g m)) := by
      filter_upwards [ae_mono (Measure.restrict_mono hm le_rfl) (hv_ae m)] with x hx
      simp [hx]
    rw [eLpNorm_congr_ae h_ae]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hm le_rfl)
  have hg_norm : ∀ m, eLpNorm (⇑(g m)) 1 volume ≤ ENNReal.ofReal C := fun m => by
    have h_norm_le : ‖g m‖ ≤ C := by
      refine le_of_tendsto (continuous_norm.tendsto (g m) |>.comp (h_tendsto_m m))
        (Eventually.of_forall fun k => ?_)
      change ‖F (φ k) m‖ ≤ C
      dsimp [F]
      rw [Lp.norm_toLp]
      have h_le : eLpNorm (fun x => χ m x * u (φ k) x) 1 volume ≤ ENNReal.ofReal C :=
        (eLpNorm_cutoff_mul_le hΩ (hχ_reg m).continuous (hχ_supp m) (hχ_01 m)
          (hu (φ k)).1).trans (le_self_add.trans (hC (φ k)))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le).trans
        (ENNReal.toReal_ofReal hC_pos.le).le
    rw [Lp.norm_def] at h_norm_le
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (g m))]
    exact ENNReal.ofReal_le_ofReal h_norm_le
  have hv_meas : AEStronglyMeasurable v (volume.restrict Ω) := by
    rw [← aestronglyMeasurable_indicator_iff hΩ.measurableSet]
    have h_ind_meas : ∀ m,
        AEStronglyMeasurable ((openExhaustion Ω m).indicator (⇑(g m))) volume := fun m =>
      (Lp.aestronglyMeasurable (g m)).indicator (isCompact_openExhaustion Ω m).measurableSet
    have h_ae_lim : ∀ᵐ x ∂volume,
        Tendsto (fun m => (openExhaustion Ω m).indicator (⇑(g m)) x)
          atTop (𝓝 (Ω.indicator v x)) := by
      have h_all : ∀ᵐ x ∂volume, ∀ m, x ∈ openExhaustion Ω m → v x = g m x :=
        eventually_countable_forall.mpr fun m =>
          (ae_restrict_iff' (isCompact_openExhaustion Ω m).measurableSet).mp (hv_ae m)
      filter_upwards [h_all] with x hx
      by_cases hxΩ : x ∈ Ω
      · rw [indicator_of_mem hxΩ]
        have hx_un := hxΩ
        rw [← iUnion_openExhaustion hΩ, mem_iUnion] at hx_un
        rcases hx_un with ⟨m₀, hm₀⟩
        refine tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm => ?_
        have hxm : x ∈ openExhaustion Ω m := monotone_openExhaustion Ω hm hm₀
        rw [indicator_of_mem hxm, hx m hxm]
      · have h_not : ∀ m, x ∉ openExhaustion Ω m :=
          fun m hm => hxΩ (openExhaustion_subset Ω m hm)
        simp [hxΩ, h_not]
    exact aestronglyMeasurable_of_tendsto_ae atTop h_ind_meas h_ae_lim
  have hv_int : IntegrableOn v Ω := by
    refine ⟨hv_meas, ?_⟩
    change (∫⁻ x in Ω, ‖v x‖ₑ) < ⊤
    set G : ℕ → E d → ℝ≥0∞ :=
      fun m => (openExhaustion Ω m).indicator (fun x => ‖v x‖ₑ)
    have hG_meas : ∀ m, AEMeasurable (G m) volume := fun m => by
      have h_eq : G m = fun x => ‖(openExhaustion Ω m).indicator v x‖ₑ := by
        ext x; by_cases hx : x ∈ openExhaustion Ω m <;> simp [G, hx]
      rw [h_eq]
      exact ((aestronglyMeasurable_indicator_iff
        (isCompact_openExhaustion Ω m).measurableSet).mpr
        (hv_meas.mono_set (openExhaustion_subset Ω m))).enorm
    have hG_mono : Monotone G := fun m n hmn x =>
      indicator_le_indicator_of_subset (monotone_openExhaustion Ω hmn) (fun _ => zero_le) x
    have h_supr : (fun x => ⨆ m, G m x) = Ω.indicator (fun x => ‖v x‖ₑ) := by
      ext x
      by_cases hx : x ∈ Ω
      · rw [indicator_of_mem hx]
        rw [← iUnion_openExhaustion hΩ, mem_iUnion] at hx
        rcases hx with ⟨m₀, hm₀⟩
        refine le_antisymm (iSup_le fun m => indicator_le_self _ _ x) ?_
        refine le_iSup_of_le m₀ ?_
        dsimp [G]; rw [indicator_of_mem hm₀]
      · have h_not : ∀ m, x ∉ openExhaustion Ω m :=
          fun m hm => hx (openExhaustion_subset Ω m hm)
        simp [G, hx, h_not]
    rw [← lintegral_indicator hΩ.measurableSet, ← h_supr,
      lintegral_iSup' hG_meas (ae_of_all _ fun x m n hmn => hG_mono hmn x)]
    refine (iSup_le fun m => ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
    rw [lintegral_indicator (isCompact_openExhaustion Ω m).measurableSet]
    have h_ae_norm : (fun x => ‖v x‖ₑ) =ᵐ[volume.restrict (openExhaustion Ω m)]
        fun x => ‖g m x‖ₑ := by
      filter_upwards [hv_ae m] with x hx; simp [hx]
    rw [lintegral_congr_ae h_ae_norm]
    exact (lintegral_mono_set (subset_univ _)).trans
      (by simpa [Measure.restrict_univ,
        eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable (g m))] using hg_norm m)
  have h_var_le : variation Ω v ≤ Filter.liminf (fun k => variation Ω (u (φ k))) atTop :=
    mollify_variation_lsc hΩ (fun k => hu (φ k)) hv_int.locallyIntegrableOn
      (fun K hK hKΩ => h_loc_conv K hKΩ hK)
  have h_var_lt : variation Ω v < ⊤ := by
    refine h_var_le.trans_lt ?_
    refine (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)).trans_lt
      (ENNReal.ofReal_lt_top (r := C))
    exact le_add_self.trans (hC (φ k))
  exact ⟨v, φ, hφ_mono, ⟨hv_int, h_var_lt⟩, h_loc_conv, h_var_le⟩

/-! ### Global BV compactness on open boxes -/

private theorem variation_sub_le {d : ℕ} {Ω : Set (E d)}
    {u v : E d → ℝ} (hu : IntegrableOn u Ω) (hv : IntegrableOn v Ω) :
    variation Ω (u - v) ≤ variation Ω u + variation Ω v := by
  unfold variation
  refine iSup_le fun φ => ?_
  let φ_neg : UnitField d Ω :=
    { val := -φ.val
      regular := φ.regular.neg
      compact := φ.compact.neg
      inside := (tsupport_neg φ.val).symm ▸ φ.inside
      bound := fun x => by simp [φ.bound x] }
  have h_div_neg : ∀ x, div φ_neg.val x = -div φ.val x := fun x => by
    change (∑ i : Fin d, fderiv ℝ (fun y => -φ.val y i) x (EuclideanSpace.single i 1)) =
      -∑ i : Fin d, fderiv ℝ (fun y => φ.val y i) x (EuclideanSpace.single i 1)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_neg, neg_apply]
  have hu_int : IntegrableOn (fun x => u x * div φ.val x) (tsupport φ.val) :=
    (hu.mono_set φ.inside).mul_continuousOn
      (continuous_div_of_contDiff φ.regular).continuousOn φ.compact
  have hv_int : IntegrableOn (fun x => v x * div φ.val x) (tsupport φ.val) :=
    (hv.mono_set φ.inside).mul_continuousOn
      (continuous_div_of_contDiff φ.regular).continuousOn φ.compact
  have h_eq : (∫ x in Ω, (u - v) x * div φ.val x) =
      (∫ x in Ω, u x * div φ.val x) + ∫ x in Ω, v x * div φ_neg.val x := by
    rw [mollify_pairing_compact φ (u - v), mollify_pairing_compact φ u,
      mollify_pairing_compact φ_neg v]
    change (∫ x in tsupport φ.val, (u x - v x) * div φ.val x) =
      (∫ x in tsupport φ.val, u x * div φ.val x) +
        ∫ x in tsupport (-φ.val), v x * div φ_neg.val x
    rw [tsupport_neg]
    have h_sub : (∫ x in tsupport φ.val, (u x - v x) * div φ.val x) =
        (∫ x in tsupport φ.val, u x * div φ.val x) -
          ∫ x in tsupport φ.val, v x * div φ.val x := by
      simpa [sub_mul] using integral_sub hu_int hv_int
    have h_neg : (∫ x in tsupport φ.val, v x * div φ_neg.val x) =
        -∫ x in tsupport φ.val, v x * div φ.val x := by
      simpa [h_div_neg] using integral_neg (fun x => v x * div φ.val x)
    linarith
  rw [h_eq]
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (le_iSup (fun ψ : UnitField d Ω => ENNReal.ofReal (∫ x in Ω, u x * div ψ.val x)) φ)
    (le_iSup (fun ψ : UnitField d Ω => ENNReal.ofReal (∫ x in Ω, v x * div ψ.val x)) φ_neg))

private theorem isOpen_openBox {d : ℕ} (a b : E d) :
    IsOpen {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} := by
  have h_eq : {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} =
      ⋂ i : Fin d, (fun x : E d => x i) ⁻¹' Set.Ioo (a i) (b i) := by
    ext x; simp
  rw [h_eq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private def boxPartial {d : ℕ} (a b : E d) (δ : ℝ) (S : Finset (Fin d)) : Set (E d) :=
  {x : E d | (∀ j, x j ∈ Set.Ioo (a j) (b j)) ∧ ∀ j ∈ S, x j ∈ Set.Icc (a j + δ) (b j - δ)}

private theorem measurableSet_boxPartial {d : ℕ} (a b : E d) (δ : ℝ) (S : Finset (Fin d)) :
    MeasurableSet (boxPartial a b δ S) := by
  have h_eq : boxPartial a b δ S =
      {x : E d | ∀ j, x j ∈ Set.Ioo (a j) (b j)} ∩
        ⋂ j ∈ S, (fun x : E d => x j) ⁻¹' Set.Icc (a j + δ) (b j - δ) := by
    ext x; simp [boxPartial]
  rw [h_eq]
  exact (isOpen_openBox a b).measurableSet.inter
    (isClosed_biInter fun j _ => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)).measurableSet

private theorem boxPartial_subset_openBox {d : ℕ} (a b : E d) (δ : ℝ) (S : Finset (Fin d)) :
    boxPartial a b δ S ⊆ {x : E d | ∀ j, x j ∈ Set.Ioo (a j) (b j)} :=
  fun _ hx => hx.1

private def boxShiftSet {d : ℕ} (a b : E d) (i : Fin d) (s : ℝ) : Set (E d) :=
  {x : E d | x ∈ {y : E d | ∀ j, y j ∈ Set.Ioo (a j) (b j)} ∧
    x + s • (EuclideanSpace.single i 1 : E d) ∈ {y : E d | ∀ j, y j ∈ Set.Ioo (a j) (b j)}}

private theorem isOpen_boxShiftSet {d : ℕ} (a b : E d) (i : Fin d) (s : ℝ) :
    IsOpen (boxShiftSet a b i s) :=
  (isOpen_openBox a b).inter ((isOpen_openBox a b).preimage (continuous_id.add continuous_const))

private theorem mem_openBox_of_mem_boxShiftSet {d : ℕ} {a b : E d} {i : Fin d} {s : ℝ}
    {x : E d} (hx : x ∈ boxShiftSet a b i s) {t : ℝ} (ht : t ∈ uIcc 0 s) :
    x + t • (EuclideanSpace.single i 1 : E d) ∈ {y : E d | ∀ j, y j ∈ Set.Ioo (a j) (b j)} := by
  intro j
  set e : E d := EuclideanSpace.single i 1
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst j
    have h1 : (e : E d) i = 1 := by simp [e]
    have hx_i := hx.1 i
    have hxs_i := hx.2 i
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1, mul_one] at hxs_i
    rw [h1, mul_one]
    rw [mem_Ioo] at hx_i hxs_i ⊢
    rw [mem_uIcc] at ht
    rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ <;> constructor <;> linarith
  · have h0 : (e : E d) j = 0 := by simp [e, Ne.symm hji]
    rw [h0, mul_zero, add_zero]
    exact hx.1 j

private theorem lintegral_box_shift_indicator_le {d : ℕ} {a b : E d}
    {w : E d → ℝ} (hw : MemBV {x : E d | ∀ j, x j ∈ Set.Ioo (a j) (b j)} w)
    (i : Fin d) (s : ℝ) :
    (∫⁻ x, (boxShiftSet a b i s).indicator
      (fun x => ‖w (x + s • EuclideanSpace.single i 1) - w x‖ₑ) x) ≤
      ENNReal.ofReal |s| * variation {x : E d | ∀ j, x j ∈ Set.Ioo (a j) (b j)} w := by
  rw [lintegral_indicator (isOpen_boxShiftSet a b i s).measurableSet]
  exact lintegral_shift_sub_open_le (isOpen_openBox a b) (isOpen_boxShiftSet a b i s) hw
    (fun _ hx _ ht => mem_openBox_of_mem_boxShiftSet hx ht)

private theorem aemeasurable_box_shift_indicator {d : ℕ} {a b : E d}
    {w : E d → ℝ} (hw : MemBV {x : E d | ∀ j, x j ∈ Set.Ioo (a j) (b j)} w)
    (i : Fin d) (s : ℝ) :
    AEMeasurable ((boxShiftSet a b i s).indicator
      (fun x => ‖w (x + s • EuclideanSpace.single i 1) - w x‖ₑ)) volume := by
  have hU_open := isOpen_boxShiftSet a b i s
  have hg : IntegrableOn (fun x => w (x + s • EuclideanSpace.single i 1) - w x)
      (boxShiftSet a b i s) :=
    integrableOn_shift_sub (isOpen_openBox a b) hU_open.measurableSet hw.1
      (fun _ hx _ ht => mem_openBox_of_mem_boxShiftSet hx ht)
  have h_eq : (boxShiftSet a b i s).indicator
      (fun x => ‖w (x + s • EuclideanSpace.single i 1) - w x‖ₑ) =
      fun x => ‖(boxShiftSet a b i s).indicator
        (fun x => w (x + s • EuclideanSpace.single i 1) - w x) x‖ₑ := by
    ext x; by_cases hx : x ∈ boxShiftSet a b i s <;> simp [hx]
  rw [h_eq]
  exact ((aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
    hg.aestronglyMeasurable).enorm

private theorem lintegral_boxPartial_step {d : ℕ} {a b : E d} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_small : ∀ j : Fin d, 3 * δ < b j - a j)
    {S : Finset (Fin d)} {i : Fin d} (hi : i ∉ S)
    {w : E d → ℝ} (hw : MemBV {x : E d | ∀ j, x j ∈ Set.Ioo (a j) (b j)} w) :
    (∫⁻ x in boxPartial a b δ S, ‖w x‖ₑ) ≤
      3 * (∫⁻ x in boxPartial a b δ (insert i S), ‖w x‖ₑ) +
      2 * ENNReal.ofReal δ * variation {x : E d | ∀ j, x j ∈ Set.Ioo (a j) (b j)} w := by
  set Q := {x : E d | ∀ j, x j ∈ Set.Ioo (a j) (b j)}
  set P := boxPartial a b δ S
  set P' := boxPartial a b δ (insert i S)
  set e : E d := EuclideanSpace.single i 1
  set U_pos := boxShiftSet a b i δ
  set U_neg := boxShiftSet a b i (-δ)
  set F0 : E d → ℝ≥0∞ := P'.indicator (fun x => ‖w x‖ₑ)
  set D_pos : E d → ℝ≥0∞ := U_pos.indicator (fun x => ‖w (x + δ • e) - w x‖ₑ)
  set F_pos : E d → ℝ≥0∞ := fun x => F0 (x + δ • e)
  set D_neg : E d → ℝ≥0∞ := U_neg.indicator (fun x => ‖w (x + (-δ) • e) - w x‖ₑ)
  set F_neg : E d → ℝ≥0∞ := fun x => F0 (x + (-δ) • e)
  have hP'_meas : MeasurableSet P' := measurableSet_boxPartial a b δ (insert i S)
  have hF0_meas : AEMeasurable F0 volume := by
    have h_eq : F0 = fun x => ‖P'.indicator w x‖ₑ := by
      ext x; by_cases hx : x ∈ P' <;> simp [F0, hx]
    rw [h_eq]
    have h_sub_P' := boxPartial_subset_openBox a b δ (insert i S)
    exact ((aestronglyMeasurable_indicator_iff hP'_meas).mpr
      (IntegrableOn.mono_set hw.1 h_sub_P').aestronglyMeasurable).enorm
  have hF_pos_meas : AEMeasurable F_pos volume :=
    hF0_meas.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (δ • e)).quasiMeasurePreserving
  have hF_neg_meas : AEMeasurable F_neg volume :=
    hF0_meas.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume ((-δ) • e)).quasiMeasurePreserving
  have hD_pos_meas : AEMeasurable D_pos volume := aemeasurable_box_shift_indicator hw i δ
  have hD_neg_meas : AEMeasurable D_neg volume := aemeasurable_box_shift_indicator hw i (-δ)
  have h_pt : ∀ x, P.indicator (fun x => ‖w x‖ₑ) x ≤
      (F0 x + (D_pos x + F_pos x)) + (D_neg x + F_neg x) := fun x => by
    by_cases hx : x ∈ P
    · rw [indicator_of_mem hx]
      have hx_i : a i < x i ∧ x i < b i := hx.1 i
      have h_3δ := hδ_small i
      by_cases h_left : x i < a i + δ
      · have hx_sh : x + δ • e ∈ P' := by
          refine ⟨fun j => ?_, fun j hj => ?_⟩
          · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            by_cases hji : j = i
            · subst j
              have h1 : (e : E d) i = 1 := by simp [e]
              rw [h1, mul_one, mem_Ioo]; constructor <;> linarith
            · have h0 : (e : E d) j = 0 := by simp [e, Ne.symm hji]
              rw [h0, mul_zero, add_zero]; exact hx.1 j
          · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rcases Finset.mem_insert.mp hj with rfl | hjS
            · have h1 : (e : E d) j = 1 := by simp [e]
              rw [h1, mul_one, mem_Icc]; constructor <;> linarith
            · have hji : j ≠ i := fun h => hi (h ▸ hjS)
              have h0 : (e : E d) j = 0 := by simp [e, Ne.symm hji]
              rw [h0, mul_zero, add_zero]; exact hx.2 j hjS
        have hx_U : x ∈ U_pos := ⟨hx.1, hx_sh.1⟩
        have h_tri : ‖w x‖ₑ ≤ D_pos x + F_pos x := by
          dsimp [D_pos, F_pos, F0]
          rw [indicator_of_mem hx_U, indicator_of_mem hx_sh]
          have h_eq : w x = (w x - w (x + δ • e)) + w (x + δ • e) := by ring
          conv_lhs => rw [h_eq]
          refine (enorm_add_le _ _).trans ?_
          rw [← enorm_neg (w x - w (x + δ • e)), neg_sub]
        exact h_tri.trans (le_add_self.trans le_self_add)
      · by_cases h_right : b i - δ < x i
        · have hx_sh : x + (-δ) • e ∈ P' := by
            refine ⟨fun j => ?_, fun j hj => ?_⟩
            · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              by_cases hji : j = i
              · subst j
                have h1 : (e : E d) i = 1 := by simp [e]
                rw [h1, mul_one, mem_Ioo]; constructor <;> linarith
              · have h0 : (e : E d) j = 0 := by simp [e, Ne.symm hji]
                rw [h0, mul_zero, add_zero]; exact hx.1 j
            · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              rcases Finset.mem_insert.mp hj with rfl | hjS
              · have h1 : (e : E d) j = 1 := by simp [e]
                rw [h1, mul_one, mem_Icc]; constructor <;> linarith
              · have hji : j ≠ i := fun h => hi (h ▸ hjS)
                have h0 : (e : E d) j = 0 := by simp [e, Ne.symm hji]
                rw [h0, mul_zero, add_zero]; exact hx.2 j hjS
          have hx_U : x ∈ U_neg := ⟨hx.1, hx_sh.1⟩
          have h_tri : ‖w x‖ₑ ≤ D_neg x + F_neg x := by
            dsimp [D_neg, F_neg, F0]
            rw [indicator_of_mem hx_U, indicator_of_mem hx_sh]
            have h_eq : w x = (w x - w (x + (-δ) • e)) + w (x + (-δ) • e) := by ring
            conv_lhs => rw [h_eq]
            refine (enorm_add_le _ _).trans ?_
            rw [← enorm_neg (w x - w (x + (-δ) • e)), neg_sub]
          exact h_tri.trans le_add_self
        · have hx_P' : x ∈ P' := by
            refine ⟨hx.1, fun j hj => ?_⟩
            rcases Finset.mem_insert.mp hj with rfl | hjS
            · exact ⟨not_lt.mp h_left, not_lt.mp h_right⟩
            · exact hx.2 j hjS
          have h_eq : ‖w x‖ₑ = F0 x := (indicator_of_mem hx_P' (fun x => ‖w x‖ₑ)).symm
          rw [h_eq]
          exact le_self_add.trans le_self_add
    · rw [indicator_of_notMem hx]; exact zero_le
  rw [← lintegral_indicator (measurableSet_boxPartial a b δ S)]
  have h_m1 : AEMeasurable (fun x => F0 x + (D_pos x + F_pos x)) volume :=
    hF0_meas.add (hD_pos_meas.add hF_pos_meas)
  calc (∫⁻ x, P.indicator (fun x => ‖w x‖ₑ) x)
      ≤ ∫⁻ x, ((F0 x + (D_pos x + F_pos x)) + (D_neg x + F_neg x)) := lintegral_mono h_pt
    _ = ((∫⁻ x, F0 x) + ((∫⁻ x, D_pos x) + ∫⁻ x, F_pos x)) +
          ((∫⁻ x, D_neg x) + ∫⁻ x, F_neg x) := by
        rw [lintegral_add_left' h_m1, lintegral_add_left' hF0_meas,
          lintegral_add_left' hD_pos_meas, lintegral_add_left' hD_neg_meas]
    _ = 3 * (∫⁻ x in P', ‖w x‖ₑ) + ((∫⁻ x, D_pos x) + ∫⁻ x, D_neg x) := by
        have h1 : (∫⁻ x, F_pos x) = ∫⁻ x, F0 x :=
          lintegral_add_right_eq_self F0 (δ • e)
        have h2 : (∫⁻ x, F_neg x) = ∫⁻ x, F0 x :=
          lintegral_add_right_eq_self F0 ((-δ) • e)
        have h0 : (∫⁻ x, F0 x) = ∫⁻ x in P', ‖w x‖ₑ := lintegral_indicator hP'_meas _
        rw [h1, h2, h0]
        ring
    _ ≤ 3 * (∫⁻ x in P', ‖w x‖ₑ) +
          2 * ENNReal.ofReal δ * variation Q w := by
        refine add_le_add le_rfl ?_
        have h_pos := lintegral_box_shift_indicator_le hw i δ
        have h_neg := lintegral_box_shift_indicator_le hw i (-δ)
        rw [abs_of_pos hδ_pos] at h_pos
        rw [abs_neg, abs_of_pos hδ_pos] at h_neg
        calc (∫⁻ x, D_pos x) + ∫⁻ x, D_neg x
            ≤ ENNReal.ofReal δ * variation Q w + ENNReal.ofReal δ * variation Q w :=
              add_le_add h_pos h_neg
          _ = 2 * ENNReal.ofReal δ * variation Q w := by ring

private theorem exists_lintegral_box_le_boxPartial {d : ℕ} (a b : E d) (S : Finset (Fin d)) :
    ∃ A B : ℕ, ∀ {δ : ℝ}, 0 < δ → (∀ j : Fin d, 3 * δ < b j - a j) →
      ∀ {w : E d → ℝ}, MemBV {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} w →
        (∫⁻ x in {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)}, ‖w x‖ₑ) ≤
          (A : ℝ≥0∞) * (∫⁻ x in boxPartial a b δ S, ‖w x‖ₑ) +
          (B : ℝ≥0∞) * ENNReal.ofReal δ *
            variation {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} w := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, 0, fun {δ} _ _ {w} _ => ?_⟩
    have h_eq : boxPartial a b δ ∅ = {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} := by
      ext x; simp [boxPartial]
    simp [h_eq]
  | @insert i S hi ih =>
    rcases ih with ⟨A, B, hAB⟩
    refine ⟨3 * A, 2 * A + B, fun {δ} hδ_pos hδ_small {w} hw => ?_⟩
    have h1 := hAB hδ_pos hδ_small hw
    have h2 := lintegral_boxPartial_step hδ_pos hδ_small hi hw
    calc (∫⁻ x in {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)}, ‖w x‖ₑ)
        ≤ (A : ℝ≥0∞) * (3 * (∫⁻ x in boxPartial a b δ (insert i S), ‖w x‖ₑ) +
            2 * ENNReal.ofReal δ * variation _ w) +
          (B : ℝ≥0∞) * ENNReal.ofReal δ * variation _ w :=
          h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 zero_le) le_rfl)
      _ = ((3 * A : ℕ) : ℝ≥0∞) * (∫⁻ x in boxPartial a b δ (insert i S), ‖w x‖ₑ) +
          ((2 * A + B : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ * variation _ w := by
          push_cast; ring

/-- **BV compactness on open boxes** (`evansgariepy2015`, Section 5.2.3, Theorem 5.5,
printed p. 203).
Any sequence in `BV(Q)` on an open box `Q = {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)}` with
uniformly bounded `L¹(Q)` norm and total variation admits a subsequence converging globally in
`L¹(Q)` to a limit `v ∈ BV(Q)` whose total variation satisfies
`variation Q v ≤ liminf (k → ∞) (variation Q (u (φ k)))`. -/
theorem bv_box_compactness {d : ℕ} {a b : E d}
    {u : ℕ → E d → ℝ}
    (hu : ∀ k, MemBV {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} (u k))
    (hbound : (⨆ k, (eLpNorm (u k) 1
      (volume.restrict {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)}) +
      variation {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} (u k))) < ⊤) :
    ∃ (v : E d → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      MemBV {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} v ∧
      Tendsto (fun k => eLpNorm (u (φ k) - v) 1
        (volume.restrict {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)})) atTop (𝓝 0) ∧
      variation {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} v ≤
        Filter.liminf (fun k =>
          variation {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} (u (φ k))) atTop := by
  set Q := {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)}
  have hQ_open : IsOpen Q := isOpen_openBox a b
  obtain ⟨v, φ, hφ_mono, hv, h_loc, h_var⟩ := bv_local_compactness hQ_open hu hbound
  refine ⟨v, φ, hφ_mono, hv, ?_, h_var⟩
  by_cases hab : ∀ i : Fin d, a i < b i
  · set S_top : ℝ≥0∞ := ⨆ k, (eLpNorm (u k) 1 (volume.restrict Q) + variation Q (u k))
    set C : ℝ := S_top.toReal + (variation Q v).toReal + 1
    have hC_pos : 0 < C := by positivity
    have h_var_diff : ∀ k, variation Q (u (φ k) - v) ≤ ENNReal.ofReal C := fun k => by
      have hk_le : variation Q (u (φ k)) ≤ S_top :=
        le_add_self.trans (le_iSup
          (fun j => eLpNorm (u j) 1 (volume.restrict Q) + variation Q (u j)) (φ k))
      calc variation Q (u (φ k) - v)
          ≤ variation Q (u (φ k)) + variation Q v := variation_sub_le (hu (φ k)).1 hv.1
        _ ≤ S_top + variation Q v := add_le_add hk_le le_rfl
        _ = ENNReal.ofReal (S_top.toReal + (variation Q v).toReal) := by
            rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hbound.ne, ENNReal.ofReal_toReal hv.2.ne]
        _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)
    obtain ⟨A, B, hAB⟩ := exists_lintegral_box_le_boxPartial a b Finset.univ
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top; exact ⟨0, fun _ _ => le_top⟩
    have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    have h_ex_δ0 : ∃ δ₀ > 0, ∀ j : Fin d, 3 * δ₀ < b j - a j := by
      by_cases hd : Nonempty (Fin d)
      · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j : Fin d => b j - a j)
          Finset.univ_nonempty
        refine ⟨(b j₀ - a j₀) / 4, by linarith [hab j₀], fun j => ?_⟩
        have hj := hj₀ j (Finset.mem_univ j)
        linarith [hab j₀]
      · exact ⟨1, one_pos, fun j => (hd ⟨j⟩).elim⟩
    rcases h_ex_δ0 with ⟨δ₀, hδ₀_pos, hδ₀_small⟩
    set δ : ℝ := min δ₀ ((ε.toReal / 2) / (((B : ℝ) + 1) * C))
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos (half_pos hε_real) (by positivity))
    have hδ_small : ∀ j : Fin d, 3 * δ < b j - a j := fun j => by
      have h_le : δ ≤ δ₀ := min_le_left _ _
      linarith [hδ₀_small j]
    set K_δ : Set (E d) := {x : E d | ∀ j, x j ∈ Set.Icc (a j + δ) (b j - δ)}
    have hK_δ_sub : K_δ ⊆ Q := fun x hx j =>
      ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
    have hK_δ_comp : IsCompact K_δ := by
      have h_closed : IsClosed K_δ := by
        have h_eq : K_δ = ⋂ j : Fin d, (fun x : E d => x j) ⁻¹' Set.Icc (a j + δ) (b j - δ) := by
          ext x; simp [K_δ]
        rw [h_eq]
        exact isClosed_iInter fun j => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
      have h_bdd : Bornology.IsBounded K_δ := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : E d)]
        refine ⟨∑ j : Fin d, (|a j| + |b j|), fun x hx => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have h_sum_eq : (∑ j : Fin d, x j • (EuclideanSpace.single j 1 : E d)) = x := by
          simpa using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
        calc ‖x‖ = ‖∑ j : Fin d, x j • (EuclideanSpace.single j 1 : E d)‖ := by rw [h_sum_eq]
          _ ≤ ∑ j : Fin d, ‖x j • (EuclideanSpace.single j 1 : E d)‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin d, (|a j| + |b j|) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hxj := hK_δ_sub hx j
              rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_le]
              constructor <;> linarith [le_abs_self (a j), neg_abs_le (a j),
                le_abs_self (b j), neg_abs_le (b j), hxj.1, hxj.2]
      exact Metric.isCompact_of_isClosed_isBounded h_closed h_bdd
    have h_loc_δ := ENNReal.tendsto_atTop_zero.mp (h_loc K_δ hK_δ_sub hK_δ_comp)
      (ENNReal.ofReal ((ε.toReal / 2) / ((A : ℝ) + 1)))
      (ENNReal.ofReal_pos.mpr (div_pos (half_pos hε_real) (by positivity)))
    rcases h_loc_δ with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have hw_bv : MemBV Q (u (φ k) - v) :=
      ⟨(hu (φ k)).1.sub hv.1, (variation_sub_le (hu (φ k)).1 hv.1).trans_lt
        (ENNReal.add_lt_top.mpr ⟨(hu (φ k)).2, hv.2⟩)⟩
    have h_step := hAB hδ_pos hδ_small hw_bv
    have h_sub_K : boxPartial a b δ Finset.univ ⊆ K_δ := fun x hx j => hx.2 j (Finset.mem_univ j)
    have h_I_le : (∫⁻ x in boxPartial a b δ Finset.univ, ‖(u (φ k) - v) x‖ₑ) ≤
        ENNReal.ofReal ((ε.toReal / 2) / ((A : ℝ) + 1)) := by
      calc (∫⁻ x in boxPartial a b δ Finset.univ, ‖(u (φ k) - v) x‖ₑ)
          ≤ ∫⁻ x in K_δ, ‖(u (φ k) - v) x‖ₑ := lintegral_mono_set h_sub_K
        _ = eLpNorm (u (φ k) - v) 1 (volume.restrict K_δ) :=
            (eLpNorm_one_eq_lintegral_enorm
              (IntegrableOn.mono_set hw_bv.1 hK_δ_sub).aestronglyMeasurable).symm
        _ ≤ ENNReal.ofReal ((ε.toReal / 2) / ((A : ℝ) + 1)) := hN k hk
    rw [eLpNorm_one_eq_lintegral_enorm hw_bv.1.aestronglyMeasurable]
    calc (∫⁻ x in Q, ‖(u (φ k) - v) x‖ₑ)
        ≤ (A : ℝ≥0∞) * ENNReal.ofReal ((ε.toReal / 2) / ((A : ℝ) + 1)) +
            (B : ℝ≥0∞) * ENNReal.ofReal δ * ENNReal.ofReal C := by
          refine h_step.trans (add_le_add (mul_le_mul_of_nonneg_left h_I_le zero_le) ?_)
          exact mul_le_mul_of_nonneg_left (h_var_diff k) zero_le
      _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := by
          refine add_le_add ?_ ?_
          · rw [← ENNReal.ofReal_natCast A, ← ENNReal.ofReal_mul (Nat.cast_nonneg A)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hA_le : (A : ℝ) ≤ (A : ℝ) + 1 := by linarith
            calc (A : ℝ) * (ε.toReal / 2 / ((A : ℝ) + 1))
                ≤ ((A : ℝ) + 1) * (ε.toReal / 2 / ((A : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_right hA_le (by positivity)
              _ = ε.toReal / 2 := mul_div_cancel₀ _ (by positivity)
          · rw [← ENNReal.ofReal_natCast B, ← ENNReal.ofReal_mul (Nat.cast_nonneg B),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hδ_le : δ * (((B : ℝ) + 1) * C) ≤ ε.toReal / 2 := by
              rw [← le_div_iff₀ (by positivity)]
              exact min_le_right _ _
            nlinarith [Nat.cast_nonneg (α := ℝ) B]
      _ = ε := by
          rw [← ENNReal.ofReal_add (half_pos hε_real).le (half_pos hε_real).le, add_halves,
            ENNReal.ofReal_toReal hε_top]
  · simp only [not_forall] at hab
    rcases hab with ⟨i₀, hi₀⟩
    have hQ_empty : Q = ∅ := by
      ext x
      simp only [Q, mem_ofPred, mem_empty_iff_false, iff_false, not_forall]
      refine ⟨i₀, fun hx => hi₀ (hx.1.trans hx.2)⟩
    simp [hQ_empty]

end


end AnalysisBase.BoundedVariation
