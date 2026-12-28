/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.SobolevLinesPrimitive
import AnalysisBase.Sobolev.SobolevLinesFibers

/-!
# Characterization of Sobolev Functions by Absolute Continuity on Lines

This file establishes the characterization of locally $L^p$ weak derivatives ($1 \le p \le \infty$)
in terms of absolute continuity on compact intervals in dimension one and along almost every line
parallel to a coordinate axis in $\mathbb{R}^n$, following Section 4.9 of Evans and Gariepy,
*Measure Theory and Fine Properties of Functions*, revised edition (`evansgariepy2015`):

- `AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous` (Theorem 4.20, printed p. 188):
  for $1 \le p \le \infty$, a locally $L^p$ function $u : \mathbb{R} \to \mathbb{R}$ has locally
  $L^p$ weak derivative $g : \mathbb{R} \to \mathbb{R}$ if and only if $u$ agrees almost
  everywhere with a function $v$ that is absolutely continuous on every compact interval $[a, b]$
  and has classical derivative $g(t)$ at almost every $t \in \mathbb{R}$.
- `AnalysisBase.Sobolev.sobolev_restricted_to_lines` (Theorem 4.21, printed p. 189):
  for $1 \le p \le \infty$ and a coordinate index $i \in \{1, \dots, n\}$, a locally $L^p$ function
  $u : \mathbb{R}^n \to \mathbb{R}$ has locally $L^p$ weak $i$-th partial derivative
  $g : \mathbb{R}^n \to \mathbb{R}$ if and only if $u$ agrees almost everywhere with a function
  $v$ such that for almost every $x \in \mathbb{R}^n$, the line profile $t \mapsto v(x + t e_i)$
  is absolutely continuous on every compact interval $[a, b]$ with classical derivative
  $g(x + t e_i)$ at almost every $t \in \mathbb{R}$.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function
open scoped ENNReal NNReal ContDiff Topology

namespace AnalysisBase.Sobolev

open AnalysisBase.Sobolev.SobolevLines

noncomputable section


/-- **Characterization of one-dimensional Sobolev functions by absolute continuity**
(Evans and Gariepy, `evansgariepy2015`, Section 4.9, Theorem 4.20, printed p. 188):
for $1 \le p \le \infty$, a locally $L^p$ function $u : \mathbb{R} \to \mathbb{R}$ has locally $L^p$
weak derivative $g : \mathbb{R} \to \mathbb{R}$ if and only if $u$ agrees almost everywhere with a
function $v$ that is absolutely continuous on every compact interval $[a, b]$ and has classical
derivative $g(t)$ at almost every $t \in \mathbb{R}$. -/
theorem sobolev_one_variable_absolutelyContinuous {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u g : ℝ → ℝ}
    (hu : ∀ K : Set ℝ, IsCompact K → MemLp u p (volume.restrict K))
    (hg : ∀ K : Set ℝ, IsCompact K → MemLp g p (volume.restrict K)) :
    (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ t, u t * deriv φ t = -∫ t, g t * φ t) ↔
    ∃ v : ℝ → ℝ,
      u =ᵐ[volume] v ∧
      (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval v a b) ∧
      (∀ᵐ t : ℝ ∂volume, HasDerivAt v (g t) t) := by
  have hu_loc : LocallyIntegrable u volume := locallyIntegrable_of_forall_isCompact_memLp hp hu
  have hg_loc : LocallyIntegrable g volume := locallyIntegrable_of_forall_isCompact_memLp hp hg
  constructor
  · intro hweak
    let P := primitive1D g
    have hP_loc : LocallyIntegrable P volume := (continuous_primitive1D hg_loc).locallyIntegrable
    have hP_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ t, P t * deriv φ t = -∫ t, g t * φ t := fun φ hφ hφ_supp =>
      integral_mul_deriv_eq_neg_of_ac
        (absolutelyContinuousOnInterval_primitive1D hg_loc)
        (ae_hasDerivAt_primitive1D hg_loc) hφ hφ_supp
    have hw_zero : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ t, (u t - P t) * deriv φ t = 0 := by
      intro φ hφ hφ_supp
      have huφ := integrable_mul_of_locallyIntegrable hu_loc (hφ.continuous_deriv le_rfl)
        hφ_supp.deriv
      have hPφ := integrable_mul_of_locallyIntegrable hP_loc (hφ.continuous_deriv le_rfl)
        hφ_supp.deriv
      have hsub : (fun t => (u t - P t) * deriv φ t) =
          fun t => u t * deriv φ t - P t * deriv φ t := by ext t; ring
      rw [hsub, integral_sub huφ hPφ, hweak φ hφ hφ_supp, hP_weak φ hφ hφ_supp, sub_self]
    obtain ⟨c, hc⟩ := ae_eq_const_of_integral_mul_deriv_eq_zero (hu_loc.sub hP_loc) hw_zero
    refine ⟨fun t => c + P t, ?_, ?_, ?_⟩
    · filter_upwards [hc] with t ht
      simp only [Pi.sub_apply] at ht
      linarith
    · intro a b hab
      have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
        (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
      exact hconst.add (absolutelyContinuousOnInterval_primitive1D hg_loc a b hab)
    · filter_upwards [ae_hasDerivAt_primitive1D hg_loc] with t ht using ht.const_add c
  · rintro ⟨v, huv, hv_ac, hv_deriv⟩ φ hφ hφ_supp
    have hv_eq : (∫ t, u t * deriv φ t) = ∫ t, v t * deriv φ t :=
      integral_congr_ae (huv.mul EventuallyEq.rfl)
    rw [hv_eq]
    exact integral_mul_deriv_eq_neg_of_ac hv_ac hv_deriv hφ hφ_supp


/-- **Characterization of Sobolev functions by absolute continuity on lines**
(Evans and Gariepy, `evansgariepy2015`, Section 4.9, Theorem 4.21, printed p. 189):
for $1 \le p \le \infty$ and a coordinate index $i \in \{1, \dots, n\}$, a locally $L^p$ function
$u : \mathbb{R}^n \to \mathbb{R}$ has locally $L^p$ weak $i$-th partial derivative
$g : \mathbb{R}^n \to \mathbb{R}$ if and only if $u$ agrees almost everywhere with a function $v$
such that for almost every $x \in \mathbb{R}^n$, the line restriction $t \mapsto v(x + t e_i)$ is
absolutely continuous on every compact interval $[a, b]$ and has classical derivative
$g(x + t e_i)$ at almost every $t \in \mathbb{R}$. -/
theorem sobolev_restricted_to_lines {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (i : Fin n) {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → MemLp u p (volume.restrict K))
    (hg : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → MemLp g p (volume.restrict K)) :
    (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) = -∫ x, g x * φ x) ↔
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      u =ᵐ[volume] v ∧
      ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
        (∀ a b : ℝ, a ≤ b →
          AbsolutelyContinuousOnInterval
            (fun t => v (x + t • EuclideanSpace.single i (1 : ℝ))) a b) ∧
        (∀ᵐ t : ℝ ∂volume,
          HasDerivAt (fun s => v (x + s • EuclideanSpace.single i (1 : ℝ)))
            (g (x + t • EuclideanSpace.single i (1 : ℝ))) t) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    let ei : E (m + 1) := EuclideanSpace.single i (1 : ℝ)
    have hu_loc : LocallyIntegrable u volume := locallyIntegrable_of_forall_isCompact_memLp hp hu
    have hg_loc : LocallyIntegrable g volume := locallyIntegrable_of_forall_isCompact_memLp hp hg
    have hu_chart : LocallyIntegrable (u ∘ lineChart i) (volume.prod volume) :=
      locallyIntegrable_comp_lineChart i hu_loc
    have hg_chart : LocallyIntegrable (g ∘ lineChart i) (volume.prod volume) :=
      locallyIntegrable_comp_lineChart i hg_loc
    constructor
    · intro hweak
      let u_tilde := u ∘ lineChart i
      let g_tilde := g ∘ lineChart i
      let P_tilde := prodPrimitive g_tilde
      let w_tilde : ℝ × (Fin m → ℝ) → ℝ := fun z => u_tilde z - P_tilde z
      let c := fiberAvg w_tilde
      have hP_loc : LocallyIntegrable P_tilde (volume.prod volume) :=
        locallyIntegrable_prodPrimitive hg_chart
      have hw_zero : ∀ (η : ℝ → ℝ) (ψ : (Fin m → ℝ) → ℝ),
          ContDiff ℝ ∞ η → HasCompactSupport η →
          ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ∫ z, w_tilde z * (deriv η z.1 * ψ z.2) ∂(volume.prod volume) = 0 := by
        intro η ψ hη hη_supp hψ hψ_supp
        let Φ : ℝ × (Fin m → ℝ) → ℝ := fun z => η z.1 * ψ z.2
        let φ : E (m + 1) → ℝ := Φ ∘ (lineChart i).symm
        have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
        have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
        have hφ_smooth : ContDiff ℝ 1 φ :=
          ((hη1.comp contDiff_fst).mul (hψ1.comp contDiff_snd)).comp (contDiff_lineChart_symm i)
        have hφ_supp : HasCompactSupport φ :=
          (hasCompactSupport_prod_mul hη_supp hψ_supp).comp_homeomorph (lineHomeomorph i).symm
        have hφ_deriv : ∀ z : ℝ × (Fin m → ℝ),
            fderiv ℝ φ (lineChart i z) ei = deriv η z.1 * ψ z.2 := by
          intro z
          have h1 := hasDerivAt_comp_add_smul_single i hφ_smooth (lineChart i z) 0
          simp only [zero_smul, add_zero] at h1
          have h_eq_fn : (fun s : ℝ => φ (lineChart i z + s • ei)) =
              fun s : ℝ => η (z.1 + s) * ψ z.2 := by
            ext s
            change Φ ((lineChart i).symm (lineChart i (z.1, z.2) + s • ei)) = _
            rw [lineChart_add_smul_single, MeasurableEquiv.symm_apply_apply]
          rw [h_eq_fn] at h1
          have h2 : HasDerivAt (fun s : ℝ => η (z.1 + s) * ψ z.2) (deriv η z.1 * ψ z.2) 0 := by
            have h_eta : HasDerivAt η (deriv η (z.1 + 0)) (z.1 + 0) :=
              (hη1.differentiable one_ne_zero _).hasDerivAt
            have h_comp := h_eta.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add z.1)
            simpa [add_zero, mul_one] using h_comp.mul_const (ψ z.2)
          exact h1.unique h2
        have h_u_int : ∫ z, u_tilde z * (deriv η z.1 * ψ z.2) ∂(volume.prod volume) =
            ∫ x, u x * fderiv ℝ φ x ei := by
          simp_rw [← hφ_deriv]
          exact (measurePreserving_lineChart i).integral_comp
            (lineChart i).measurableEmbedding (fun x => u x * fderiv ℝ φ x ei)
        have h_g_int : ∫ z, g_tilde z * (η z.1 * ψ z.2) ∂(volume.prod volume) =
            ∫ x, g x * φ x := by
          have hφ_chart : ∀ z, η z.1 * ψ z.2 = φ (lineChart i z) := fun z => by
            change Φ z = Φ ((lineChart i).symm (lineChart i z))
            rw [MeasurableEquiv.symm_apply_apply]
          simp_rw [hφ_chart]
          exact (measurePreserving_lineChart i).integral_comp
            (lineChart i).measurableEmbedding (fun x => g x * φ x)
        have h_P_int := integral_prodPrimitive_mul_deriv hg_chart hη1 hη_supp hψ1 hψ_supp
        have hu_int := integrable_mul_prod_of_locallyIntegrable hu_chart
          (hη1.continuous_deriv le_rfl) hη_supp.deriv hψ1.continuous hψ_supp
        have hP_int := integrable_mul_prod_of_locallyIntegrable hP_loc
          (hη1.continuous_deriv le_rfl) hη_supp.deriv hψ1.continuous hψ_supp
        have h_sub : (fun z => w_tilde z * (deriv η z.1 * ψ z.2)) =
            fun z => u_tilde z * (deriv η z.1 * ψ z.2) - P_tilde z * (deriv η z.1 * ψ z.2) := by
          ext z; dsimp [w_tilde]; ring
        rw [h_sub, integral_sub hu_int hP_int, h_u_int, hweak φ hφ_smooth hφ_supp,
          h_P_int, h_g_int, sub_self]
      have hw_ae := ae_eq_fiberAvg_of_integral_deriv_mul_eq_zero (hu_chart.sub hP_loc) hw_zero
      let v : E (m + 1) → ℝ := fun x =>
        c ((lineChart i).symm x).2 + P_tilde ((lineChart i).symm x)
      refine ⟨v, ?_, ?_⟩
      · have h_pull := (measurePreserving_lineChart_symm i).quasiMeasurePreserving.ae hw_ae
        filter_upwards [h_pull] with x hx
        have hx' : u (lineChart i ((lineChart i).symm x)) - P_tilde ((lineChart i).symm x) =
            c ((lineChart i).symm x).2 := hx
        rw [MeasurableEquiv.apply_symm_apply] at hx'
        dsimp only [v]
        linarith
      · have hy_ae :=
          ((Measure.quasiMeasurePreserving_snd
              (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin m → ℝ)))).comp
            (measurePreserving_lineChart_symm i).quasiMeasurePreserving).ae
            (ae_locallyIntegrable_fiber hg_chart)
        filter_upwards [hy_ae] with x hgx_loc
        dsimp only [Function.comp_apply] at hgx_loc
        let y := ((lineChart i).symm x).2
        have hgx_shift : LocallyIntegrable (fun s : ℝ => g (x + s • ei)) volume := by
          have h_eq : (fun s : ℝ => g (x + s • ei)) = fun s : ℝ => g_tilde (x i + s, y) := by
            ext s
            dsimp [g_tilde]
            have h_symm := lineChart_symm_add_smul_single i x s
            rw [← (lineChart i).apply_symm_apply (x + s • ei), h_symm]
          rw [h_eq]
          exact locallyIntegrable_comp_add_left hgx_loc (x i)
        have hv_line : (fun t => v (x + t • ei)) =
            fun t => (c y + primitive1D (fun s => g_tilde (s, y)) (x i)) +
              primitive1D (fun s => g (x + s • ei)) t := by
          ext t
          dsimp only [v, P_tilde, prodPrimitive, g_tilde, y, Function.comp_apply]
          rw [lineChart_symm_add_smul_single i x t]
          dsimp only
          rw [primitive1D_add hgx_loc (x i) t]
          have h_g_eq : (fun s => g (lineChart i (x i + s, y))) = fun s => g (x + s • ei) := by
            ext s
            have h_symm := lineChart_symm_add_smul_single i x s
            rw [← (lineChart i).apply_symm_apply (x + s • ei), h_symm]
          rw [h_g_eq, add_assoc]
        rw [hv_line]
        refine ⟨fun a b hab => ?_, ?_⟩
        · have hconst : AbsolutelyContinuousOnInterval
              (fun _ : ℝ => c y + primitive1D (fun s => g_tilde (s, y)) (x i)) a b :=
            (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
          exact hconst.add (absolutelyContinuousOnInterval_primitive1D hgx_shift a b hab)
        · filter_upwards [ae_hasDerivAt_primitive1D hgx_shift] with t ht using ht.const_add _
    · rintro ⟨v, huv, hv_lines⟩ φ hφ hφ_supp
      have h_fderiv_cont : Continuous (fun x => fderiv ℝ φ x ei) :=
        (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have h_fderiv_supp : HasCompactSupport (fun x => fderiv ℝ φ x ei) :=
        (hφ_supp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ ei).map_zero
      have huφ : Integrable (fun x => u x * fderiv ℝ φ x ei) volume :=
        integrable_mul_of_locallyIntegrable hu_loc h_fderiv_cont h_fderiv_supp
      have hvφ : Integrable (fun x => v x * fderiv ℝ φ x ei) volume :=
        huφ.congr (huv.mul EventuallyEq.rfl)
      have hgφ : Integrable (fun x => g x * φ x) volume :=
        integrable_mul_of_locallyIntegrable hg_loc hφ.continuous hφ_supp
      have h_uv_eq : (∫ x, u x * fderiv ℝ φ x ei) = ∫ x, v x * fderiv ℝ φ x ei :=
        integral_congr_ae (huv.mul EventuallyEq.rfl)
      rw [h_uv_eq]
      have hvφ_chart : Integrable
          (fun z : ℝ × (Fin m → ℝ) => v (lineChart i z) * fderiv ℝ φ (lineChart i z) ei)
          (volume.prod volume) :=
        ((measurePreserving_lineChart i).integrable_comp_emb
          (lineChart i).measurableEmbedding).mpr hvφ
      have hgφ_chart : Integrable
          (fun z : ℝ × (Fin m → ℝ) => g (lineChart i z) * φ (lineChart i z))
          (volume.prod volume) :=
        ((measurePreserving_lineChart i).integrable_comp_emb
          (lineChart i).measurableEmbedding).mpr hgφ
      rw [← (measurePreserving_lineChart i).integral_comp
            (lineChart i).measurableEmbedding (fun x => v x * fderiv ℝ φ x ei),
          ← (measurePreserving_lineChart i).integral_comp
            (lineChart i).measurableEmbedding (fun x => g x * φ x),
          integral_prod_symm _ hvφ_chart, integral_prod_symm _ hgφ_chart, ← integral_neg]
      have hv_chart := (measurePreserving_lineChart i).quasiMeasurePreserving.ae hv_lines
      have hv_swap :=
        (Measure.measurePreserving_swap (μ := (volume : Measure (Fin m → ℝ)))
          (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hv_chart
      have hv_ae_ae := Measure.ae_ae_of_ae_prod hv_swap
      refine integral_congr_ae ?_
      filter_upwards [hv_ae_ae] with y hy
      obtain ⟨t₀, ht₀⟩ := hy.exists
      let x₀ := lineChart i (t₀, y)
      rcases ht₀ with ⟨hv_ac, hv_deriv⟩
      change ∀ a b : ℝ, a ≤ b →
        AbsolutelyContinuousOnInterval (fun t => v (x₀ + t • ei)) a b at hv_ac
      change ∀ᵐ t : ℝ ∂volume,
        HasDerivAt (fun s => v (x₀ + s • ei)) (g (x₀ + t • ei)) t at hv_deriv
      have hφ_line_smooth : ContDiff ℝ 1 (fun s : ℝ => φ (x₀ + s • ei)) :=
        hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      have hφ_line_supp : HasCompactSupport (fun s : ℝ => φ (x₀ + s • ei)) := by
        obtain ⟨R, _, hR⟩ := hφ_supp.isCompact.isBounded.subset_ball_lt 0 0
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -(R + ‖x₀‖)) (b := R + ‖x₀‖)) fun s hs => ?_
        have hx_mem : x₀ + s • ei ∈ tsupport φ := subset_tsupport _ hs
        have h_norm : ‖x₀ + s • ei‖ < R := by
          simpa [mem_ball, dist_zero_right] using hR hx_mem
        have h_ei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
        have hs_abs : |s| ≤ R + ‖x₀‖ := by
          have h1 : ‖s • ei‖ ≤ ‖x₀ + s • ei‖ + ‖x₀‖ := by
            simpa using norm_sub_le (x₀ + s • ei) x₀
          rw [norm_smul, Real.norm_eq_abs, h_ei, mul_one] at h1
          linarith
        exact abs_le.mp hs_abs
      have hφ_line_deriv : ∀ s : ℝ,
          deriv (fun r : ℝ => φ (x₀ + r • ei)) s = fderiv ℝ φ (x₀ + s • ei) ei :=
        fun s => (hasDerivAt_comp_add_smul_single i hφ x₀ s).deriv
      have hibp := integral_mul_deriv_eq_neg_of_ac hv_ac hv_deriv hφ_line_smooth hφ_line_supp
      simp_rw [hφ_line_deriv] at hibp
      have h_shift : ∀ s : ℝ, x₀ + s • ei = lineChart i (t₀ + s, y) :=
        fun s => lineChart_add_smul_single i t₀ s y
      simp_rw [h_shift] at hibp
      have h_lhs_shift : (∫ s, v (lineChart i (t₀ + s, y)) *
          fderiv ℝ φ (lineChart i (t₀ + s, y)) ei) =
          ∫ t, v (lineChart i (t, y)) * fderiv ℝ φ (lineChart i (t, y)) ei :=
        integral_add_left_eq_self
          (fun t => v (lineChart i (t, y)) * fderiv ℝ φ (lineChart i (t, y)) ei) t₀
      have h_rhs_shift : (∫ s, g (lineChart i (t₀ + s, y)) * φ (lineChart i (t₀ + s, y))) =
          ∫ t, g (lineChart i (t, y)) * φ (lineChart i (t, y)) :=
        integral_add_left_eq_self
          (fun t => g (lineChart i (t, y)) * φ (lineChart i (t, y))) t₀
      rw [← h_lhs_shift, hibp, h_rhs_shift]

end
end AnalysisBase.Sobolev
