/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusVectorCalculus
import AnalysisBase.Convex.TraceSquareInequalities

/-!
# Smooth displacement convexity on the periodic cell

Let `m > 0` and `v` be `C^∞` on `I × ℝᵈ`, integer-periodic in space, and let them solve the
continuity equation `∂ₜ m + div (m v) = 0` on `I × ℝᵈ`. For `U` of class `C³` on `(0, ∞)` put
`P(r) = r U'(r) - U(r)` and consider `𝒰(t) = ∫_{(0,1]^d} U (m t x) dx`.

* `PDEBase.FokkerPlanck.deriv_integral_comp_density`: `𝒰'(t) = - ∫ P(m) div v`.
* `PDEBase.FokkerPlanck.deriv2_integral_comp_density`:
  `𝒰''(t) = ∫ (P(m) tr (Dv)² + (m P'(m) - P(m)) (div v)² + P'(m) Dm · a)`, with `a = D_t v`.
* `PDEBase.FokkerPlanck.mccann_convex_geodesic`: McCann's criterion. If `P ≥ 0`,
  `m P' ≥ (1 - 1/d) P`, `Dv` is symmetric and `a = 0`, then `𝒰` is convex on `I`.

The calculus is that of `AnalysisBase.Domains.TorusVectorCalculus`, and the pointwise trace bound
is `AnalysisBase.Convex.mccann_matrix_trace_nonneg`. The total mass `∫ m = 1` is not needed.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace PDEBase.FokkerPlanck

open AnalysisBase.Domains

section Helpers

variable {d : ℕ}

private theorem continuous_partialDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin d) : Continuous (partialDeriv i f) :=
  (hf.continuous_fderiv (by decide)).clm_apply continuous_const

private theorem continuous_jac_entry {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (hv : ContDiff ℝ 1 (v t)) (i j : Fin d) : Continuous (fun x => jac v t x i j) :=
  continuous_partialDeriv (contDiff_coord hv i) j

private theorem trace_jac (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (jac v t x).trace = divVec (v t) x := by
  simp [Matrix.trace, Matrix.diag, jac, divVec]

private theorem isPeriodic_comp_scalar {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsPeriodic f)
    (P : ℝ → ℝ) : IsPeriodic (fun x => P (f x)) := fun k x => by simp only [hf k x]

end Helpers

section Setting

variable {d : ℕ} {I : Set ℝ} {m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem comp_contDiffOn_one {U : ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hU : ContDiffOn ℝ n U (Ioi 0))
    (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))
    (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x) :
    ContDiffOn ℝ 1 (Function.uncurry (fun τ x => U (m τ x))) (I ×ˢ univ) :=
  (hU.of_le hn).comp (hm.of_le (by simp)) (fun p hp => hm_pos p.1 hp.1 p.2)

/-- The first derivative `𝒰'(t) = - ∫ P(m) div v`, stated for a density `m` and a field `v`
that are `C^∞`, periodic, with `m > 0` and the continuity equation. -/
theorem deriv_integral_comp_density {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioi 0))
    (hI : IsOpen I)
    (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)
    (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)
    {t : ℝ} (ht : t ∈ I) :
    let P : ℝ → ℝ := fun r => r * deriv U r - U r
    deriv (fun τ => ∫ x in euclideanCell d, U (m τ x)) t =
      - ∫ x in euclideanCell d, P (m t x) * divVec (v t) x := by
  intro P
  have hU1 : ContDiffOn ℝ 1 U (Ioi 0) := hU.of_le (by norm_num)
  have hm1 : ContDiffOn ℝ 1 (Function.uncurry m) (I ×ˢ univ) := hm.of_le (by simp)
  have hv1 : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ) := hv.of_le (by simp)
  have hUm := comp_contDiffOn_one (m := m) (le_refl _) hU1 hm hm_pos
  rw [deriv_integral_cell_eq_matDeriv_add_div hI hUm hv1
    (fun τ hτ => isPeriodic_comp_scalar (hm_per τ hτ) U) hv_per ht]
  have hcongr : (fun x => matDeriv (fun τ y => U (m τ y)) v t x + U (m t x) * divVec (v t) x) =
      fun x => -(P (m t x) * divVec (v t) x) := by
    ext x
    rw [matDeriv_comp_scalar isOpen_Ioi hU1 hI hm1 ht (hm_pos t ht x),
      matDeriv_eq_neg_mul_divVec (contDiff_slice_of_contDiffOn hm1 ht)
        (contDiff_slice_of_contDiffOn hv1 ht) x (hCE t ht x)]
    simp only [P]; ring
  rw [hcongr, integral_neg]

/-- Differentiability of `𝒰` and of its first derivative, with the value of the second
derivative as the derivative of `τ ↦ - ∫ P(m) div v`. This is the engine of the second-derivative
formula and of convexity. -/
private theorem hasDerivAt_firstDeriv {U : ℝ → ℝ} (hU : ContDiffOn ℝ 3 U (Ioi 0))
    (hI : IsOpen I)
    (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)
    (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)
    {t : ℝ} (ht : t ∈ I) :
    let P : ℝ → ℝ := fun r => r * deriv U r - U r
    let theta : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ y => divVec (v τ) y
    HasDerivAt (deriv (fun τ => ∫ x in euclideanCell d, U (m τ x)))
      (-(∫ x in euclideanCell d, matDeriv (fun τ y => P (m τ y) * theta τ y) v t x +
        (P (m t x) * theta t x) * theta t x)) t := by
  intro P theta
  have hU2 : ContDiffOn ℝ 2 U (Ioi 0) := hU.of_le (by norm_num)
  have hU'2 : ContDiffOn ℝ 2 (deriv U) (Ioi 0) := hU.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hP2 : ContDiffOn ℝ 2 P (Ioi 0) := (contDiffOn_id.mul hU'2).sub hU2
  have hP1 : ContDiffOn ℝ 1 P (Ioi 0) := hP2.of_le (by norm_num)
  have hm1 : ContDiffOn ℝ 1 (Function.uncurry m) (I ×ˢ univ) := hm.of_le (by simp)
  have hv1 : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ) := hv.of_le (by simp)
  have hv2 : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ univ) := hv.of_le (by simp)
  have hPm : ContDiffOn ℝ 1 (Function.uncurry (fun τ x => P (m τ x))) (I ×ˢ univ) :=
    hP1.comp hm1 (fun p hp => hm_pos p.1 hp.1 p.2)
  have hth : ContDiffOn ℝ 1 (Function.uncurry theta) (I ×ˢ univ) :=
    divVec_contDiffOn hI (m := 1) (n := 2) (by norm_num) hv2
  have hker : ContDiffOn ℝ 1 (Function.uncurry (fun τ x => P (m τ x) * theta τ x))
      (I ×ˢ univ) := hPm.mul hth
  have hker_per : ∀ τ ∈ I, IsPeriodic (fun x => P (m τ x) * theta τ x) := fun τ hτ =>
    isPeriodic_mul (isPeriodic_comp_scalar (hm_per τ hτ) P) (isPeriodic_divVec (hv_per τ hτ))
  have hF1 : EqOn (deriv (fun τ => ∫ x in euclideanCell d, U (m τ x)))
      (fun τ => - ∫ x in euclideanCell d, P (m τ x) * theta τ x) I := fun τ hτ =>
    deriv_integral_comp_density hU2 hI hm hv hm_per hv_per hm_pos hCE hτ
  have hd0 := hasDerivAt_integral_cell hI hker ht
  have h1 := deriv_integral_cell_eq_matDeriv_add_div hI hker hv1 hker_per hv_per ht
  rw [hd0.deriv] at h1
  rw [h1] at hd0
  exact (hd0.neg).congr_of_eventuallyEq (hF1.eventuallyEq_of_mem (hI.mem_nhds ht))

/-- **Second derivative of the density functional.** With `P(r) = r U'(r) - U(r)`,
`S = Dv`, `θ = div v` and `a = D_t v`,
`𝒰''(t) = ∫ (P(m) tr S² + (m P'(m) - P(m)) θ² + P'(m) Dm · a)`. -/
theorem deriv2_integral_comp_density {U : ℝ → ℝ} (hU : ContDiffOn ℝ 3 U (Ioi 0))
    (hI : IsOpen I)
    (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)
    (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)
    {t : ℝ} (ht : t ∈ I) :
    let P : ℝ → ℝ := fun r => r * deriv U r - U r
    let theta : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ y => divVec (v τ) y
    deriv (deriv (fun τ => ∫ x in euclideanCell d, U (m τ x))) t =
      ∫ x in euclideanCell d,
        (P (m t x) * (jac v t x * jac v t x).trace +
         (m t x * deriv P (m t x) - P (m t x)) * (theta t x) ^ 2 +
         deriv P (m t x) * ∑ i : Fin d, partialDeriv i (m t) x * matDerivVec v v t x i) := by
  intro P theta
  rw [(hasDerivAt_firstDeriv hU hI hm hv hm_per hv_per hm_pos hCE ht).deriv]
  have hU2 : ContDiffOn ℝ 2 U (Ioi 0) := hU.of_le (by norm_num)
  have hU'2 : ContDiffOn ℝ 2 (deriv U) (Ioi 0) := hU.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hP2 : ContDiffOn ℝ 2 P (Ioi 0) := (contDiffOn_id.mul hU'2).sub hU2
  have hP1 : ContDiffOn ℝ 1 P (Ioi 0) := hP2.of_le (by norm_num)
  have hP'1 : ContDiffOn ℝ 1 (deriv P) (Ioi 0) := hP2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hm1 : ContDiffOn ℝ 1 (Function.uncurry m) (I ×ˢ univ) := hm.of_le (by simp)
  have hv1 : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ) := hv.of_le (by simp)
  have hv2 : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ univ) := hv.of_le (by simp)
  have hPm : ContDiffOn ℝ 1 (Function.uncurry (fun τ x => P (m τ x))) (I ×ˢ univ) :=
    hP1.comp hm1 (fun p hp => hm_pos p.1 hp.1 p.2)
  have hth : ContDiffOn ℝ 1 (Function.uncurry theta) (I ×ˢ univ) :=
    divVec_contDiffOn hI (m := 1) (n := 2) (by norm_num) hv2
  set a : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := matDerivVec v v with ha_def
  have ha1 : ContDiffOn ℝ 1 (Function.uncurry a) (I ×ˢ univ) :=
    matDerivVec_contDiffOn hI (m := 1) (n := 2) (by norm_num) hv2 hv2
  have ha_slice : ContDiff ℝ 1 (a t) := contDiff_slice_of_contDiffOn ha1 ht
  have ha_per : IsPeriodic (a t) := isPeriodic_matDerivVec hI hv_per hv_per ht
  have hPm_slice : ContDiff ℝ 1 (fun y => P (m t y)) := contDiff_slice_of_contDiffOn hPm ht
  have hPm_per : IsPeriodic (fun y => P (m t y)) := isPeriodic_comp_scalar (hm_per t ht) P
  have hPm'_slice : ContDiff ℝ 1 (fun y => deriv P (m t y)) :=
    contDiff_slice_of_contDiffOn (f := fun τ y => deriv P (m τ y))
      (hP'1.comp hm1 (fun p hp => hm_pos p.1 hp.1 p.2)) ht
  have hm_slice : ContDiff ℝ 1 (m t) := contDiff_slice_of_contDiffOn hm1 ht
  have hv_slice : ContDiff ℝ 1 (v t) := contDiff_slice_of_contDiffOn hv1 ht
  have hth_slice : ContDiff ℝ 1 (theta t) := contDiff_slice_of_contDiffOn hth ht
  -- integration by parts: `∫ P(m) div a = - ∫ P'(m) Dm · a`
  have hibp : ∫ x in euclideanCell d, P (m t x) * divVec (a t) x =
      - ∫ x in euclideanCell d,
          deriv P (m t x) * ∑ i : Fin d, partialDeriv i (m t) x * a t x i := by
    simp only [divVec, Finset.mul_sum]
    have hi_term : ∀ i : Fin d, IntegrableOn
        (fun x => P (m t x) * partialDeriv i (fun y => a t y i) x) (euclideanCell d) := fun i =>
      integrableOn_euclideanCell
        (hPm_slice.continuous.mul (continuous_partialDeriv (contDiff_coord ha_slice i) i))
    have hi_rhs : ∀ i : Fin d, IntegrableOn
        (fun x => deriv P (m t x) * (partialDeriv i (m t) x * a t x i)) (euclideanCell d) :=
      fun i => integrableOn_euclideanCell
        (hPm'_slice.continuous.mul
          ((continuous_partialDeriv hm_slice i).mul (contDiff_coord ha_slice i).continuous))
    rw [integral_finsetSum _ (fun i _ => hi_term i), integral_finsetSum _ (fun i _ => hi_rhs i),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hai : ContDiff ℝ 1 (fun y => a t y i) := contDiff_coord ha_slice i
    have hai_per : IsPeriodic (fun y => a t y i) := fun k x => by simp only [ha_per k x]
    have h := AnalysisBase.Sobolev.CylinderGreen.periodic_cell_integration_by_parts_c1 hai
      hPm_slice hai_per hPm_per i
    have hmeas := CellCalculus.measurableSet_euclideanCell d
    have e1 : ∫ x in euclideanCell d, P (m t x) * partialDeriv i (fun y => a t y i) x =
        ∫ x in euclideanCell d, partialDeriv i (fun y => a t y i) x * P (m t x) :=
      setIntegral_congr_fun hmeas (fun x _ => mul_comm _ _)
    have e2 : ∫ x in euclideanCell d, a t x i * partialDeriv i (fun y => P (m t y)) x =
        ∫ x in euclideanCell d, partialDeriv i (fun y => P (m t y)) x * a t x i :=
      setIntegral_congr_fun hmeas (fun x _ => mul_comm _ _)
    have h' : ∫ x in euclideanCell d, P (m t x) * partialDeriv i (fun y => a t y i) x =
        -∫ x in euclideanCell d, partialDeriv i (fun y => P (m t y)) x * a t x i := by
      rw [e1, h, e2]
    rw [h']
    congr 1
    refine setIntegral_congr_fun (CellCalculus.measurableSet_euclideanCell d) (fun x _ => ?_)
    rw [partialDeriv_comp_scalar isOpen_Ioi hP1 hm_slice (hm_pos t ht x) i]
    ring
  -- the integrand
  have h_integrand : ∀ x,
      -(matDeriv (fun τ y => P (m τ y) * theta τ y) v t x +
        (P (m t x) * theta t x) * theta t x) =
      (P (m t x) * (jac v t x * jac v t x).trace +
        (m t x * deriv P (m t x) - P (m t x)) * (theta t x) ^ 2) -
        P (m t x) * divVec (a t) x := by
    intro x
    rw [matDeriv_mul hI hPm hth ht x,
      matDeriv_comp_scalar isOpen_Ioi hP1 hI hm1 ht (hm_pos t ht x),
      matDeriv_eq_neg_mul_divVec hm_slice hv_slice x (hCE t ht x),
      matDeriv_divVec hI hv2 ht x]
    change -(deriv P (m t x) * (-m t x * theta t x) * theta t x +
        P (m t x) * (divVec (a t) x - (jac v t x * jac v t x).trace) +
        P (m t x) * theta t x * theta t x) = _
    ring
  have hjac_c : ∀ i j, Continuous (fun x => jac v t x i j) := fun i j =>
    continuous_jac_entry hv_slice i j
  have htr_c : Continuous (fun x => (jac v t x * jac v t x).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      (hjac_c i k).mul (hjac_c k i)
  have hdiva_c : Continuous (divVec (a t)) := continuous_divVec ha_slice
  have h1_int : IntegrableOn (fun x =>
      P (m t x) * (jac v t x * jac v t x).trace +
      (m t x * deriv P (m t x) - P (m t x)) * (theta t x) ^ 2) (euclideanCell d) :=
    integrableOn_euclideanCell
      ((hPm_slice.continuous.mul htr_c).add
        (((hm_slice.continuous.mul hPm'_slice.continuous).sub hPm_slice.continuous).mul
          (hth_slice.continuous.pow 2)))
  have h2_int : IntegrableOn (fun x => P (m t x) * divVec (a t) x) (euclideanCell d) :=
    integrableOn_euclideanCell (hPm_slice.continuous.mul hdiva_c)
  have h3_int : IntegrableOn (fun x =>
      deriv P (m t x) * ∑ i : Fin d, partialDeriv i (m t) x * a t x i) (euclideanCell d) := by
    refine integrableOn_euclideanCell (hPm'_slice.continuous.mul ?_)
    exact continuous_finsetSum _ fun i _ =>
      (continuous_partialDeriv hm_slice i).mul (contDiff_coord ha_slice i).continuous
  have hcongr : (∫ x in euclideanCell d, matDeriv (fun τ y => P (m τ y) * theta τ y) v t x +
        (P (m t x) * theta t x) * theta t x) =
      - ∫ x in euclideanCell d, ((P (m t x) * (jac v t x * jac v t x).trace +
          (m t x * deriv P (m t x) - P (m t x)) * (theta t x) ^ 2) -
          P (m t x) * divVec (a t) x) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun (CellCalculus.measurableSet_euclideanCell d) (fun x _ =>
      neg_eq_iff_eq_neg.mp (h_integrand x))
  rw [hcongr, neg_neg, integral_sub h1_int h2_int, hibp, sub_neg_eq_add]
  exact (integral_add h1_int h3_int).symm

/-- **McCann's displacement-convexity criterion** for zero-acceleration flows: if `1 ≤ d`,
`P ≥ 0`, `m P' ≥ (1 - 1/d) P`, `Dv` is symmetric and `D_t v = 0`, then
`t ↦ ∫ U(m(t, x)) dx` is convex on the interval `I`. -/
theorem mccann_convex_geodesic (hd : 1 ≤ d) {U : ℝ → ℝ} (hU : ContDiffOn ℝ 3 U (Ioi 0))
    (hI : IsOpen I) (hconn : IsPreconnected I)
    (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)
    (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)
    (hS_symm : ∀ t ∈ I, ∀ x, (jac v t x).IsSymm)
    (ha_zero : ∀ t ∈ I, ∀ x i, matDerivVec v v t x i = 0)
    (hP_nonneg : ∀ r > 0, 0 ≤ r * deriv U r - U r)
    (hMcCann : ∀ r > 0, (1 - 1 / (d : ℝ)) * (r * deriv U r - U r) ≤
      r * deriv (fun s => s * deriv U s - U s) r) :
    ConvexOn ℝ I (fun t => ∫ x in euclideanCell d, U (m t x)) := by
  have hU1 : ContDiffOn ℝ 1 U (Ioi 0) := hU.of_le (by norm_num)
  have hm1 : ContDiffOn ℝ 1 (Function.uncurry m) (I ×ˢ univ) := hm.of_le (by simp)
  have hUm := comp_contDiffOn_one (m := m) (le_refl _) hU1 hm hm_pos
  have hD1 : ∀ t ∈ I, HasDerivAt (fun τ => ∫ x in euclideanCell d, U (m τ x)) _ t :=
    fun t ht => hasDerivAt_integral_cell hI hUm ht
  have hconv : Convex ℝ I := hconn.convex
  refine convexOn_of_deriv2_nonneg hconv
    (fun t ht => (hD1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hD1 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => ?_) (fun t ht => ?_)
  · have htI : t ∈ I := interior_subset ht
    exact (hasDerivAt_firstDeriv hU hI hm hv hm_per hv_per hm_pos hCE htI).differentiableAt
      |>.differentiableWithinAt
  · have htI : t ∈ I := interior_subset ht
    change 0 ≤ deriv (deriv (fun τ => ∫ x in euclideanCell d, U (m τ x))) t
    rw [deriv2_integral_comp_density hU hI hm hv hm_per hv_per hm_pos hCE htI]
    refine setIntegral_nonneg (CellCalculus.measurableSet_euclideanCell d) (fun x _ => ?_)
    have ha0 : ∑ i : Fin d, partialDeriv i (m t) x * matDerivVec v v t x i = 0 :=
      Finset.sum_eq_zero (fun i _ => by simp [ha_zero t htI x i])
    rw [ha0, mul_zero, add_zero]
    have h := AnalysisBase.Convex.mccann_matrix_trace_nonneg hd Matrix.PosSemidef.one
      (hS_symm t htI x) (hP_nonneg (m t x) (hm_pos t htI x)) (hMcCann (m t x) (hm_pos t htI x))
    simpa [trace_jac] using h

end Setting

end PDEBase.FokkerPlanck
