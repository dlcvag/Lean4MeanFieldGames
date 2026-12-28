/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Holder
import AnalysisBase.Holder.CkSpace

/-!
# Parabolic Hölder spaces `C^{α,α/2}` and `C^{2+α,1+α/2}`

Formalization of parabolic Hölder spaces on a time-space slab `E × [t₀, t₁]` equipped with the
parabolic metric `d((x, t), (y, s)) = ‖x - y‖ + |t - s|^{1/2}`, following O. A. Ladyzhenskaya,
V. A. Solonnikov, and N. N. Ural'tseva, *Linear and Quasilinear Equations of Parabolic Type*
(`Lad`), Chapter I, §1, L. C. Evans, *Partial Differential Equations*, 2nd ed.
(`evansPartialDifferentialEquations2010`), §5.1, and D. Gilbarg and N. S. Trudinger, *Elliptic
Partial Differential Equations of Second Order* (`GilTru`), §4.1.

## Main declarations

* `AnalysisBase.Holder.ParabolicSlab`: product type `E × Set.Icc t₀ t₁` with parabolic metric
  `dist p q = dist p.space q.space + Real.sqrt (dist p.time.1 q.time.1)`.
* `AnalysisBase.Holder.ParabolicHolderSpace`: Banach space `C^{α,α/2}(E × [t₀, t₁], F)` and norm
  equivalence with the separate spatial `α`-Hölder and temporal `α/2`-Hölder seminorms.
* `AnalysisBase.Holder.ParabolicC2HolderSpace`: Banach space `C^{2+α,1+α/2}(E × [t₀, t₁], F)`
  with sum norm `‖u‖_∞ + ‖Du‖_∞ + ‖D²u‖_{α,α/2} + ‖∂ₜu‖_{α,α/2}`.
* `AnalysisBase.Holder.ParabolicC2HolderSpace.valueL`, `spaceDerivL`, `spaceSecondDerivL`,
  `timeDerivL`, `valueHolderL`, `spaceDerivHolderL`, `traceAt`: bounded linear operators and
  fixed-time trace into `CkHolderSpace 2 α E F`.
* `AnalysisBase.Holder.ParabolicHolderSpace.mulLeftL`, `ParabolicC2HolderSpace.parabolicOp`:
  coefficient multiplication and second-order parabolic operators `∂ₜu - aⁱʲ∂ᵢⱼu - bⁱ∂ᵢu - cu`.
* `AnalysisBase.Holder.ParabolicC2HolderSpace.norm_spaceDeriv_time_sub_le`,
  `norm_spaceDeriv_le_interp`, `spaceDeriv_interpolation`: `(1+α)/2`-time Hölder estimate and
  Ehrling `ε`-interpolation for `Du`.
-/

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace AnalysisBase.Holder

noncomputable section

section ParabolicMetric

private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private theorem holderWith_of_cutoff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {α : ℝ≥0} {f : X → Y} {r₀ K₁ M : ℝ} (hr₀ : 0 < r₀) (hK₁_nn : 0 ≤ K₁) (hM_nn : 0 ≤ M)
    (hloc : ∀ x y : X, dist x y ≤ r₀ → dist (f x) (f y) ≤ K₁ * dist x y ^ (α : ℝ))
    (hglob : ∀ x y : X, dist (f x) (f y) ≤ 2 * M) :
    HolderWith (Real.toNNReal (K₁ + (2 / r₀ ^ (α : ℝ)) * M)) α f := by
  have hCnn : 0 ≤ K₁ + (2 / r₀ ^ (α : ℝ)) * M :=
    add_nonneg hK₁_nn (mul_nonneg (div_nonneg zero_le_two (Real.rpow_nonneg hr₀.le _)) hM_nn)
  refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
  rw [Real.coe_toNNReal _ hCnn]
  by_cases hd : dist x y ≤ r₀
  · exact (hloc x y hd).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg zero_le_two (Real.rpow_nonneg hr₀.le _)) hM_nn))
      (Real.rpow_nonneg dist_nonneg _))
  · have hpow : r₀ ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
      Real.rpow_le_rpow hr₀.le (lt_of_not_ge hd).le α.coe_nonneg
    have hdiv : 2 * M ≤ ((2 / r₀ ^ (α : ℝ)) * M) * dist x y ^ (α : ℝ) := by
      have hp : 0 < r₀ ^ (α : ℝ) := Real.rpow_pos_of_pos hr₀ _
      calc 2 * M = ((2 / r₀ ^ (α : ℝ)) * M) * r₀ ^ (α : ℝ) := by field_simp
        _ ≤ ((2 / r₀ ^ (α : ℝ)) * M) * dist x y ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    exact (hglob x y).trans (hdiv.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hK₁_nn) (Real.rpow_nonneg dist_nonneg _)))

/-- Point `(x, t)` in the parabolic slab `E × [t₀, t₁]`. -/
@[ext]
structure ParabolicSlab (E : Type*) (t₀ t₁ : ℝ) where
  space : E
  time : Set.Icc t₀ t₁

instance {E : Type*} [PseudoMetricSpace E] {t₀ t₁ : ℝ} : Dist (ParabolicSlab E t₀ t₁) where
  dist p q := dist p.space q.space + Real.sqrt (dist p.time.1 q.time.1)

/-- Parabolic metric `dist p q = dist p.space q.space + √|p.time - q.time|` on
`ParabolicSlab E t₀ t₁`. -/
instance {E : Type*} [MetricSpace E] {t₀ t₁ : ℝ} : MetricSpace (ParabolicSlab E t₀ t₁) where
  dist_self p := by simp [dist]
  dist_comm p q := by
    change dist p.space q.space + Real.sqrt (dist p.time.1 q.time.1) =
      dist q.space p.space + Real.sqrt (dist q.time.1 p.time.1)
    rw [dist_comm p.space, dist_comm p.time.1]
  dist_triangle p q r := by
    have hs := dist_triangle p.space q.space r.space
    have ht : Real.sqrt (dist p.time.1 r.time.1) ≤
        Real.sqrt (dist p.time.1 q.time.1) + Real.sqrt (dist q.time.1 r.time.1) :=
      (Real.sqrt_le_sqrt (dist_triangle p.time.1 q.time.1 r.time.1)).trans
        (sqrt_add_le_sqrt_add_sqrt dist_nonneg dist_nonneg)
    change dist p.space r.space + Real.sqrt (dist p.time.1 r.time.1) ≤
      (dist p.space q.space + Real.sqrt (dist p.time.1 q.time.1)) +
        (dist q.space r.space + Real.sqrt (dist q.time.1 r.time.1))
    linarith
  edist_dist _ _ := by exact (ENNReal.ofReal_eq_coe_nnreal _).symm
  eq_of_dist_eq_zero {p q} h := by
    have hs0 : dist p.space q.space = 0 := le_antisymm (by
      linarith [show dist p.space q.space + Real.sqrt (dist p.time.1 q.time.1) = 0 from h,
        Real.sqrt_nonneg (dist p.time.1 q.time.1)]) dist_nonneg
    have ht0 : Real.sqrt (dist p.time.1 q.time.1) = 0 := le_antisymm (by
      linarith [show dist p.space q.space + Real.sqrt (dist p.time.1 q.time.1) = 0 from h,
        show 0 ≤ dist p.space q.space from dist_nonneg]) (Real.sqrt_nonneg _)
    exact ParabolicSlab.ext (eq_of_dist_eq_zero hs0)
      (Subtype.ext (eq_of_dist_eq_zero ((Real.sqrt_eq_zero dist_nonneg).mp ht0)))

namespace ParabolicSlab

theorem dist_def {E : Type*} [MetricSpace E] {t₀ t₁ : ℝ} (p q : ParabolicSlab E t₀ t₁) :
    dist p q = dist p.space q.space + Real.sqrt (dist p.time.1 q.time.1) := rfl

@[simp] theorem dist_mk_same_time {E : Type*} [MetricSpace E] {t₀ t₁ : ℝ} (x y : E)
    (t : Set.Icc t₀ t₁) : dist (ParabolicSlab.mk x t) (ParabolicSlab.mk y t) = dist x y := by
  simp [dist_def]

@[simp] theorem dist_mk_same_space {E : Type*} [MetricSpace E] {t₀ t₁ : ℝ} (x : E)
    (t s : Set.Icc t₀ t₁) :
    dist (ParabolicSlab.mk x t) (ParabolicSlab.mk x s) = Real.sqrt (dist t.1 s.1) := by
  simp [dist_def]

/-- Spatial slice map `x ↦ (x, t)` is an isometry into `ParabolicSlab E t₀ t₁`. -/
theorem isometry_mk_space {E : Type*} [MetricSpace E] {t₀ t₁ : ℝ} (t : Set.Icc t₀ t₁) :
    Isometry (fun x : E => ParabolicSlab.mk x t) :=
  Isometry.of_dist_eq fun x y => dist_mk_same_time x y t

/-- Spatial projection `ParabolicSlab E t₀ t₁ → E` is continuous. -/
theorem continuous_space {E : Type*} [MetricSpace E] {t₀ t₁ : ℝ} :
    Continuous (ParabolicSlab.space : ParabolicSlab E t₀ t₁ → E) :=
  (LipschitzWith.of_dist_le_mul fun p q => by
    rw [NNReal.coe_one, one_mul, dist_def]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)).continuous

/-- Time projection `ParabolicSlab E t₀ t₁ → Set.Icc t₀ t₁` is continuous. -/
theorem continuous_time {E : Type*} [MetricSpace E] {t₀ t₁ : ℝ} :
    Continuous (ParabolicSlab.time : ParabolicSlab E t₀ t₁ → Set.Icc t₀ t₁) := by
  rw [Metric.continuous_iff]; intro p ε hε
  refine ⟨Real.sqrt ε, Real.sqrt_pos.mpr hε, fun q hq => ?_⟩
  have hle : Real.sqrt (dist q.time.1 p.time.1) < Real.sqrt ε :=
    lt_of_le_of_lt (by rw [dist_def]; exact le_add_of_nonneg_left dist_nonneg) hq
  change dist q.time.1 p.time.1 < ε
  calc dist q.time.1 p.time.1 = (Real.sqrt (dist q.time.1 p.time.1)) ^ 2 :=
        (Real.sq_sqrt dist_nonneg).symm
    _ < (Real.sqrt ε) ^ 2 := by gcongr
    _ = ε := Real.sq_sqrt hε.le

/-- Pairing map `(x, t) ↦ ParabolicSlab.mk x t` is jointly continuous. -/
theorem continuous_mk {E : Type*} [MetricSpace E] {t₀ t₁ : ℝ} :
    Continuous (fun p : E × Set.Icc t₀ t₁ => ParabolicSlab.mk p.1 p.2) := by
  rw [Metric.continuous_iff]; intro p ε hε
  refine ⟨min (ε / 2) ((ε / 2) ^ 2), lt_min (by positivity) (by positivity), fun q hq => ?_⟩
  have h1 : dist q.1 p.1 < ε / 2 := (lt_of_le_of_lt (le_max_left _ _) hq).trans_le (min_le_left _ _)
  have h2 : dist q.2.1 p.2.1 < (ε / 2) ^ 2 :=
    (lt_of_le_of_lt (le_max_right _ _) hq).trans_le (min_le_right _ _)
  have h3 : Real.sqrt (dist q.2.1 p.2.1) < ε / 2 := by rw [Real.sqrt_lt' (by positivity)]; exact h2
  rw [dist_def]; linarith

end ParabolicSlab

end ParabolicMetric

section ParabolicHolder

variable {E F : Type*} [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Parabolic Hölder space `C^{α,α/2}(E × [t₀, t₁], F)` with the sup-plus-parabolic-Hölder norm
`‖u‖ = ‖u‖_∞ + [u]_{C^{α,α/2}}` (`Lad`, Ch. I, §1). -/
abbrev ParabolicHolderSpace (α : ℝ≥0) (E : Type*) (t₀ t₁ : ℝ) (F : Type*)
    [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  HolderSpace α (ParabolicSlab E t₀ t₁) F

namespace ParabolicHolderSpace

private theorem rpow_half_mul_coe (r : ℝ) (hr : 0 ≤ r) (α : ℝ≥0) :
    (Real.sqrt r) ^ (α : ℝ) = r ^ ((α : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr]; ring_nf

omit [NormedSpace ℝ F] in
private theorem holderWith_parabolic_of_split {α Cx Ct : ℝ≥0} {t₀ t₁ : ℝ}
    (u : ParabolicSlab E t₀ t₁ → F)
    (hx : ∀ (t : Set.Icc t₀ t₁) (x y : E), dist (u ⟨x, t⟩) (u ⟨y, t⟩) ≤ Cx * dist x y ^ (α : ℝ))
    (ht : ∀ (x : E) (t s : Set.Icc t₀ t₁),
      dist (u ⟨x, t⟩) (u ⟨x, s⟩) ≤ Ct * dist t.1 s.1 ^ ((α : ℝ) / 2)) :
    HolderWith (Cx + Ct) α u := by
  refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun p _ q _ => ?_)
  have h1 := hx p.time p.space q.space; have h2 := ht q.space p.time q.time
  rw [← rpow_half_mul_coe _ dist_nonneg α] at h2
  have hrx : dist p.space q.space ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg
      (by rw [ParabolicSlab.dist_def]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _))
      α.coe_nonneg
  have hrt : Real.sqrt (dist p.time.1 q.time.1) ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _)
      (by rw [ParabolicSlab.dist_def]; exact le_add_of_nonneg_left dist_nonneg) α.coe_nonneg
  calc dist (u p) (u q) ≤ dist (u ⟨p.space, p.time⟩) (u ⟨q.space, p.time⟩) +
        dist (u ⟨q.space, p.time⟩) (u ⟨q.space, q.time⟩) := dist_triangle _ _ _
    _ ≤ (Cx : ℝ) * dist p q ^ (α : ℝ) + (Ct : ℝ) * dist p q ^ (α : ℝ) :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left hrx NNReal.zero_le_coe))
          (h2.trans (mul_le_mul_of_nonneg_left hrt NNReal.zero_le_coe))
    _ = ((Cx + Ct : ℝ≥0) : ℝ) * dist p q ^ (α : ℝ) := by push_cast; ring

/-- Uniform spatial `α`-Hölder seminorm `sup_{t ∈ [t₀,t₁]} [u(·, t)]_{C^{0,α}(E)}`. -/
def spatialHolderSeminorm {α : ℝ≥0} {t₀ t₁ : ℝ}
    (u : ParabolicHolderSpace α E t₀ t₁ F) : ℝ≥0 :=
  ⨆ t : Set.Icc t₀ t₁, nnHolderNorm α (fun x => u ⟨x, t⟩)

/-- Uniform temporal `α/2`-Hölder seminorm `sup_{x ∈ E} [u(x, ·)]_{C^{0,α/2}([t₀,t₁])}`. -/
def temporalHolderSeminorm {α : ℝ≥0} {t₀ t₁ : ℝ}
    (u : ParabolicHolderSpace α E t₀ t₁ F) : ℝ≥0 :=
  ⨆ x : E, nnHolderNorm (α / 2) (fun t : Set.Icc t₀ t₁ => u ⟨x, t⟩)

/-- Separate-variable norm `‖u‖_∞ + [u]_x + [u]_t` on `C^{α,α/2}`. -/
def parabolicSplitNorm {α : ℝ≥0} {t₀ t₁ : ℝ} (u : ParabolicHolderSpace α E t₀ t₁ F) : ℝ :=
  ‖holderSpace_toBCF u‖ + (spatialHolderSeminorm u : ℝ) + (temporalHolderSeminorm u : ℝ)

private theorem holderWith_spatial_slice {α : ℝ≥0} {t₀ t₁ : ℝ}
    (u : ParabolicHolderSpace α E t₀ t₁ F) (t : Set.Icc t₀ t₁) :
    HolderWith (nnHolderNorm α (u : ParabolicSlab E t₀ t₁ → F)) α (fun x => u ⟨x, t⟩) :=
  holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => by
    simpa only [ParabolicSlab.dist_mk_same_time] using
      (holderSpace_holderWith u).dist_le ⟨x, t⟩ ⟨y, t⟩)

theorem spatialHolderSeminorm_le {α : ℝ≥0} {t₀ t₁ : ℝ} (u : ParabolicHolderSpace α E t₀ t₁ F) :
    spatialHolderSeminorm u ≤ nnHolderNorm α (u : ParabolicSlab E t₀ t₁ → F) :=
  ciSup_le' fun t => (holderWith_spatial_slice u t).nnholderNorm_le

theorem temporalHolderSeminorm_le {α : ℝ≥0} {t₀ t₁ : ℝ} (u : ParabolicHolderSpace α E t₀ t₁ F) :
    temporalHolderSeminorm u ≤ nnHolderNorm α (u : ParabolicSlab E t₀ t₁ → F) :=
  ciSup_le' fun x => HolderWith.nnholderNorm_le (holderOnWith_univ.mp
    (holderOnWith_of_dist_le fun t _ s _ => by
      have h1 := (holderSpace_holderWith u).dist_le (ParabolicSlab.mk x t) (ParabolicSlab.mk x s)
      rw [ParabolicSlab.dist_mk_same_space, rpow_half_mul_coe _ dist_nonneg α] at h1
      exact_mod_cast h1))

theorem dist_spatial_le {α : ℝ≥0} {t₀ t₁ : ℝ} (u : ParabolicHolderSpace α E t₀ t₁ F)
    (x y : E) (t : Set.Icc t₀ t₁) :
    dist (u ⟨x, t⟩) (u ⟨y, t⟩) ≤ (spatialHolderSeminorm u : ℝ) * dist x y ^ (α : ℝ) := by
  have hb : BddAbove (Set.range fun t : Set.Icc t₀ t₁ => nnHolderNorm α (fun x => u ⟨x, t⟩)) :=
    ⟨nnHolderNorm α (u : ParabolicSlab E t₀ t₁ → F),
      by rintro _ ⟨s, rfl⟩; exact (holderWith_spatial_slice u s).nnholderNorm_le⟩
  exact ((holderWith_spatial_slice u t).memHolder.holderWith.dist_le x y).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_ciSup hb t))
      (Real.rpow_nonneg dist_nonneg _))

theorem dist_temporal_le {α : ℝ≥0} {t₀ t₁ : ℝ} (u : ParabolicHolderSpace α E t₀ t₁ F)
    (x : E) (t s : Set.Icc t₀ t₁) :
    dist (u ⟨x, t⟩) (u ⟨x, s⟩) ≤
      (temporalHolderSeminorm u : ℝ) * dist t.1 s.1 ^ ((α : ℝ) / 2) := by
  have hpt (y : E) : HolderWith (nnHolderNorm α (u : ParabolicSlab E t₀ t₁ → F)) (α / 2)
      (fun τ : Set.Icc t₀ t₁ => u ⟨y, τ⟩) :=
    holderOnWith_univ.mp (holderOnWith_of_dist_le fun a _ b _ => by
      have h1 := (holderSpace_holderWith u).dist_le ⟨y, a⟩ ⟨y, b⟩
      rw [ParabolicSlab.dist_mk_same_space, rpow_half_mul_coe _ dist_nonneg α] at h1
      exact_mod_cast h1)
  have hb : BddAbove (Set.range fun x : E =>
      nnHolderNorm (α / 2) (fun t : Set.Icc t₀ t₁ => u ⟨x, t⟩)) :=
    ⟨nnHolderNorm α (u : ParabolicSlab E t₀ t₁ → F),
      by rintro _ ⟨y, rfl⟩; exact (hpt y).nnholderNorm_le⟩
  have hdist : dist (u ⟨x, t⟩) (u ⟨x, s⟩) ≤
      (temporalHolderSeminorm u : ℝ) * dist t.1 s.1 ^ ((α / 2 : ℝ≥0) : ℝ) :=
    ((hpt x).memHolder.holderWith.dist_le t s).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_ciSup hb x))
        (Real.rpow_nonneg dist_nonneg _))
  simpa only [NNReal.coe_div, NNReal.coe_ofNat] using hdist

/-- Norm equivalence `‖u‖ ≤ parabolicSplitNorm u`. -/
theorem norm_le_parabolicSplitNorm {α : ℝ≥0} {t₀ t₁ : ℝ} (u : ParabolicHolderSpace α E t₀ t₁ F) :
    ‖u‖ ≤ parabolicSplitNorm u := by
  have hhol := holderWith_parabolic_of_split u (fun t x y => u.dist_spatial_le x y t)
    (fun x t s => u.dist_temporal_le x t s)
  have hnn : (nnHolderNorm α (u : ParabolicSlab E t₀ t₁ → F) : ℝ) ≤
      (spatialHolderSeminorm u : ℝ) + (temporalHolderSeminorm u : ℝ) := by
    exact_mod_cast hhol.nnholderNorm_le
  rw [holderSpace_norm_def, parabolicSplitNorm]; linarith

/-- Norm equivalence `parabolicSplitNorm u ≤ 2 * ‖u‖`. -/
theorem parabolicSplitNorm_le_two_mul_norm {α : ℝ≥0} {t₀ t₁ : ℝ}
    (u : ParabolicHolderSpace α E t₀ t₁ F) : parabolicSplitNorm u ≤ 2 * ‖u‖ := by
  have hs : (spatialHolderSeminorm u : ℝ) ≤ (nnHolderNorm α (u : ParabolicSlab E t₀ t₁ → F) : ℝ) :=
    NNReal.coe_le_coe.mpr u.spatialHolderSeminorm_le
  have ht : (temporalHolderSeminorm u : ℝ) ≤
      (nnHolderNorm α (u : ParabolicSlab E t₀ t₁ → F) : ℝ) :=
    NNReal.coe_le_coe.mpr u.temporalHolderSeminorm_le
  rw [parabolicSplitNorm, holderSpace_norm_def]; linarith [norm_nonneg (holderSpace_toBCF u)]

omit [NormedSpace ℝ F] in
private theorem memHolder_ofBCF_split {α Cx Ct : ℝ≥0} {t₀ t₁ : ℝ} {M : ℝ}
    (u : ParabolicSlab E t₀ t₁ → F) (hcont : Continuous u) (hsup : ∀ p, ‖u p‖ ≤ M)
    (hx : ∀ (t : Set.Icc t₀ t₁) (x y : E), dist (u ⟨x, t⟩) (u ⟨y, t⟩) ≤ Cx * dist x y ^ (α : ℝ))
    (ht : ∀ (x : E) (t s : Set.Icc t₀ t₁),
      dist (u ⟨x, t⟩) (u ⟨x, s⟩) ≤ Ct * dist t.1 s.1 ^ ((α : ℝ) / 2)) :
    MemHolder α (BoundedContinuousFunction.ofNormedAddCommGroup u hcont M hsup :
      ParabolicSlab E t₀ t₁ → F) :=
  (holderWith_parabolic_of_split u hx ht).memHolder

/-- Construct a `ParabolicHolderSpace` element from separate sup and spatial/temporal
Hölder bounds. -/
def ofSpatialTemporalHolder {α Cx Ct : ℝ≥0} {t₀ t₁ : ℝ} {M : ℝ}
    (u : ParabolicSlab E t₀ t₁ → F) (hcont : Continuous u) (hsup : ∀ p, ‖u p‖ ≤ M)
    (hx : ∀ (t : Set.Icc t₀ t₁) (x y : E), dist (u ⟨x, t⟩) (u ⟨y, t⟩) ≤ Cx * dist x y ^ (α : ℝ))
    (ht : ∀ (x : E) (t s : Set.Icc t₀ t₁),
      dist (u ⟨x, t⟩) (u ⟨x, s⟩) ≤ Ct * dist t.1 s.1 ^ ((α : ℝ) / 2)) :
    ParabolicHolderSpace α E t₀ t₁ F :=
  holderSpace_ofBCF (BoundedContinuousFunction.ofNormedAddCommGroup u hcont M hsup)
    (memHolder_ofBCF_split u hcont hsup hx ht)

@[simp] theorem ofSpatialTemporalHolder_apply {α Cx Ct : ℝ≥0} {t₀ t₁ : ℝ} {M : ℝ}
    (u : ParabolicSlab E t₀ t₁ → F) (hcont : Continuous u) (hsup : ∀ p, ‖u p‖ ≤ M)
    (hx : ∀ (t : Set.Icc t₀ t₁) (x y : E), dist (u ⟨x, t⟩) (u ⟨y, t⟩) ≤ Cx * dist x y ^ (α : ℝ))
    (ht : ∀ (x : E) (t s : Set.Icc t₀ t₁),
      dist (u ⟨x, t⟩) (u ⟨x, s⟩) ≤ Ct * dist t.1 s.1 ^ ((α : ℝ) / 2)) (p : ParabolicSlab E t₀ t₁) :
    ofSpatialTemporalHolder u hcont hsup hx ht p = u p :=
  holderSpace_ofBCF_apply _ (memHolder_ofBCF_split u hcont hsup hx ht) p

theorem norm_ofSpatialTemporalHolder_le {α Cx Ct : ℝ≥0} {t₀ t₁ : ℝ} {M : ℝ} (hM : 0 ≤ M)
    (u : ParabolicSlab E t₀ t₁ → F) (hcont : Continuous u) (hsup : ∀ p, ‖u p‖ ≤ M)
    (hx : ∀ (t : Set.Icc t₀ t₁) (x y : E), dist (u ⟨x, t⟩) (u ⟨y, t⟩) ≤ Cx * dist x y ^ (α : ℝ))
    (ht : ∀ (x : E) (t s : Set.Icc t₀ t₁),
      dist (u ⟨x, t⟩) (u ⟨x, s⟩) ≤ Ct * dist t.1 s.1 ^ ((α : ℝ) / 2)) :
    ‖ofSpatialTemporalHolder u hcont hsup hx ht‖ ≤ M + Cx + Ct := by
  have hbcf : ‖holderSpace_toBCF (ofSpatialTemporalHolder u hcont hsup hx ht)‖ ≤ M := by
    rw [ofSpatialTemporalHolder, holderSpace_toBCF_ofBCF]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hcont hM hsup
  have hnn : (nnHolderNorm α (ofSpatialTemporalHolder u hcont hsup hx ht :
      ParabolicSlab E t₀ t₁ → F) : ℝ) ≤ Cx + Ct := by
    have hcoe : (ofSpatialTemporalHolder u hcont hsup hx ht : ParabolicSlab E t₀ t₁ → F) = u :=
      funext (ofSpatialTemporalHolder_apply u hcont hsup hx ht)
    rw [hcoe]; exact_mod_cast (holderWith_parabolic_of_split u hx ht).nnholderNorm_le
  rw [holderSpace_norm_def]; linarith

end ParabolicHolderSpace

end ParabolicHolder

section ParabolicC2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Parabolic Hölder space `C^{2+α,1+α/2}(E × [t₀, t₁], F)` of functions with bounded continuous
`u` and `Du` and parabolically `α`-Hölder `D²u` and `∂ₜu`, equipped with the sum norm
`‖u‖_∞ + ‖Du‖_∞ + ‖D²u‖_{α,α/2} + ‖∂ₜu‖_{α,α/2}` (`Lad`, Ch. I, §1). -/
structure ParabolicC2HolderSpace (α : ℝ≥0) (E : Type*) (t₀ t₁ : ℝ) (F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] where
  val : ParabolicSlab E t₀ t₁ →ᵇ F
  grad : ParabolicSlab E t₀ t₁ →ᵇ (E →L[ℝ] F)
  hess : ParabolicHolderSpace α E t₀ t₁ (E →L[ℝ] E →L[ℝ] F)
  dt : ParabolicHolderSpace α E t₀ t₁ F
  hasFDeriv_val : ∀ (t : Set.Icc t₀ t₁) (x : E), HasFDerivAt (fun y => val ⟨y, t⟩) (grad ⟨x, t⟩) x
  hasFDeriv_grad : ∀ (t : Set.Icc t₀ t₁) (x : E),
    HasFDerivAt (fun y => grad ⟨y, t⟩) (hess ⟨x, t⟩) x
  hasDeriv_time : ∀ (x : E) (t : Set.Icc t₀ t₁),
    HasDerivWithinAt (fun s => if hs : s ∈ Set.Icc t₀ t₁ then val ⟨x, ⟨s, hs⟩⟩ else 0)
      (dt ⟨x, t⟩) (Set.Icc t₀ t₁) t.1

namespace ParabolicC2HolderSpace

instance {α : ℝ≥0} {t₀ t₁ : ℝ} :
    CoeFun (ParabolicC2HolderSpace α E t₀ t₁ F) fun _ => ParabolicSlab E t₀ t₁ → F :=
  ⟨fun u => u.val⟩

@[ext] theorem ext {α : ℝ≥0} {t₀ t₁ : ℝ} {u v : ParabolicC2HolderSpace α E t₀ t₁ F}
    (hv : u.val = v.val) (hg : u.grad = v.grad) (hh : u.hess = v.hess) (ht : u.dt = v.dt) :
    u = v := by
  cases u; cases v; simp only at hv hg hh ht; subst hv hg hh ht; rfl

/-- When `t₀ < t₁`, `val` uniquely determines `grad`, `hess`, and `dt`. -/
theorem ext_of_val_eq {α : ℝ≥0} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {u v : ParabolicC2HolderSpace α E t₀ t₁ F} (h : ∀ p, u.val p = v.val p) : u = v := by
  have hv : u.val = v.val := BoundedContinuousFunction.ext h
  have hfn (t : Set.Icc t₀ t₁) : (fun y => u.val ⟨y, t⟩) = (fun y => v.val ⟨y, t⟩) :=
    funext fun y => h ⟨y, t⟩
  have hg : u.grad = v.grad := by
    ext ⟨x, t⟩; rw [← (u.hasFDeriv_val t x).fderiv, ← (v.hasFDeriv_val t x).fderiv, hfn t]
  have hgf (t : Set.Icc t₀ t₁) : (fun y => u.grad ⟨y, t⟩) = (fun y => v.grad ⟨y, t⟩) :=
    funext fun y => congrArg (fun φ : ParabolicSlab E t₀ t₁ →ᵇ (E →L[ℝ] F) => φ ⟨y, t⟩) hg
  have hh : u.hess = v.hess := holderSpace_ext fun ⟨x, t⟩ => by
    rw [← (u.hasFDeriv_grad t x).fderiv, ← (v.hasFDeriv_grad t x).fderiv, hgf t]
  have hdt : u.dt = v.dt := holderSpace_ext fun ⟨x, t⟩ => by
    have hfun : (fun s => if hs : s ∈ Set.Icc t₀ t₁ then u.val ⟨x, ⟨s, hs⟩⟩ else 0) =
        fun s => if hs : s ∈ Set.Icc t₀ t₁ then v.val ⟨x, ⟨s, hs⟩⟩ else 0 := by
      ext s; split_ifs with hs <;> [exact h ⟨x, ⟨s, hs⟩⟩; rfl]
    rw [← (u.hasDeriv_time x t).derivWithin ((uniqueDiffOn_Icc ht) t.1 t.2),
      ← (v.hasDeriv_time x t).derivWithin ((uniqueDiffOn_Icc ht) t.1 t.2), hfun]
  exact ext hv hg hh hdt

instance {α : ℝ≥0} {t₀ t₁ : ℝ} : Zero (ParabolicC2HolderSpace α E t₀ t₁ F) :=
  ⟨⟨0, 0, 0, 0, fun _ _ => hasFDerivAt_const _ _, fun _ _ => hasFDerivAt_const _ _,
    fun _ _ => (hasDerivWithinAt_const _ _ (0 : F)).congr (fun s hs => by simp [hs]) (by simp)⟩⟩

instance {α : ℝ≥0} {t₀ t₁ : ℝ} : Add (ParabolicC2HolderSpace α E t₀ t₁ F) :=
  ⟨fun u v => ⟨u.val + v.val, u.grad + v.grad, u.hess + v.hess, u.dt + v.dt,
    fun t x => (u.hasFDeriv_val t x).add (v.hasFDeriv_val t x),
    fun t x => (u.hasFDeriv_grad t x).add (v.hasFDeriv_grad t x),
    fun x t => ((u.hasDeriv_time x t).add (v.hasDeriv_time x t)).congr
      (fun s hs => by
        simp only [Pi.add_apply, dite_eq_left hs, BoundedContinuousFunction.add_apply])
      (by simp only [Pi.add_apply, dite_eq_left t.2, BoundedContinuousFunction.add_apply])⟩⟩

instance {α : ℝ≥0} {t₀ t₁ : ℝ} : Neg (ParabolicC2HolderSpace α E t₀ t₁ F) :=
  ⟨fun u => ⟨-u.val, -u.grad, -u.hess, -u.dt,
    fun t x => (u.hasFDeriv_val t x).neg, fun t x => (u.hasFDeriv_grad t x).neg,
    fun x t => (u.hasDeriv_time x t).neg.congr
      (fun s hs => by
        simp only [Pi.neg_apply, dite_eq_left hs, BoundedContinuousFunction.neg_apply])
      (by simp only [Pi.neg_apply, dite_eq_left t.2, BoundedContinuousFunction.neg_apply])⟩⟩

instance {α : ℝ≥0} {t₀ t₁ : ℝ} : Sub (ParabolicC2HolderSpace α E t₀ t₁ F) :=
  ⟨fun u v => ⟨u.val - v.val, u.grad - v.grad, u.hess - v.hess, u.dt - v.dt,
    fun t x => (u.hasFDeriv_val t x).sub (v.hasFDeriv_val t x),
    fun t x => (u.hasFDeriv_grad t x).sub (v.hasFDeriv_grad t x),
    fun x t => ((u.hasDeriv_time x t).sub (v.hasDeriv_time x t)).congr
      (fun s hs => by
        simp only [Pi.sub_apply, dite_eq_left hs, BoundedContinuousFunction.sub_apply])
      (by simp only [Pi.sub_apply, dite_eq_left t.2, BoundedContinuousFunction.sub_apply])⟩⟩

instance {α : ℝ≥0} {t₀ t₁ : ℝ} : SMul ℝ (ParabolicC2HolderSpace α E t₀ t₁ F) :=
  ⟨fun c u => ⟨c • u.val, c • u.grad, c • u.hess, c • u.dt,
    fun t x => (u.hasFDeriv_val t x).const_smul c,
    fun t x => (u.hasFDeriv_grad t x).const_smul c,
    fun x t => ((u.hasDeriv_time x t).const_smul c).congr
      (fun s hs => by
        simp only [Pi.smul_apply, dite_eq_left hs, BoundedContinuousFunction.smul_apply])
      (by simp only [Pi.smul_apply, dite_eq_left t.2, BoundedContinuousFunction.smul_apply])⟩⟩

instance {α : ℝ≥0} {t₀ t₁ : ℝ} : AddCommGroup (ParabolicC2HolderSpace α E t₀ t₁ F) where
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a :=
    ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance {α : ℝ≥0} {t₀ t₁ : ℝ} : Module ℝ (ParabolicC2HolderSpace α E t₀ t₁ F) where
  one_smul _ := ext (one_smul ℝ _) (one_smul ℝ _) (one_smul ℝ _) (one_smul ℝ _)
  mul_smul c d _ := ext (mul_smul c d _) (mul_smul c d _) (mul_smul c d _) (mul_smul c d _)
  smul_zero c := ext (smul_zero c) (smul_zero c) (smul_zero c) (smul_zero c)
  smul_add c _ _ := ext (smul_add c _ _) (smul_add c _ _) (smul_add c _ _) (smul_add c _ _)
  add_smul c d _ := ext (add_smul c d _) (add_smul c d _) (add_smul c d _) (add_smul c d _)
  zero_smul _ := ext (zero_smul ℝ _) (zero_smul ℝ _) (zero_smul ℝ _) (zero_smul ℝ _)

/-- Sum norm on `ParabolicC2HolderSpace α E t₀ t₁ F`. -/
instance {α : ℝ≥0} {t₀ t₁ : ℝ} : Norm (ParabolicC2HolderSpace α E t₀ t₁ F) where
  norm u := ‖u.val‖ + ‖u.grad‖ + ‖u.hess‖ + ‖u.dt‖

private theorem norm_core {α : ℝ≥0} {t₀ t₁ : ℝ} :
    NormedSpace.Core ℝ (ParabolicC2HolderSpace α E t₀ t₁ F) where
  norm_nonneg u := by change 0 ≤ ‖u.val‖ + ‖u.grad‖ + ‖u.hess‖ + ‖u.dt‖; positivity
  norm_smul c u := by
    change ‖c • u.val‖ + ‖c • u.grad‖ + ‖c • u.hess‖ + ‖c • u.dt‖ =
      ‖c‖ * (‖u.val‖ + ‖u.grad‖ + ‖u.hess‖ + ‖u.dt‖)
    simp only [norm_smul]; ring
  norm_triangle u v := by
    change ‖u.val + v.val‖ + ‖u.grad + v.grad‖ + ‖u.hess + v.hess‖ + ‖u.dt + v.dt‖ ≤
      (‖u.val‖ + ‖u.grad‖ + ‖u.hess‖ + ‖u.dt‖) + (‖v.val‖ + ‖v.grad‖ + ‖v.hess‖ + ‖v.dt‖)
    linarith [norm_add_le u.val v.val, norm_add_le u.grad v.grad, norm_add_le u.hess v.hess,
      norm_add_le u.dt v.dt]
  norm_eq_zero_iff u := by
    refine ⟨fun hu => ?_, fun hu => by
      subst hu
      change ‖(0 : ParabolicSlab E t₀ t₁ →ᵇ F)‖ +
        ‖(0 : ParabolicSlab E t₀ t₁ →ᵇ (E →L[ℝ] F))‖ +
        ‖(0 : ParabolicHolderSpace α E t₀ t₁ (E →L[ℝ] E →L[ℝ] F))‖ +
        ‖(0 : ParabolicHolderSpace α E t₀ t₁ F)‖ = 0
      simp only [norm_zero, add_zero]⟩
    change ‖u.val‖ + ‖u.grad‖ + ‖u.hess‖ + ‖u.dt‖ = 0 at hu
    have hv : u.val = 0 := norm_eq_zero.mp (le_antisymm (by
      linarith [norm_nonneg u.grad, norm_nonneg u.hess, norm_nonneg u.dt]) (norm_nonneg _))
    have hg : u.grad = 0 := norm_eq_zero.mp (le_antisymm (by
      linarith [norm_nonneg u.val, norm_nonneg u.hess, norm_nonneg u.dt]) (norm_nonneg _))
    have hh : u.hess = 0 := norm_eq_zero.mp (le_antisymm (by
      linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.dt]) (norm_nonneg _))
    have hd : u.dt = 0 := norm_eq_zero.mp (le_antisymm (by
      linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.hess]) (norm_nonneg _))
    exact ext hv hg hh hd

instance {α : ℝ≥0} {t₀ t₁ : ℝ} : NormedAddCommGroup (ParabolicC2HolderSpace α E t₀ t₁ F) :=
  NormedAddCommGroup.ofCore norm_core
instance {α : ℝ≥0} {t₀ t₁ : ℝ} : NormedSpace ℝ (ParabolicC2HolderSpace α E t₀ t₁ F) :=
  NormedSpace.ofCore norm_core

/-- Exact formula for the `ParabolicC2HolderSpace` norm. -/
theorem norm_def {α : ℝ≥0} {t₀ t₁ : ℝ} (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    ‖u‖ = ‖u.val‖ + ‖u.grad‖ + ‖u.hess‖ + ‖u.dt‖ := rfl

@[simp] theorem val_add {α : ℝ≥0} {t₀ t₁ : ℝ} (u v : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (u + v).val = u.val + v.val := rfl
@[simp] theorem grad_add {α : ℝ≥0} {t₀ t₁ : ℝ} (u v : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (u + v).grad = u.grad + v.grad := rfl
@[simp] theorem hess_add {α : ℝ≥0} {t₀ t₁ : ℝ} (u v : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (u + v).hess = u.hess + v.hess := rfl
@[simp] theorem dt_add {α : ℝ≥0} {t₀ t₁ : ℝ} (u v : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (u + v).dt = u.dt + v.dt := rfl
@[simp] theorem val_sub {α : ℝ≥0} {t₀ t₁ : ℝ} (u v : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (u - v).val = u.val - v.val := rfl
@[simp] theorem grad_sub {α : ℝ≥0} {t₀ t₁ : ℝ} (u v : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (u - v).grad = u.grad - v.grad := rfl
@[simp] theorem hess_sub {α : ℝ≥0} {t₀ t₁ : ℝ} (u v : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (u - v).hess = u.hess - v.hess := rfl
@[simp] theorem dt_sub {α : ℝ≥0} {t₀ t₁ : ℝ} (u v : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (u - v).dt = u.dt - v.dt := rfl
@[simp] theorem val_smul {α : ℝ≥0} {t₀ t₁ : ℝ} (c : ℝ) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (c • u).val = c • u.val := rfl
@[simp] theorem grad_smul {α : ℝ≥0} {t₀ t₁ : ℝ} (c : ℝ) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (c • u).grad = c • u.grad := rfl
@[simp] theorem hess_smul {α : ℝ≥0} {t₀ t₁ : ℝ} (c : ℝ) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (c • u).hess = c • u.hess := rfl
@[simp] theorem dt_smul {α : ℝ≥0} {t₀ t₁ : ℝ} (c : ℝ) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (c • u).dt = c • u.dt := rfl

private theorem hasDerivWithinAt_of_tendstoUniformlyOn_Icc {t₀ t₁ : ℝ}
    {f : ℕ → ℝ → F} {f' : ℕ → ℝ → F} {g g' : ℝ → F}
    (hf : ∀ n, ∀ s ∈ Set.Icc t₀ t₁, HasDerivWithinAt (f n) (f' n s) (Set.Icc t₀ t₁) s)
    (hg' : ContinuousOn g' (Set.Icc t₀ t₁))
    (hf' : TendstoUniformlyOn f' g' atTop (Set.Icc t₀ t₁))
    (hfg : ∀ s ∈ Set.Icc t₀ t₁, Tendsto (fun n => f n s) atTop (𝓝 (g s)))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    HasDerivWithinAt g (g' t) (Set.Icc t₀ t₁) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc; rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  obtain ⟨δ, hδ, hg'δ⟩ := Metric.continuousWithinAt_iff.mp (hg' t ht) (c / 2) (by positivity)
  rw [Metric.tendstoUniformlyOn_iff] at hf'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf' (c / 2) (by positivity))
  refine ⟨δ, hδ, fun {s} hst hs => ?_⟩
  have hmvt (n : ℕ) (hn : n ≥ N) : ‖f n s - f n t - (s - t) • g' t‖ ≤ c * ‖s - t‖ := by
    let φ : ℝ → F := fun y => f n y - y • g' t
    have hφ : ∀ y ∈ Set.uIcc t s, HasDerivWithinAt φ (f' n y - g' t) (Set.uIcc t s) y := fun y hy =>
      ((hf n y (Set.uIcc_subset_Icc ht hs hy)).mono (Set.uIcc_subset_Icc ht hs)).sub
        (by
          simpa only [id_eq, one_smul] using
            (hasDerivWithinAt_id y (Set.uIcc t s)).smul_const (g' t))
    have hbd : ∀ y ∈ Set.uIcc t s, ‖f' n y - g' t‖ ≤ c := fun y hy => by
      have hyI := Set.uIcc_subset_Icc ht hs hy
      have hyt : dist y t < δ := by
        rw [Real.dist_eq] at hst ⊢
        have hab : |y - t| ≤ |s - t| := by
          rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact abs_le.mpr ⟨by linarith [abs_nonneg (s - t)], by linarith [le_abs_self (s - t)]⟩
          · exact abs_le.mpr ⟨by linarith [neg_abs_le (s - t)], by linarith [abs_nonneg (s - t)]⟩
        exact lt_of_le_of_lt hab hst
      have h1 : ‖f' n y - g' y‖ < c / 2 := by rw [← dist_eq_norm, dist_comm]; exact hN n hn y hyI
      have h2 : ‖g' y - g' t‖ < c / 2 := by rw [← dist_eq_norm]; exact hg'δ hyI hyt
      exact (norm_sub_le_norm_sub_add_norm_sub _ (g' y) _).trans (by linarith [h1, h2])
    have hres := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbd
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [φ] using by
      have hrw : f n s - s • g' t - (f n t - t • g' t) = f n s - f n t - (s - t) • g' t := by
        rw [sub_smul]; abel
      rwa [hrw] at hres
  exact le_of_tendsto (((hfg s hs).sub (hfg t ht)).sub_const _ |>.norm)
    (eventually_atTop.mpr ⟨N, hmvt⟩)

/-- Projection onto `u.val` as a continuous linear map of norm `≤ 1`. -/
def valueL {α : ℝ≥0} {t₀ t₁ : ℝ} :
    ParabolicC2HolderSpace α E t₀ t₁ F →L[ℝ] (ParabolicSlab E t₀ t₁ →ᵇ F) :=
  LinearMap.mkContinuous { toFun := val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_def]; linarith [norm_nonneg u.grad, norm_nonneg u.hess, norm_nonneg u.dt]

/-- Projection onto `u.grad` as a continuous linear map of norm `≤ 1`. -/
def spaceDerivL {α : ℝ≥0} {t₀ t₁ : ℝ} :
    ParabolicC2HolderSpace α E t₀ t₁ F →L[ℝ] (ParabolicSlab E t₀ t₁ →ᵇ (E →L[ℝ] F)) :=
  LinearMap.mkContinuous { toFun := grad, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_def]; linarith [norm_nonneg u.val, norm_nonneg u.hess, norm_nonneg u.dt]

/-- Projection onto `u.hess` as a continuous linear map of norm `≤ 1`. -/
def spaceSecondDerivL {α : ℝ≥0} {t₀ t₁ : ℝ} :
    ParabolicC2HolderSpace α E t₀ t₁ F →L[ℝ] ParabolicHolderSpace α E t₀ t₁ (E →L[ℝ] E →L[ℝ] F) :=
  LinearMap.mkContinuous { toFun := hess, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_def]; linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.dt]

/-- Projection onto `u.dt` as a continuous linear map of norm `≤ 1`. -/
def timeDerivL {α : ℝ≥0} {t₀ t₁ : ℝ} :
    ParabolicC2HolderSpace α E t₀ t₁ F →L[ℝ] ParabolicHolderSpace α E t₀ t₁ F :=
  LinearMap.mkContinuous { toFun := dt, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_def]; linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.hess]

@[simp] theorem valueL_apply {α : ℝ≥0} {t₀ t₁ : ℝ} (u : ParabolicC2HolderSpace α E t₀ t₁ F)
    (p : ParabolicSlab E t₀ t₁) : valueL u p = u.val p := rfl
@[simp] theorem spaceDerivL_apply {α : ℝ≥0} {t₀ t₁ : ℝ} (u : ParabolicC2HolderSpace α E t₀ t₁ F)
    (p : ParabolicSlab E t₀ t₁) : spaceDerivL u p = u.grad p := rfl
@[simp] theorem spaceSecondDerivL_apply {α : ℝ≥0} {t₀ t₁ : ℝ}
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) (p : ParabolicSlab E t₀ t₁) :
    spaceSecondDerivL u p = u.hess p := rfl
@[simp] theorem timeDerivL_apply {α : ℝ≥0} {t₀ t₁ : ℝ} (u : ParabolicC2HolderSpace α E t₀ t₁ F)
    (p : ParabolicSlab E t₀ t₁) : timeDerivL u p = u.dt p := rfl

/-- `ParabolicC2HolderSpace α E t₀ t₁ F` is a Banach space whenever `F` is complete. -/
instance instCompleteSpace {α : ℝ≥0} {t₀ t₁ : ℝ} [CompleteSpace F] :
    CompleteSpace (ParabolicC2HolderSpace α E t₀ t₁ F) := by
  have := holderSpace_completeSpace α (ParabolicSlab E t₀ t₁) (E →L[ℝ] E →L[ℝ] F)
  have := holderSpace_completeSpace α (ParabolicSlab E t₀ t₁) F
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete (valueL.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨g₁, hg₁⟩ := cauchySeq_tendsto_of_complete
    (spaceDerivL.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨g₂, hg₂⟩ := cauchySeq_tendsto_of_complete
    (spaceSecondDerivL.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨gt, hgt⟩ := cauchySeq_tendsto_of_complete
    (timeDerivL.uniformContinuous.comp_cauchySeq hu)
  have hdf1 (t : Set.Icc t₀ t₁) (x : E) : HasFDerivAt (fun y => g₀ ⟨y, t⟩) (g₁ ⟨x, t⟩) x := by
    have hpt (y : E) : Tendsto (fun n => (u n).val ⟨y, t⟩) atTop (𝓝 (g₀ ⟨y, t⟩)) :=
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg₀).tendsto_at ⟨y, t⟩
    exact hasFDerivAt_of_tendstoUniformly
      ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg₁).comp
        (fun y : E => ParabolicSlab.mk y t))
      (fun n y => (u n).hasFDeriv_val t y) hpt x
  have hdf2 (t : Set.Icc t₀ t₁) (x : E) : HasFDerivAt (fun y => g₁ ⟨y, t⟩) (g₂ ⟨x, t⟩) x := by
    have hpt (y : E) : Tendsto (fun n => (u n).grad ⟨y, t⟩) atTop (𝓝 (g₁ ⟨y, t⟩)) :=
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg₁).tendsto_at ⟨y, t⟩
    exact hasFDerivAt_of_tendstoUniformly
      ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
        (holderSpace_toBCFCLM.continuous.continuousAt.tendsto.comp hg₂)).comp
        (fun y : E => ParabolicSlab.mk y t)) (fun n y => (u n).hasFDeriv_grad t y) hpt x
  have hdt (x : E) (t : Set.Icc t₀ t₁) :
      HasDerivWithinAt (fun s => if hs : s ∈ Set.Icc t₀ t₁ then g₀ ⟨x, ⟨s, hs⟩⟩ else 0)
        (gt ⟨x, t⟩) (Set.Icc t₀ t₁) t.1 := by
    let G' : ℝ → F := fun s => if hs : s ∈ Set.Icc t₀ t₁ then gt ⟨x, ⟨s, hs⟩⟩ else 0
    have hG'c : ContinuousOn G' (Set.Icc t₀ t₁) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((holderSpace_continuous gt).comp (ParabolicSlab.continuous_mk.comp
        ((continuous_const (y := x)).prodMk continuous_id))).congr fun s => by
        change gt ⟨x, s⟩ = G' s.1; simp only [G', dite_eq_left s.2]
    have hunif_t : TendstoUniformlyOn (fun n s => if hs : s ∈ Set.Icc t₀ t₁ then
        (u n).dt ⟨x, ⟨s, hs⟩⟩ else 0) G' atTop (Set.Icc t₀ t₁) := by
      have htb := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
        (holderSpace_toBCFCLM.continuous.continuousAt.tendsto.comp hgt)
      rw [Metric.tendstoUniformly_iff] at htb; rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε; filter_upwards [htb ε hε] with n hn s hs
      simpa only [G', dite_eq_left hs, Function.comp_apply, holderSpace_toBCFCLM_apply,
        holderSpace_toBCF_apply, timeDerivL_apply] using hn ⟨x, ⟨s, hs⟩⟩
    have hpt (s : ℝ) (hs : s ∈ Set.Icc t₀ t₁) : Tendsto (fun n => if hs' : s ∈ Set.Icc t₀ t₁ then
        (u n).val ⟨x, ⟨s, hs'⟩⟩ else 0) atTop (𝓝 (if hs' : s ∈ Set.Icc t₀ t₁ then
        g₀ ⟨x, ⟨s, hs'⟩⟩ else 0)) := by
      have h0 : Tendsto (fun n => (u n).val ⟨x, ⟨s, hs⟩⟩) atTop (𝓝 (g₀ ⟨x, ⟨s, hs⟩⟩)) :=
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg₀).tendsto_at ⟨x, ⟨s, hs⟩⟩
      simpa only [dite_eq_left hs] using h0
    simpa only [G', dite_eq_left t.2] using hasDerivWithinAt_of_tendstoUniformlyOn_Icc
      (f := fun n s => if hs : s ∈ Set.Icc t₀ t₁ then (u n).val ⟨x, ⟨s, hs⟩⟩ else 0)
      (f' := fun n s => if hs : s ∈ Set.Icc t₀ t₁ then (u n).dt ⟨x, ⟨s, hs⟩⟩ else 0)
      (fun n s hs => by simpa only [dite_eq_left hs] using (u n).hasDeriv_time x ⟨s, hs⟩)
      hG'c hunif_t hpt t.2
  refine ⟨⟨g₀, g₁, g₂, gt, hdf1, hdf2, hdt⟩, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hnorm_eq (n : ℕ) : ‖u n - ⟨g₀, g₁, g₂, gt, hdf1, hdf2, hdt⟩‖ =
      ‖(u n).val - g₀‖ + ‖(u n).grad - g₁‖ + ‖(u n).hess - g₂‖ + ‖(u n).dt - gt‖ := rfl
  simp_rw [hnorm_eq]
  change Tendsto (fun n => ‖valueL (u n) - g₀‖ + ‖spaceDerivL (u n) - g₁‖ +
    ‖spaceSecondDerivL (u n) - g₂‖ + ‖timeDerivL (u n) - gt‖) atTop (𝓝 0)
  simpa only [add_zero, Function.comp_apply] using
    (((tendsto_iff_norm_sub_tendsto_zero.mp hg₀).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hg₁)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hg₂)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hgt)

/-- Time-Hölder `(1+α)/2` estimate for `Du`:
`‖Du(x, t) - Du(x, s)‖ ≤ (‖∂ₜu‖ + ‖D²u‖) |t-s|^{(1+α)/2}` (`Lad`, Ch. I, Lemma 1.1). -/
theorem norm_spaceDeriv_time_sub_le {α : ℝ≥0} {t₀ t₁ : ℝ}
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) (x : E) (t s : Set.Icc t₀ t₁) :
    ‖u.grad ⟨x, t⟩ - u.grad ⟨x, s⟩‖ ≤
      (‖u.dt‖ + ‖u.hess‖) * dist t.1 s.1 ^ ((1 + (α : ℝ)) / 2) := by
  by_cases hts : t = s
  · subst hts; simp [Real.zero_rpow (show (1 + (α : ℝ)) / 2 ≠ 0 by positivity)]
  have hhpos : 0 < Real.sqrt (dist t.1 s.1) :=
    Real.sqrt_pos.mpr (dist_pos.mpr fun h => hts (Subtype.ext h))
  let h := Real.sqrt (dist t.1 s.1)
  refine (u.grad ⟨x, t⟩ - u.grad ⟨x, s⟩).opNorm_le_bound (by positivity) fun v => ?_
  by_cases hv : v = 0; · subst hv; simp
  let w : E := (‖v‖⁻¹) • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let z : E := h • w
  have hz : ‖z‖ = h := by rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hhpos.le]
  let I₁ := (u.val ⟨x + z, t⟩ - u.val ⟨x + z, s⟩) - (u.val ⟨x, t⟩ - u.val ⟨x, s⟩)
  let I₂ := (u.val ⟨x + z, t⟩ - u.val ⟨x, t⟩ - u.grad ⟨x, t⟩ z) -
    (u.val ⟨x + z, s⟩ - u.val ⟨x, s⟩ - u.grad ⟨x, s⟩ z)
  have hsplit : h • (u.grad ⟨x, t⟩ - u.grad ⟨x, s⟩) w = I₁ - I₂ := by
    simp only [I₁, I₂, z, sub_apply, map_smul, smul_sub]; abel
  have hI₁ : ‖I₁‖ ≤ ‖u.dt‖ * h ^ (α : ℝ) * dist t.1 s.1 := by
    let ψ : ℝ → F := fun τ => if hτ : τ ∈ Set.Icc t₀ t₁ then
      u.val ⟨x + z, ⟨τ, hτ⟩⟩ - u.val ⟨x, ⟨τ, hτ⟩⟩ else 0
    have hψ : ∀ τ ∈ Set.uIcc s.1 t.1, HasDerivWithinAt ψ
        (if hτ : τ ∈ Set.Icc t₀ t₁ then u.dt ⟨x + z, ⟨τ, hτ⟩⟩ - u.dt ⟨x, ⟨τ, hτ⟩⟩ else 0)
        (Set.uIcc s.1 t.1) τ := fun τ hτ => by
      have hτI := Set.uIcc_subset_Icc s.2 t.2 hτ
      rw [dite_eq_left hτI]
      exact (((u.hasDeriv_time (x + z) ⟨τ, hτI⟩).mono (Set.uIcc_subset_Icc s.2 t.2)).sub
        ((u.hasDeriv_time x ⟨τ, hτI⟩).mono (Set.uIcc_subset_Icc s.2 t.2))).congr
        (fun a ha => by
          simp only [ψ, Pi.sub_apply, dite_eq_left (Set.uIcc_subset_Icc s.2 t.2 ha)])
        (by simp only [ψ, Pi.sub_apply, dite_eq_left hτI])
    have hbd : ∀ τ ∈ Set.uIcc s.1 t.1, ‖if hτ : τ ∈ Set.Icc t₀ t₁ then
        u.dt ⟨x + z, ⟨τ, hτ⟩⟩ - u.dt ⟨x, ⟨τ, hτ⟩⟩ else 0‖ ≤ ‖u.dt‖ * h ^ (α : ℝ) := fun τ hτ => by
      have hτI := Set.uIcc_subset_Icc s.2 t.2 hτ; rw [dite_eq_left hτI]
      simpa only [ParabolicSlab.dist_mk_same_time, dist_eq_norm, add_sub_cancel_left, hz] using
        holderSpace_norm_sub_apply_le u.dt ⟨x + z, ⟨τ, hτI⟩⟩ ⟨x, ⟨τ, hτI⟩⟩
    have hres := (convex_uIcc s.1 t.1).norm_image_sub_le_of_norm_hasDerivWithin_le hψ hbd
      Set.left_mem_uIcc Set.right_mem_uIcc
    have hψ_eq : ψ t.1 - ψ s.1 = I₁ := by
      simp only [ψ, I₁, dite_eq_left t.2, dite_eq_left s.2]; abel
    rw [hψ_eq, Real.norm_eq_abs, ← Real.dist_eq] at hres; exact hres
  have hI₂ : ‖I₂‖ ≤ ‖u.hess‖ * h ^ (α : ℝ) * h ^ 2 := by
    let γ : ℝ → F := fun r => (u.grad ⟨x + r • z, t⟩ - u.grad ⟨x + r • z, s⟩) z
    have hγ' : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt γ
        (((u.hess ⟨x + r • z, t⟩ - u.hess ⟨x + r • z, s⟩) z) z) (Set.Icc (0 : ℝ) 1) r :=
      fun r _ => by
        have hr : HasDerivAt (fun σ : ℝ => x + σ • z) z r := by
          simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const z).const_add x
        have h1 := (u.hasFDeriv_grad t (x + r • z)).comp_hasDerivAt r hr
        have h2 := (u.hasFDeriv_grad s (x + r • z)).comp_hasDerivAt r hr
        have d1 := (ContinuousLinearMap.apply ℝ F z).hasFDerivAt.comp_hasDerivAt r h1
        have d2 := (ContinuousLinearMap.apply ℝ F z).hasFDerivAt.comp_hasDerivAt r h2
        refine (((d1.sub d2).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)).congr
          (fun _ _ => by
            simp only [γ, Pi.sub_apply, Function.comp_apply,
              ContinuousLinearMap.apply_apply, sub_apply])
          (by
            simp only [γ, Pi.sub_apply, Function.comp_apply,
              ContinuousLinearMap.apply_apply, sub_apply])).congr_deriv
          (by simp only [ContinuousLinearMap.apply_apply, sub_apply])
    have hγ_bd : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
        ‖((u.hess ⟨x + σ • z, t⟩ - u.hess ⟨x + σ • z, s⟩) z) z‖ ≤ ‖u.hess‖ * h ^ (α : ℝ) * h ^ 2 :=
      fun σ _ => by
        have hh1 := ((u.hess ⟨x + σ • z, t⟩ - u.hess ⟨x + σ • z, s⟩) z).le_opNorm z
        have hh2 := (u.hess ⟨x + σ • z, t⟩ - u.hess ⟨x + σ • z, s⟩).le_opNorm z
        have hdiff := holderSpace_norm_sub_apply_le u.hess ⟨x + σ • z, t⟩ ⟨x + σ • z, s⟩
        rw [ParabolicSlab.dist_mk_same_space] at hdiff
        rw [hz] at hh1 hh2
        calc _ ≤ (‖u.hess ⟨x + σ • z, t⟩ - u.hess ⟨x + σ • z, s⟩‖ * h) * h :=
              hh1.trans (mul_le_mul_of_nonneg_right hh2 hhpos.le)
          _ ≤ (‖u.hess‖ * h ^ (α : ℝ) * h) * h :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff hhpos.le) hhpos.le
          _ = _ := by ring
    let φ : ℝ → F := fun r => (u.val ⟨x + r • z, t⟩ - r • u.grad ⟨x, t⟩ z) -
      (u.val ⟨x + r • z, s⟩ - r • u.grad ⟨x, s⟩ z)
    have hφ' : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (γ r - γ 0) (Set.Icc (0 : ℝ) 1) r :=
      fun r _ => by
        have hr : HasDerivAt (fun σ : ℝ => x + σ • z) z r := by
          simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const z).const_add x
        have d1 := ((u.hasFDeriv_val t (x + r • z)).comp_hasDerivAt r hr).sub
          (by simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const (u.grad ⟨x, t⟩ z))
        have d2 := ((u.hasFDeriv_val s (x + r • z)).comp_hasDerivAt r hr).sub
          (by simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const (u.grad ⟨x, s⟩ z))
        refine ((d1.sub d2).congr_deriv (by
          simp only [γ, sub_apply, zero_smul, add_zero]
          abel)).hasDerivWithinAt
    have hφ_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖γ r - γ 0‖ ≤ ‖u.hess‖ * h ^ (α : ℝ) * h ^ 2 :=
      fun r hr => ((convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hγ' hγ_bd
        (Set.left_mem_Icc.mpr zero_le_one) hr).trans (by
          rw [sub_zero, Real.norm_of_nonneg hr.1]
          exact mul_le_of_le_one_right (by positivity) hr.2)
    have hres := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hφ' hφ_bd
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hφ_eq : φ 1 - φ 0 = I₂ := by
      simp only [φ, I₂, one_smul, zero_smul, add_zero, sub_zero]; abel
    rw [hφ_eq, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hres; exact hres
  have hh2 : h ^ 2 = dist t.1 s.1 := Real.sq_sqrt dist_nonneg
  have htot : h * ‖(u.grad ⟨x, t⟩ - u.grad ⟨x, s⟩) w‖ ≤
      (‖u.dt‖ + ‖u.hess‖) * h ^ (α : ℝ) * h ^ 2 := by
    have := (congrArg norm hsplit).trans_le (norm_sub_le I₁ I₂)
    rw [norm_smul, Real.norm_of_nonneg hhpos.le] at this; rw [← hh2] at hI₁; linarith
  have hdiv : ‖(u.grad ⟨x, t⟩ - u.grad ⟨x, s⟩) w‖ ≤ (‖u.dt‖ + ‖u.hess‖) * h ^ (1 + (α : ℝ)) := by
    have hpow : (‖u.dt‖ + ‖u.hess‖) * h ^ (α : ℝ) * h ^ 2 =
        h * ((‖u.dt‖ + ‖u.hess‖) * h ^ (1 + (α : ℝ))) := by
      rw [Real.rpow_add hhpos, Real.rpow_one]; ring
    rw [hpow] at htot; exact le_of_mul_le_mul_left htot hhpos
  have hrpow : h ^ (1 + (α : ℝ)) = dist t.1 s.1 ^ ((1 + (α : ℝ)) / 2) := by
    dsimp [h]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul dist_nonneg]; congr 1; ring
  have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
  calc ‖(u.grad ⟨x, t⟩ - u.grad ⟨x, s⟩) v‖ = ‖v‖ * ‖(u.grad ⟨x, t⟩ - u.grad ⟨x, s⟩) w‖ := by
        conv_lhs => rw [hv_eq, map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg v)]
    _ ≤ ‖v‖ * ((‖u.dt‖ + ‖u.hess‖) * dist t.1 s.1 ^ ((1 + (α : ℝ)) / 2)) := by
        rw [← hrpow]; exact mul_le_mul_of_nonneg_left hdiv (norm_nonneg v)
    _ = _ := by ring

/-- Inclusion `valueHolderL : ParabolicC2HolderSpace α E t₀ t₁ F →L[ℝ] ParabolicHolderSpace α`
for `α ≤ 1`, with norm `≤ 5 * ‖u‖`. -/
def valueHolderL {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ} :
    ParabolicC2HolderSpace α E t₀ t₁ F →L[ℝ] ParabolicHolderSpace α E t₀ t₁ F :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ParabolicHolderSpace.ofSpatialTemporalHolder u.val u.val.continuous
          (fun p => u.val.norm_coe_le_norm p)
          (fun t => (holderWith_of_cutoff zero_lt_one (norm_nonneg u.grad) (norm_nonneg u.val)
            (fun x y hd => by
              have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
                (fun z _ => (u.hasFDeriv_val t z).differentiableAt)
                (fun z _ => by rw [(u.hasFDeriv_val t z).fderiv]; exact u.grad.norm_coe_le_norm _)
                (Set.mem_univ y) (Set.mem_univ x)
              have h1 := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd α.coe_nonneg
                (by exact_mod_cast hα : (α : ℝ) ≤ 1)
              rw [Real.rpow_one] at h1
              rw [← dist_eq_norm, ← dist_eq_norm] at hmv
              exact hmv.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
            (fun x y => by
              rw [dist_eq_norm]
              exact (norm_sub_le _ _).trans (by
                linarith [u.val.norm_coe_le_norm ⟨x, t⟩, u.val.norm_coe_le_norm ⟨y, t⟩]))).dist_le)
          (fun x => (holderWith_of_cutoff (α := α / 2) zero_lt_one (norm_nonneg u.dt)
            (norm_nonneg u.val) (fun t s hd => by
              have hα2 : (α : ℝ) / 2 ≤ 1 := by have : (α : ℝ) ≤ 1 := hα; linarith
              let φ : ℝ → F := fun τ => if hτ : τ ∈ Set.Icc t₀ t₁ then u.val ⟨x, ⟨τ, hτ⟩⟩ else 0
              have hmv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
                (f := φ) (f' := fun τ => if hτ : τ ∈ Set.Icc t₀ t₁ then u.dt ⟨x, ⟨τ, hτ⟩⟩ else 0)
                (fun τ hτ => by simpa only [dite_eq_left hτ] using u.hasDeriv_time x ⟨τ, hτ⟩)
                (fun τ hτ => by rw [dite_eq_left hτ]; exact holderSpace_norm_apply_le u.dt _)
                s.2 t.2
              rw [Subtype.dist_eq] at hd
              have h1 := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd (by positivity) hα2
              rw [Real.rpow_one] at h1
              dsimp only [φ] at hmv
              rw [dite_eq_left t.2, dite_eq_left s.2, ← dist_eq_norm, Real.norm_eq_abs,
                ← Real.dist_eq] at hmv
              simpa only [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_ofNat] using
                hmv.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
            (fun t s => by
              rw [dist_eq_norm]
              exact (norm_sub_le _ _).trans (by
                linarith [u.val.norm_coe_le_norm ⟨x, t⟩, u.val.norm_coe_le_norm ⟨x, s⟩]))).dist_le)
      map_add' := fun u v => holderSpace_ext fun p => rfl
      map_smul' := fun c u => holderSpace_ext fun p => rfl }
    5 fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (ParabolicHolderSpace.norm_ofSpatialTemporalHolder_le
        (norm_nonneg _) _ _ _ _ _).trans ?_
      simp only [Real.one_rpow, div_one]
      rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), norm_def]
      linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.hess, norm_nonneg u.dt]

/-- Spatial derivative into `ParabolicHolderSpace α` (`α ≤ 1`) with norm `≤ 5 * ‖u‖`. -/
def spaceDerivHolderL {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ} :
    ParabolicC2HolderSpace α E t₀ t₁ F →L[ℝ] ParabolicHolderSpace α E t₀ t₁ (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ParabolicHolderSpace.ofSpatialTemporalHolder u.grad u.grad.continuous
          (fun p => u.grad.norm_coe_le_norm p)
          (fun t => (holderWith_of_cutoff zero_lt_one (norm_nonneg u.hess) (norm_nonneg u.grad)
            (fun x y hd => by
              have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
                (fun z _ => (u.hasFDeriv_grad t z).differentiableAt)
                (fun z _ => by
                  rw [(u.hasFDeriv_grad t z).fderiv]; exact holderSpace_norm_apply_le u.hess _)
                (Set.mem_univ y) (Set.mem_univ x)
              have h1 := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd α.coe_nonneg
                (by exact_mod_cast hα : (α : ℝ) ≤ 1)
              rw [Real.rpow_one] at h1
              rw [← dist_eq_norm, ← dist_eq_norm] at hmv
              exact hmv.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
            (fun x y => by
              rw [dist_eq_norm]
              exact (norm_sub_le _ _).trans (by
                linarith [u.grad.norm_coe_le_norm ⟨x, t⟩,
                  u.grad.norm_coe_le_norm ⟨y, t⟩]))).dist_le)
          (fun x => (holderWith_of_cutoff (α := α / 2) zero_lt_one
            (add_nonneg (norm_nonneg u.dt) (norm_nonneg u.hess)) (norm_nonneg u.grad)
            (fun t s hd => by
              have hα1 : (α : ℝ) / 2 ≤ (1 + (α : ℝ)) / 2 := by
                have : (α : ℝ) ≤ 1 := hα; linarith
              rw [Subtype.dist_eq] at hd
              have h1 := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd (by positivity) hα1
              rw [dist_eq_norm]
              simpa only [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_ofNat] using
                (u.norm_spaceDeriv_time_sub_le x t s).trans
                  (mul_le_mul_of_nonneg_left h1 (add_nonneg (norm_nonneg _) (norm_nonneg _))))
            (fun t s => by
              rw [dist_eq_norm]
              exact (norm_sub_le _ _).trans (by
                linarith [u.grad.norm_coe_le_norm ⟨x, t⟩,
                  u.grad.norm_coe_le_norm ⟨x, s⟩]))).dist_le)
      map_add' := fun u v => holderSpace_ext fun p => rfl
      map_smul' := fun c u => holderSpace_ext fun p => rfl }
    5 fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (ParabolicHolderSpace.norm_ofSpatialTemporalHolder_le
        (norm_nonneg _) _ _ _ _ _).trans ?_
      simp only [Real.one_rpow, div_one]
      rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), norm_def]
      linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.hess, norm_nonneg u.dt]

@[simp] theorem valueHolderL_apply {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ}
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) (p : ParabolicSlab E t₀ t₁) :
    valueHolderL hα u p = u.val p := rfl
@[simp] theorem spaceDerivHolderL_apply {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ}
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) (p : ParabolicSlab E t₀ t₁) :
    spaceDerivHolderL hα u p = u.grad p := rfl

/-- Spatial directional derivative `u ↦ (p ↦ Du(p) v)` into `ParabolicHolderSpace α`. -/
def dirDerivHolderL {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ} (v : E) :
    ParabolicC2HolderSpace α E t₀ t₁ F →L[ℝ] ParabolicHolderSpace α E t₀ t₁ F :=
  (holderSpace_postCompCLM (ContinuousLinearMap.apply ℝ F v)).comp (spaceDerivHolderL hα)

/-- Second directional derivative `u ↦ (p ↦ D²u(p) v w)` into `ParabolicHolderSpace α`. -/
def dirSecondDerivHolderL {α : ℝ≥0} {t₀ t₁ : ℝ} (v w : E) :
    ParabolicC2HolderSpace α E t₀ t₁ F →L[ℝ] ParabolicHolderSpace α E t₀ t₁ F :=
  (holderSpace_postCompCLM ((ContinuousLinearMap.apply ℝ F w).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) v))).comp spaceSecondDerivL

@[simp] theorem dirDerivHolderL_apply {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ} (v : E)
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) (p : ParabolicSlab E t₀ t₁) :
    dirDerivHolderL hα v u p = u.grad p v := rfl
@[simp] theorem dirSecondDerivHolderL_apply {α : ℝ≥0} {t₀ t₁ : ℝ} (v w : E)
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) (p : ParabolicSlab E t₀ t₁) :
    dirSecondDerivHolderL v w u p = u.hess p v w := rfl

/-- Fixed-time trace `ParabolicC2HolderSpace α E t₀ t₁ F →L[ℝ] CkHolderSpace 2 α E F` of norm
`≤ 1`. -/
def traceAt {α : ℝ≥0} {t₀ t₁ : ℝ} (t : Set.Icc t₀ t₁) :
    ParabolicC2HolderSpace α E t₀ t₁ F →L[ℝ] CkHolderSpace 2 α E F :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        let e := (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)).symm.trans
          (continuousMultilinearCurryRightEquiv' ℝ 1 E F).symm
        have hcd1 : ContDiff ℝ (1 : ℕ) (fun x => u.grad ⟨x, t⟩) :=
          contDiff_one_iff_hasFDerivAt.mpr ⟨fun x => u.hess ⟨x, t⟩, ((holderSpace_continuous
            u.hess).comp (ParabolicSlab.isometry_mk_space t).continuous),
            fun x => u.hasFDeriv_grad t x⟩
        have hcd2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (fun x => u.val ⟨x, t⟩) := by
          rw [show ((2 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
            contDiff_succ_iff_fderiv]
          refine ⟨fun x => (u.hasFDeriv_val t x).differentiableAt, fun h => absurd h (by simp), ?_⟩
          rw [show fderiv ℝ (fun y => u.val ⟨y, t⟩) = fun y => u.grad ⟨y, t⟩ from
            funext fun y => (u.hasFDeriv_val t y).fderiv]; exact hcd1
        have h2eq : iteratedFDeriv ℝ 2 (fun y => u.val ⟨y, t⟩) = e ∘ (fun y => u.hess ⟨y, t⟩) := by
          ext x m
          have h1 : iteratedFDeriv ℝ 2 (fun y => u.val ⟨y, t⟩) x =
              (continuousMultilinearCurryRightEquiv' ℝ 1 E F).symm
                (iteratedFDeriv ℝ 1 (fderiv ℝ (fun y => u.val ⟨y, t⟩)) x) := by
            ext z
            exact congrArg (fun T => T z)
              (iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := fun y => u.val ⟨y, t⟩) (n := 1))
          have h2 : iteratedFDeriv ℝ 1 (fderiv ℝ (fun y => u.val ⟨y, t⟩)) x =
              (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)).symm (u.hess ⟨x, t⟩) := by
            ext v; rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
            have hfn : fderiv ℝ (fun y => u.val ⟨y, t⟩) = fun y => u.grad ⟨y, t⟩ :=
              funext fun y => (u.hasFDeriv_val t y).fderiv
            rw [hfn, (u.hasFDeriv_grad t x).fderiv]
          rw [h1, h2]; rfl
        have hhol2 : HolderWith (nnHolderNorm α (u.hess : ParabolicSlab E t₀ t₁ → _)) α
            (iteratedFDeriv ℝ 2 (fun y => u.val ⟨y, t⟩)) := by
          rw [h2eq]; refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
          rw [Function.comp_apply, Function.comp_apply, e.isometry.dist_eq]
          simpa only [ParabolicSlab.dist_mk_same_time] using
            (holderSpace_holderWith u.hess).dist_le ⟨x, t⟩ ⟨y, t⟩
        let M : ℕ → ℝ := fun m =>
          if m = 0 then ‖u.val‖ else if m = 1 then ‖u.grad‖ else ‖holderSpace_toBCF u.hess‖
        CkHolderSpace.ofBounds (fun y => u.val ⟨y, t⟩) hcd2 M (fun m hm x => by
          rcases m with _ | _ | n
          · rw [norm_iteratedFDeriv_zero]; exact u.val.norm_coe_le_norm ⟨x, t⟩
          · rw [norm_iteratedFDeriv_one, (u.hasFDeriv_val t x).fderiv]
            exact u.grad.norm_coe_le_norm ⟨x, t⟩
          · obtain rfl : n = 0 := by omega
            rw [h2eq, Function.comp_apply, e.norm_map]
            dsimp only [M]
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            simpa only [holderSpace_toBCF_apply] using
              (holderSpace_toBCF u.hess).norm_coe_le_norm ⟨x, t⟩)
          hhol2
      map_add' := fun u v => CkHolderSpace.ext fun x => rfl
      map_smul' := fun c u => CkHolderSpace.ext fun x => rfl }
    1 fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (CkHolderSpace.norm_ofBounds_le _ _ _ _ _).trans ?_
      have h0 : ((0 : Fin 3) : ℕ) = 0 := rfl
      have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
      have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
      rw [Fin.sum_univ_three, h0, h1, h2, one_mul, norm_def]
      simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      have hhess := holderSpace_norm_def u.hess
      linarith [norm_nonneg u.dt]

@[simp] theorem traceAt_apply {α : ℝ≥0} {t₀ t₁ : ℝ} (t : Set.Icc t₀ t₁)
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) (x : E) : traceAt t u x = u.val ⟨x, t⟩ := rfl

theorem norm_traceAt_le {α : ℝ≥0} {t₀ t₁ : ℝ} (t : Set.Icc t₀ t₁)
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) : ‖traceAt t u‖ ≤ ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans ((mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg u)).trans_eq (one_mul _))

/-- Ehrling `δ`-interpolation for `‖u.grad‖ ≤ δ * ‖u.hess‖ + (2 / δ) * ‖u.val‖` (`δ > 0`). -/
theorem norm_spaceDeriv_le_interp {α : ℝ≥0} {t₀ t₁ : ℝ}
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) {δ : ℝ} (hδ : 0 < δ) :
    ‖u.grad‖ ≤ δ * ‖u.hess‖ + (2 / δ) * ‖u.val‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_
  refine (u.grad p).opNorm_le_bound (by positivity) fun v => ?_
  by_cases hv : v = 0; · subst hv; simp
  let w : E := (‖v‖⁻¹) • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let φ : ℝ → F := fun r => u.val ⟨p.space + r • w, p.time⟩ - r • u.grad p w
  have hφ : ∀ r ∈ Set.Icc (0 : ℝ) δ, HasDerivWithinAt φ (u.grad ⟨p.space + r • w, p.time⟩ w -
      u.grad p w) (Set.Icc (0 : ℝ) δ) r := fun r _ => by
    have hr : HasDerivAt (fun σ : ℝ => p.space + σ • w) w r := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const w).const_add p.space
    exact (((u.hasFDeriv_val p.time (p.space + r • w)).comp_hasDerivAt r hr).sub
      (by simpa only [id_eq, one_smul] using
        (hasDerivAt_id r).smul_const (u.grad p w))).hasDerivWithinAt
  have hbd : ∀ r ∈ Set.Icc (0 : ℝ) δ,
      ‖u.grad ⟨p.space + r • w, p.time⟩ w - u.grad p w‖ ≤ δ * ‖u.hess‖ := fun r hr => by
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (u.hasFDeriv_grad p.time z).differentiableAt)
      (fun z _ => by
        rw [(u.hasFDeriv_grad p.time z).fderiv]; exact holderSpace_norm_apply_le u.hess _)
      (Set.mem_univ p.space) (Set.mem_univ (p.space + r • w))
    have hmv' : ‖u.grad ⟨p.space + r • w, p.time⟩ - u.grad p‖ ≤ ‖u.hess‖ * δ :=
      hmv.trans (by
        rw [add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_of_nonneg hr.1]
        exact mul_le_mul_of_nonneg_left hr.2 (norm_nonneg u.hess))
    have h1 : ‖(u.grad ⟨p.space + r • w, p.time⟩ - u.grad p) w‖ ≤ δ * ‖u.hess‖ :=
      ((u.grad ⟨p.space + r • w, p.time⟩ - u.grad p).le_opNorm w).trans (by
        rw [hw, mul_one, mul_comm]; exact hmv')
    simpa only [sub_apply] using h1
  have hm := (convex_Icc (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbd
    (Set.left_mem_Icc.mpr hδ.le) (Set.right_mem_Icc.mpr hδ.le)
  have hu : ‖u.val ⟨p.space + δ • w, p.time⟩ - u.val p‖ ≤ 2 * ‖u.val‖ := (norm_sub_le _ _).trans
    (by linarith [u.val.norm_coe_le_norm ⟨p.space + δ • w, p.time⟩, u.val.norm_coe_le_norm p])
  have hδg : δ * ‖u.grad p w‖ ≤ 2 * ‖u.val‖ + δ ^ 2 * ‖u.hess‖ := by
    have htr : ‖δ • u.grad p w‖ ≤ ‖u.val ⟨p.space + δ • w, p.time⟩ - u.val p‖ + ‖φ δ - φ 0‖ := by
      have : δ • u.grad p w = (u.val ⟨p.space + δ • w, p.time⟩ - u.val p) - (φ δ - φ 0) := by
        simp [φ]
      rw [this]; exact norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg hδ.le] at htr; rw [sub_zero, Real.norm_of_nonneg hδ.le] at hm
    nlinarith
  have hdiv : ‖u.grad p w‖ ≤ δ * ‖u.hess‖ + (2 / δ) * ‖u.val‖ := by
    rw [← mul_le_mul_iff_right₀ hδ]
    calc δ * ‖u.grad p w‖ ≤ 2 * ‖u.val‖ + δ ^ 2 * ‖u.hess‖ := hδg
      _ = δ * (δ * ‖u.hess‖ + (2 / δ) * ‖u.val‖) := by field_simp; ring
  have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
  calc ‖u.grad p v‖ = ‖v‖ * ‖u.grad p w‖ := by
        conv_lhs => rw [hv_eq, map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg v)]
    _ ≤ ‖v‖ * (δ * ‖u.hess‖ + (2 / δ) * ‖u.val‖) := mul_le_mul_of_nonneg_left hdiv (norm_nonneg v)
    _ = _ := by ring

/-- Ehrling `ε`-interpolation for `Du` (`0 ≤ α < 1`, `ε > 0`):
`‖Du‖_{C^{α,α/2}} ≤ ε ‖u‖_{C^{2+α,1+α/2}} + C(ε) ‖u‖_∞` (`Lad`, Ch. I). -/
theorem spaceDeriv_interpolation {α : ℝ≥0} (hα : α < 1) {t₀ t₁ : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ParabolicC2HolderSpace α E t₀ t₁ F,
      ‖spaceDerivHolderL hα.le u‖ ≤ ε * ‖u‖ + C * ‖u.val‖ := by
  have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr hα
  let r₀ : ℝ := (min (ε / 6) 1) ^ ((1 - (α : ℝ))⁻¹)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (lt_min (by positivity) zero_lt_one) _
  have hr₀_pow : r₀ ^ (1 - (α : ℝ)) = min (ε / 6) 1 :=
    Real.rpow_inv_rpow (lt_min (by positivity) zero_lt_one).le h1α.ne'
  let ρ₀ : ℝ := (ε / 6) ^ 2
  have hρ₀_pos : 0 < ρ₀ := by positivity
  let K : ℝ := 1 + 2 / r₀ ^ (α : ℝ) + 2 / ρ₀ ^ ((α : ℝ) / 2)
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (by
    have := div_nonneg zero_le_two (Real.rpow_nonneg hr₀_pos.le (α : ℝ))
    have := div_nonneg zero_le_two (Real.rpow_nonneg hρ₀_pos.le ((α : ℝ) / 2))
    dsimp [K]; linarith)
  let δ : ℝ := ε / (3 * K)
  have hδpos : 0 < δ := by positivity
  refine ⟨6 * K ^ 2 / ε, by positivity, fun u => ?_⟩
  let Cx := Real.toNNReal (r₀ ^ (1 - (α : ℝ)) * ‖u.hess‖ + (2 / r₀ ^ (α : ℝ)) * ‖u.grad‖)
  let Ct := Real.toNNReal (Real.sqrt ρ₀ * (‖u.dt‖ + ‖u.hess‖) +
    (2 / ρ₀ ^ ((α : ℝ) / 2)) * ‖u.grad‖)
  have hx (t : Set.Icc t₀ t₁) := (holderWith_of_cutoff hr₀_pos
    (mul_nonneg (Real.rpow_nonneg hr₀_pos.le _) (norm_nonneg _)) (norm_nonneg u.grad)
    (fun x y hd => by
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (u.hasFDeriv_grad t z).differentiableAt)
        (fun z _ => by rw [(u.hasFDeriv_grad t z).fderiv]; exact holderSpace_norm_apply_le u.hess _)
        (Set.mem_univ y) (Set.mem_univ x)
      have hsplit : dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
        by_cases hxy : dist x y = 0
        · simp [hxy, Real.zero_rpow h1α.ne']
        · rw [← Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm hxy))]; ring_nf; simp
      rw [← dist_eq_norm, ← dist_eq_norm] at hmv
      calc dist (u.grad ⟨x, t⟩) (u.grad ⟨y, t⟩) ≤ ‖u.hess‖ * dist x y := hmv
        _ = (‖u.hess‖ * dist x y ^ (1 - (α : ℝ))) * dist x y ^ (α : ℝ) := by
            rw [mul_assoc, ← hsplit]
        _ ≤ (r₀ ^ (1 - (α : ℝ)) * ‖u.hess‖) * dist x y ^ (α : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
            rw [mul_comm ‖u.hess‖]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow dist_nonneg hd h1α.le) (norm_nonneg _))
    (fun x y => by
      rw [dist_eq_norm]; exact (norm_sub_le _ _).trans
        (by linarith [u.grad.norm_coe_le_norm ⟨x, t⟩, u.grad.norm_coe_le_norm ⟨y, t⟩]))).dist_le
  have ht (x : E) := (holderWith_of_cutoff (α := α / 2)
    (f := fun t : Set.Icc t₀ t₁ => u.grad ⟨x, t⟩) (r₀ := ρ₀)
    (K₁ := Real.sqrt ρ₀ * (‖u.dt‖ + ‖u.hess‖)) (M := ‖u.grad‖) hρ₀_pos
    (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (norm_nonneg u.grad)
    (fun (t s : Set.Icc t₀ t₁) hd => by
      have hsplit : dist t.1 s.1 ^ ((1 + (α : ℝ)) / 2) =
          Real.sqrt (dist t.1 s.1) * dist t.1 s.1 ^ ((α : ℝ) / 2) := by
        by_cases hts : dist t.1 s.1 = 0
        · simp [hts, Real.zero_rpow (show (1 + (α : ℝ)) / 2 ≠ 0 by positivity)]
        · rw [Real.sqrt_eq_rpow, ← Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm hts))]
          congr 1; ring
      rw [Subtype.dist_eq] at hd
      rw [dist_eq_norm]; simp only [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_ofNat]
      calc ‖u.grad ⟨x, t⟩ - u.grad ⟨x, s⟩‖
          ≤ (‖u.dt‖ + ‖u.hess‖) * dist t.1 s.1 ^ ((1 + (α : ℝ)) / 2) :=
            u.norm_spaceDeriv_time_sub_le x t s
        _ = (Real.sqrt (dist t.1 s.1) * (‖u.dt‖ + ‖u.hess‖)) * dist t.1 s.1 ^ ((α : ℝ) / 2) := by
            rw [hsplit]; ring
        _ ≤ (Real.sqrt ρ₀ * (‖u.dt‖ + ‖u.hess‖)) * dist t.1 s.1 ^ ((α : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd)
              (by positivity)) (Real.rpow_nonneg dist_nonneg _))
    (fun (t s : Set.Icc t₀ t₁) => by
      rw [dist_eq_norm]; exact (norm_sub_le _ _).trans
        (by linarith [u.grad.norm_coe_le_norm ⟨x, t⟩, u.grad.norm_coe_le_norm ⟨x, s⟩]))).dist_le
  let v := ParabolicHolderSpace.ofSpatialTemporalHolder (Cx := Cx) (Ct := Ct)
    u.grad u.grad.continuous (fun p => u.grad.norm_coe_le_norm p) hx (fun x t s => by
      simpa only [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_ofNat] using ht x t s)
  have heq : spaceDerivHolderL hα.le u = v := holderSpace_ext fun p => rfl
  have hbd_v := ParabolicHolderSpace.norm_ofSpatialTemporalHolder_le (Cx := Cx) (Ct := Ct)
    (norm_nonneg u.grad) u.grad u.grad.continuous (fun p => u.grad.norm_coe_le_norm p) hx
    (fun x t s => by
      simpa only [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_ofNat] using ht x t s)
  have hCx_le : (Cx : ℝ) ≤ (ε / 6) * ‖u.hess‖ + (2 / r₀ ^ (α : ℝ)) * ‖u.grad‖ := by
    dsimp only [Cx]
    rw [Real.coe_toNNReal _ (add_nonneg (mul_nonneg (Real.rpow_nonneg hr₀_pos.le _) (norm_nonneg _))
      (mul_nonneg (div_nonneg zero_le_two (Real.rpow_nonneg hr₀_pos.le _)) (norm_nonneg _))),
      hr₀_pow]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left (ε / 6) 1) (norm_nonneg u.hess)) le_rfl
  have hCt_le : (Ct : ℝ) ≤
      (ε / 6) * (‖u.dt‖ + ‖u.hess‖) + (2 / ρ₀ ^ ((α : ℝ) / 2)) * ‖u.grad‖ := by
    have hsqrt_ρ₀ : Real.sqrt ρ₀ = ε / 6 := Real.sqrt_sq (by positivity)
    dsimp only [Ct]
    rw [Real.coe_toNNReal _ (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      (mul_nonneg (div_nonneg zero_le_two (Real.rpow_nonneg hρ₀_pos.le _)) (norm_nonneg _))),
      hsqrt_ρ₀]
  have hint := u.norm_spaceDeriv_le_interp hδpos
  have hKd : K * (δ * ‖u.hess‖ + (2 / δ) * ‖u.val‖) =
      (ε / 3) * ‖u.hess‖ + (6 * K ^ 2 / ε) * ‖u.val‖ := by
    dsimp [δ]; field_simp; ring
  have hhess_le : ‖u.hess‖ ≤ ‖u‖ := by
    rw [norm_def]; linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.dt]
  have hdt_hess : ‖u.dt‖ + 2 * ‖u.hess‖ ≤ 2 * ‖u‖ := by
    rw [norm_def]
    linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.hess, norm_nonneg u.dt]
  rw [heq]
  calc ‖v‖ ≤ ‖u.grad‖ + Cx + Ct := hbd_v
    _ ≤ K * ‖u.grad‖ + (ε / 6) * (‖u.dt‖ + 2 * ‖u.hess‖) := by
        have hKmul : K * ‖u.grad‖ = ‖u.grad‖ + (2 / r₀ ^ (α : ℝ)) * ‖u.grad‖ +
            (2 / ρ₀ ^ ((α : ℝ) / 2)) * ‖u.grad‖ := by dsimp [K]; ring
        have hεmul : (ε / 6) * (‖u.dt‖ + 2 * ‖u.hess‖) =
            (ε / 6) * ‖u.hess‖ + (ε / 6) * (‖u.dt‖ + ‖u.hess‖) := by ring
        linarith [hCx_le, hCt_le, hKmul, hεmul]
    _ ≤ K * (δ * ‖u.hess‖ + (2 / δ) * ‖u.val‖) + (ε / 6) * (2 * ‖u‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hint hKpos.le)
          (mul_le_mul_of_nonneg_left hdt_hess (by positivity))
    _ = (ε / 3) * ‖u.hess‖ + (ε / 3) * ‖u‖ + (6 * K ^ 2 / ε) * ‖u.val‖ := by rw [hKd]; ring
    _ ≤ (ε / 3) * ‖u‖ + (ε / 3) * ‖u‖ + (6 * K ^ 2 / ε) * ‖u.val‖ := by gcongr
    _ ≤ ε * ‖u‖ + (6 * K ^ 2 / ε) * ‖u.val‖ := by
        have hsum : (ε / 3) * ‖u‖ + (ε / 3) * ‖u‖ = (2 / 3) * (ε * ‖u‖) := by ring
        linarith [mul_nonneg hε.le (norm_nonneg u)]

/-- Spatial-seminorm Ehrling interpolation corollary: `‖u.grad‖ + [Du]_x ≤ ε ‖u‖ + C(ε) ‖u.val‖`. -/
theorem spaceDeriv_spatial_interpolation {α : ℝ≥0} (hα : α < 1) {t₀ t₁ : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ParabolicC2HolderSpace α E t₀ t₁ F,
      ‖u.grad‖ + (ParabolicHolderSpace.spatialHolderSeminorm (spaceDerivHolderL hα.le u) : ℝ) ≤
        ε * ‖u‖ + C * ‖u.val‖ := by
  obtain ⟨C, hC, hint⟩ := spaceDeriv_interpolation (E := E) (F := F) (t₀ := t₀) (t₁ := t₁) hα hε
  refine ⟨C, hC, fun u => ?_⟩
  have hbcf : ‖holderSpace_toBCF (spaceDerivHolderL hα.le u)‖ = ‖u.grad‖ := by
    apply le_antisymm <;> refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p => ?_
    · rw [holderSpace_toBCF_apply, spaceDerivHolderL_apply]; exact u.grad.norm_coe_le_norm p
    · have : u.grad p = holderSpace_toBCF (spaceDerivHolderL hα.le u) p := rfl
      rw [this]; exact (holderSpace_toBCF _).norm_coe_le_norm p
  have h2 := NNReal.coe_le_coe.mpr (ParabolicHolderSpace.spatialHolderSeminorm_le
    (spaceDerivHolderL hα.le u))
  have hdef := holderSpace_norm_def (spaceDerivHolderL hα.le u)
  rw [hbcf] at hdef; linarith [hint u]

end ParabolicC2HolderSpace
end ParabolicC2Holder

section ParabolicOperator

/-- Left multiplication by a scalar `C^{α,α/2}` coefficient as a CLM on `ParabolicHolderSpace`. -/
def ParabolicHolderSpace.mulLeftL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {t₀ t₁ : ℝ}
    (a : ParabolicHolderSpace α E t₀ t₁ ℝ) :
    ParabolicHolderSpace α E t₀ t₁ F →L[ℝ] ParabolicHolderSpace α E t₀ t₁ F :=
  holderSpace_compBilinear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) a

@[simp] theorem ParabolicHolderSpace.mulLeftL_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {t₀ t₁ : ℝ}
    (a : ParabolicHolderSpace α E t₀ t₁ ℝ) (u : ParabolicHolderSpace α E t₀ t₁ F)
    (p : ParabolicSlab E t₀ t₁) : ParabolicHolderSpace.mulLeftL a u p = a p • u p := rfl

theorem ParabolicHolderSpace.norm_mulLeftL_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {t₀ t₁ : ℝ}
    (a : ParabolicHolderSpace α E t₀ t₁ ℝ) (u : ParabolicHolderSpace α E t₀ t₁ F) :
    ‖ParabolicHolderSpace.mulLeftL a u‖ ≤ ‖a‖ * ‖u‖ := by
  have h1 := (holderSpace_compBilinear (α := α) (X := ParabolicSlab E t₀ t₁)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) a).le_opNorm u
  have h2 := (holderSpace_compBilinear (α := α) (X := ParabolicSlab E t₀ t₁)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)).le_opNorm a
  have hB := holderSpace_norm_compBilinear_le (α := α) (X := ParabolicSlab E t₀ t₁)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
  have hlsmul : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  exact h1.trans ((mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right
    (hB.trans hlsmul) (norm_nonneg a))) (norm_nonneg u)).trans_eq (by rw [one_mul]))

/-- Second-order linear parabolic operator `u ↦ ∂ₜu - ∑ᵢⱼ aⁱʲ ∂ᵢⱼu - ∑ᵢ bⁱ ∂ᵢu - c u`
on `EuclideanSpace ℝ (Fin d) × [t₀, t₁]` with `C^{α,α/2}` coefficients (`α ≤ 1`). -/
def ParabolicC2HolderSpace.parabolicOp {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ}
    (a : Fin d → Fin d → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ)
    (b : Fin d → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ)
    (c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ →L[ℝ]
      ParabolicHolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ :=
  ParabolicC2HolderSpace.timeDerivL -
    (∑ i : Fin d, ∑ j : Fin d, (ParabolicHolderSpace.mulLeftL (a i j)).comp
      (ParabolicC2HolderSpace.dirSecondDerivHolderL
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
    (∑ i : Fin d, (ParabolicHolderSpace.mulLeftL (b i)).comp
      (ParabolicC2HolderSpace.dirDerivHolderL hα (EuclideanSpace.single i 1))) -
    (ParabolicHolderSpace.mulLeftL c).comp (ParabolicC2HolderSpace.valueHolderL hα)

@[simp] theorem ParabolicC2HolderSpace.parabolicOp_apply {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {t₀ t₁ : ℝ}
    (a : Fin d → Fin d → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ)
    (b : Fin d → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ)
    (c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ)
    (p : ParabolicSlab (EuclideanSpace ℝ (Fin d)) t₀ t₁) :
    ParabolicC2HolderSpace.parabolicOp hα a b c u p = u.dt p -
      (∑ i : Fin d, ∑ j : Fin d, a i j p * u.hess p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) -
      (∑ i : Fin d, b i p * u.grad p (EuclideanSpace.single i 1)) - c p * u.val p := by
  change holderSpace_evalCLM p (ParabolicC2HolderSpace.parabolicOp hα a b c u) = _
  simp only [parabolicOp, sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
    map_sub, map_sum, holderSpace_evalCLM_apply, ParabolicHolderSpace.mulLeftL_apply,
    timeDerivL_apply, dirSecondDerivHolderL_apply, dirDerivHolderL_apply, valueHolderL_apply,
    smul_eq_mul]

/-- Operator norm bound for `parabolicOp`. -/
theorem ParabolicC2HolderSpace.norm_parabolicOp_le {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ}
    (a : Fin d → Fin d → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ)
    (b : Fin d → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ)
    (c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) t₀ t₁ ℝ) :
    ‖ParabolicC2HolderSpace.parabolicOp hα a b c u‖ ≤
      (1 + (∑ i : Fin d, ∑ j : Fin d, ‖a i j‖) + 5 * (∑ i : Fin d, ‖b i‖) + 5 * ‖c‖) * ‖u‖ := by
  have hdt : ‖ParabolicC2HolderSpace.timeDerivL u‖ ≤ ‖u‖ := by
    change ‖u.dt‖ ≤ ‖u‖
    rw [norm_def]; linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.hess]
  have ha_t (i j : Fin d) :
      ‖ParabolicHolderSpace.mulLeftL (a i j) (ParabolicC2HolderSpace.dirSecondDerivHolderL
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u)‖ ≤ ‖a i j‖ * ‖u‖ := by
    refine (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans (mul_le_mul_of_nonneg_left ?_
      (norm_nonneg _))
    have hL : ‖((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          (EuclideanSpace.single i (1 : ℝ))))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
      have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
      have hj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
      exact ((T _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (T.le_opNorm _)
        (norm_nonneg _)) |>.trans_eq (by rw [hi, hj]; ring)
    have h2 : ‖u.hess‖ ≤ ‖u‖ := by
      rw [norm_def]; linarith [norm_nonneg u.val, norm_nonneg u.grad, norm_nonneg u.dt]
    exact (norm_holderSpace_postCompCLM_le _ u.hess).trans
      ((mul_le_mul hL h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hb_t (i : Fin d) :
      ‖ParabolicHolderSpace.mulLeftL (b i) (ParabolicC2HolderSpace.dirDerivHolderL hα
        (EuclideanSpace.single i 1) u)‖ ≤ 5 * ‖b i‖ * ‖u‖ := by
    have hL : ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
      have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
      simpa only [hi, mul_one, one_mul, ContinuousLinearMap.apply_apply] using
        T.le_opNorm (EuclideanSpace.single i 1)
    have hsd : ‖ParabolicC2HolderSpace.spaceDerivHolderL hα u‖ ≤ 5 * ‖u‖ :=
      (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg u))
    have hdir : ‖ParabolicC2HolderSpace.dirDerivHolderL hα (EuclideanSpace.single i 1) u‖ ≤
        5 * ‖u‖ :=
      (norm_holderSpace_postCompCLM_le _ _).trans
        ((mul_le_mul hL hsd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    exact (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans
      ((mul_le_mul_of_nonneg_left hdir (norm_nonneg _)).trans_eq (by ring))
  have hc_t : ‖ParabolicHolderSpace.mulLeftL c (ParabolicC2HolderSpace.valueHolderL hα u)‖ ≤
      5 * ‖c‖ * ‖u‖ :=
    (ParabolicHolderSpace.norm_mulLeftL_le _ _).trans ((mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg u)))
      (norm_nonneg _)).trans_eq (by ring))
  have hsum_a : ‖∑ i : Fin d, ∑ j : Fin d, ParabolicHolderSpace.mulLeftL (a i j)
      (ParabolicC2HolderSpace.dirSecondDerivHolderL (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) u)‖ ≤ (∑ i : Fin d, ∑ j : Fin d, ‖a i j‖) * ‖u‖ := by
    rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ha_t i j)
  have hsum_b : ‖∑ i : Fin d, ParabolicHolderSpace.mulLeftL (b i)
      (ParabolicC2HolderSpace.dirDerivHolderL hα (EuclideanSpace.single i 1) u)‖ ≤
      5 * (∑ i : Fin d, ‖b i‖) * ‖u‖ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb_t i)
  calc ‖ParabolicC2HolderSpace.parabolicOp hα a b c u‖
      ≤ ‖ParabolicC2HolderSpace.timeDerivL u‖ +
          ‖∑ i : Fin d, ∑ j : Fin d, ParabolicHolderSpace.mulLeftL (a i j)
            (ParabolicC2HolderSpace.dirSecondDerivHolderL (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) u)‖ +
          ‖∑ i : Fin d, ParabolicHolderSpace.mulLeftL (b i)
            (ParabolicC2HolderSpace.dirDerivHolderL hα (EuclideanSpace.single i 1) u)‖ +
          ‖ParabolicHolderSpace.mulLeftL c (ParabolicC2HolderSpace.valueHolderL hα u)‖ := by
        simp only [parabolicOp, sub_apply, sum_apply,
          ContinuousLinearMap.comp_apply]
        linarith [norm_sub_le (timeDerivL u - ∑ i, ∑ j, ParabolicHolderSpace.mulLeftL (a i j)
            (dirSecondDerivHolderL (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u) -
            ∑ i, ParabolicHolderSpace.mulLeftL (b i)
              (dirDerivHolderL hα (EuclideanSpace.single i 1) u))
            (ParabolicHolderSpace.mulLeftL c (valueHolderL hα u)),
          norm_sub_le (timeDerivL u - ∑ i, ∑ j, ParabolicHolderSpace.mulLeftL (a i j)
            (dirSecondDerivHolderL (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u))
            (∑ i, ParabolicHolderSpace.mulLeftL (b i)
              (dirDerivHolderL hα (EuclideanSpace.single i 1) u)),
          norm_sub_le (timeDerivL u) (∑ i, ∑ j, ParabolicHolderSpace.mulLeftL (a i j)
            (dirSecondDerivHolderL (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) u))]
    _ ≤ 1 * ‖u‖ + (∑ i : Fin d, ∑ j : Fin d, ‖a i j‖) * ‖u‖ + 5 * (∑ i : Fin d, ‖b i‖) * ‖u‖ +
          5 * ‖c‖ * ‖u‖ := by linarith
    _ = _ := by ring

end ParabolicOperator

end

end AnalysisBase.Holder
