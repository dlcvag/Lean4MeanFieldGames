/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel

/-!
# Weak derivatives in the hybrid torus model

Native Haar-measure classes are tested through smooth periodic Euclidean lifts.
The interior-bump separation argument below is adapted and modified from
`StationaryMFG/Periodic/WeakDerivative.lean` (Apache 2.0, Diogo Gomes).
The semantic definitions are imported from `Spec/Domains/Torus` through `TorusModel`.
Stationary-solution definitions and the weak-test construction remain in this proved module.

Source: `StationaryMFG/Periodic/WeakDerivative.lean` (Diogo Gomes, Apache 2.0) and, through
`Papers/FerreiraGomesUcer2025/Spec/Solutions.lean` of an earlier version of this repository,
`StationaryMFG/challenges/MainTheorems.lean` (Diogo Gomes, Apache 2.0). This file is modified from
it (modified). Source commit: `StationaryMFG` commit `d416e0a` (2026-05-28) for
`Periodic/WeakDerivative.lean`, and `68fc40d` (2026-10-19) for `challenges/MainTheorems.lean`. See
`NOTICE.md`.
-/

open MeasureTheory Set Function Filter
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Domains

noncomputable section

/-- Every continuous scalar function is bounded on the half-open Euclidean cell. -/
theorem continuous_boundedOn_cell {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) : ∃ C : ℝ, ∀ x ∈ euclideanCell d, ‖φ x‖ ≤ C := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcompact : IsCompact ((WithLp.toLp 2) '' K) :=
    hK.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image hφ.norm.continuousOn
  refine ⟨C, fun x hx => hC ⟨x, ?_, rfl⟩⟩
  refine ⟨WithLp.ofLp x, ?_, rfl⟩
  exact fun i _ => ⟨(hx i).1.le, (hx i).2⟩

/-- Multiplying a cell-integrable function by a continuous test preserves integrability. -/
theorem integrable_mul_continuous_cell {d : ℕ} {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f (volume.restrict (euclideanCell d))) (hφ : Continuous φ) :
    Integrable (fun x => f x * φ x) (volume.restrict (euclideanCell d)) := by
  obtain ⟨C, hC⟩ := continuous_boundedOn_cell hφ
  apply hf.mul_bdd (c := C) hφ.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (show MeasurableSet (euclideanCell d) from
    by
      have h := MeasurableSet.univ_pi' (fun _ : Fin d =>
        (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)))
      exact h.preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)] with x hx
  exact hC x hx

/-- Smooth tests have genuinely continuous classical partial derivatives. -/
theorem SmoothPeriodic.continuous_partialDeriv {d : ℕ} (φ : SmoothPeriodic d) (i : Fin d) :
    Continuous (partialDeriv i φ) := by
  exact (φ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The chosen section is measurable. -/
theorem torusSection_measurable (d : ℕ) : Measurable (torusSection d) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    (measurable_subtype_coe.comp (cellEquiv d).measurable)

/-- The section takes its values in the fundamental cell. -/
theorem torusSection_mem_cell (d : ℕ) (x : UnitAddTorus (Fin d)) :
    torusSection d x ∈ euclideanCell d := by
  exact fun i => by simpa only [torusSection, zero_add] using ((cellEquiv d x).property i)

/-- Descending a continuous Euclidean function gives an essentially bounded torus function. -/
theorem continuous_comp_torusSection_memLp_top {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) :
    MemLp (φ ∘ torusSection d) ⊤ (torusMeasure d) := by
  obtain ⟨C, hC⟩ := continuous_boundedOn_cell hφ
  exact memLp_top_of_bound
    ((hφ.measurable.comp (torusSection_measurable d)).aestronglyMeasurable) C
    (Eventually.of_forall fun x => hC _ (torusSection_mem_cell d x))

/-- Smooth periodic tests descend to bounded torus functions. -/
theorem SmoothPeriodic.toTorus_memLp_top {d : ℕ} (φ : SmoothPeriodic d) :
    MemLp φ.toTorus ⊤ (torusMeasure d) :=
  continuous_comp_torusSection_memLp_top φ.smooth.continuous

/-- Classical partial derivatives of tests descend to bounded torus functions. -/
theorem SmoothPeriodic.derivToTorus_memLp_top {d : ℕ} (φ : SmoothPeriodic d) (i : Fin d) :
    MemLp (φ.derivToTorus i) ⊤ (torusMeasure d) :=
  continuous_comp_torusSection_memLp_top (φ.continuous_partialDeriv i)

/-- Descending a periodic test and lifting it again recovers it pointwise, including seams. -/
theorem SmoothPeriodic.toTorus_lift {d : ℕ} (φ : SmoothPeriodic d)
    (x : EuclideanSpace ℝ (Fin d)) : φ.toTorus (torusQuotient d x) = φ x :=
  φ.periodic.periodize_restrict x

/-- Derivative evaluation descends consistently with the Euclidean lift. -/
theorem SmoothPeriodic.derivToTorus_lift {d : ℕ} (φ : SmoothPeriodic d) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    φ.derivToTorus i (torusQuotient d x) = partialDeriv i φ x :=
  (φ.periodic.partialDeriv i).periodize_restrict x

/-- Weak derivative directly on native torus L¹ equivalence classes. -/
def HasWeakDerivLp {d : ℕ} (i : Fin d) (f g : Lp ℝ 1 (torusMeasure d)) : Prop :=
  HasWeakDeriv i f g

/-- The left-hand test product in the weak equation is integrable. -/
theorem HasWeakDeriv.integrable_test {d : ℕ} {i : Fin d}
    {f g : UnitAddTorus (Fin d) → ℝ} (h : HasWeakDeriv i f g) (φ : SmoothPeriodic d) :
    Integrable (fun x => g (torusQuotient d x) * φ x)
      (volume.restrict (euclideanCell d)) :=
  integrable_mul_continuous_cell
    ((torusQuotient_measurePreserving d).integrable_comp_of_integrable h.2.1) φ.smooth.continuous

/-- The right-hand test product in the weak equation is integrable. -/
theorem HasWeakDeriv.integrable_deriv_test {d : ℕ} {i : Fin d}
    {f g : UnitAddTorus (Fin d) → ℝ} (h : HasWeakDeriv i f g) (φ : SmoothPeriodic d) :
    Integrable (fun x => f (torusQuotient d x) * partialDeriv i φ x)
      (volume.restrict (euclideanCell d)) :=
  integrable_mul_continuous_cell
    ((torusQuotient_measurePreserving d).integrable_comp_of_integrable h.1)
    (φ.continuous_partialDeriv i)

/-- The relation is unchanged by either choice of almost-everywhere representative. -/
theorem hasWeakDeriv_congr {d : ℕ} {i : Fin d}
    {f f' g g' : UnitAddTorus (Fin d) → ℝ}
    (hf : f =ᵐ[torusMeasure d] f') (hg : g =ᵐ[torusMeasure d] g') :
    HasWeakDeriv i f g ↔ HasWeakDeriv i f' g' := by
  have oneWay {f f' g g' : UnitAddTorus (Fin d) → ℝ}
      (hf : f =ᵐ[torusMeasure d] f') (hg : g =ᵐ[torusMeasure d] g')
      (h : HasWeakDeriv i f g) : HasWeakDeriv i f' g' := by
    refine ⟨h.1.congr hf, h.2.1.congr hg, fun φ => ?_⟩
    have hfl := (torusQuotient_measurePreserving d).quasiMeasurePreserving.ae_eq_comp hf
    have hgl := (torusQuotient_measurePreserving d).quasiMeasurePreserving.ae_eq_comp hg
    have hgprod := integral_congr_ae (hgl.mul (ae_eq_refl φ.toFun))
    have hfprod := integral_congr_ae (hfl.mul (ae_eq_refl (partialDeriv i φ)))
    simp only [Pi.mul_apply, Function.comp_def] at hgprod hfprod
    rw [← hgprod, ← hfprod]
    exact h.2.2 φ
  exact ⟨oneWay hf hg, oneWay hf.symm hg.symm⟩

/-- The cell test equation is exactly the native Haar integral equation. -/
theorem HasWeakDeriv.integral_eq {d : ℕ} {i : Fin d}
    {f g : UnitAddTorus (Fin d) → ℝ} (h : HasWeakDeriv i f g) (φ : SmoothPeriodic d) :
    (∫ x, g x * φ.toTorus x ∂torusMeasure d) =
      -(∫ x, f x * φ.derivToTorus i x ∂torusMeasure d) := by
  rw [integral_lift d, integral_lift d]
  simpa only [φ.toTorus_lift, φ.derivToTorus_lift] using h.2.2 φ

/-- Every smooth periodic Euclidean function has its classical weak derivative. -/
theorem SmoothPeriodic.hasWeakDeriv {d : ℕ} (φ : SmoothPeriodic d) (i : Fin d) :
    HasWeakDeriv i φ.toTorus (φ.derivToTorus i) := by
  refine ⟨φ.toTorus_memLp_top.integrable (by simp),
    (φ.derivToTorus_memLp_top i).integrable (by simp), fun ψ => ?_⟩
  simp_rw [φ.toTorus_lift, φ.derivToTorus_lift]
  exact periodic_cell_integration_by_parts φ.smooth ψ.smooth φ.periodic ψ.periodic i

namespace TorusBump

variable {d : ℕ}

/-- Lattice label of the closest cell center. -/
def lblVec (s : Fin d → ℝ) : Fin d → ℤ :=
  fun i => round (s i - 1 / 2)

/-- Lattice periodization of a bump supported inside the unit cell. -/
def cubeBumpPer (ψ : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun s => ∑' k : Fin d → ℤ, ψ (s - fun i => (k i : ℝ))

lemma cubeBumpPer_apply (ψ : (Fin d → ℝ) → ℝ) (s : Fin d → ℝ) :
    cubeBumpPer ψ s = ∑' k : Fin d → ℤ, ψ (s - fun i => (k i : ℝ)) := rfl

lemma exists_delta_of_tsupport_subset_openCube
    {ψ : (Fin d → ℝ) → ℝ} (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ y ∈ tsupport ψ, ∀ i, δ ≤ y i ∧ y i ≤ 1 - δ := by
  classical
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · -- `d = 0`: the margin condition is vacuous over `i : Fin d`.
    exact ⟨1 / 2, by norm_num, le_refl _, fun y _ i => (IsEmpty.false i).elim⟩
  by_cases hempty : (tsupport ψ).Nonempty
  · -- Continuous margin function `g y = ⨅ i, min (y i) (1 - y i)`, attains a
    set g : (Fin d → ℝ) → ℝ :=
      fun y => Finset.univ.inf' Finset.univ_nonempty (fun i => min (y i) (1 - y i)) with hg_def
    have hg_pos : ∀ y ∈ tsupport ψ, 0 < g y := by
      intro y hy
      have hyOpen := hψ_sub hy
      rw [Set.mem_pi] at hyOpen
      rw [hg_def, Finset.lt_inf'_iff]
      intro i _
      have := hyOpen i (Set.mem_univ i)
      rw [Set.mem_Ioo] at this
      exact lt_min this.1 (by linarith [this.2])
    have hg_cont : Continuous g := by
      rw [hg_def]
      refine Continuous.finset_inf'_apply _ (fun i _ => ?_)
      exact (continuous_apply i).min (continuous_const.sub (continuous_apply i))
    have hcompact : IsCompact (tsupport ψ) := hψ_supp
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      hcompact.exists_isMinOn hempty hg_cont.continuousOn
    set δ : ℝ := min (g y₀) (1 / 2) with hδ_def
    refine ⟨δ, ?_, ?_, ?_⟩
    · exact lt_min (hg_pos y₀ hy₀_mem) (by norm_num)
    · exact min_le_right _ _
    · intro y hy i
      have hgy : g y₀ ≤ g y := hy₀_min hy
      have hδle : δ ≤ g y := le_trans (min_le_left _ _) hgy
      have hcoord : g y ≤ min (y i) (1 - y i) := by
        rw [hg_def]; exact Finset.inf'_le _ (Finset.mem_univ i)
      have h1 : δ ≤ y i := le_trans hδle (le_trans hcoord (min_le_left _ _))
      have h2 : δ ≤ 1 - y i := le_trans hδle (le_trans hcoord (min_le_right _ _))
      exact ⟨h1, by linarith⟩
  · -- Empty support: any `δ` works (vacuously).
    exact ⟨1 / 2, by norm_num, le_refl _, fun y hy => absurd ⟨y, hy⟩ hempty⟩

lemma cubeBump_translate_eq_zero_of_ne_lblVec
    {ψ : (Fin d → ℝ) → ℝ} {δ : ℝ} (hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / 2)
    (hψ_margin : ∀ y ∈ tsupport ψ, ∀ i, δ ≤ y i ∧ y i ≤ 1 - δ)
    (s : Fin d → ℝ) {k : Fin d → ℤ} (hk : k ≠ lblVec s) :
    ψ (s - fun i => (k i : ℝ)) = 0 := by
  have hexists : ∃ i, k i ≠ lblVec s i := by
    by_contra hall
    exact hk (funext fun i => not_not.mp (fun h => hall ⟨i, h⟩))
  obtain ⟨i, hi⟩ := hexists
  refine image_eq_zero_of_notMem_tsupport ?_
  intro hmem
  have hmargin := hψ_margin _ hmem i
  have hcoord : (s - fun j => (k j : ℝ)) i = s i - (k i : ℝ) := by
    simp [Pi.sub_apply]
  rw [hcoord] at hmargin
  have hbound : |(s i - 1 / 2) - (k i : ℝ)| ≤ 1 / 2 - δ := by
    rw [abs_le]; constructor <;> [linarith [hmargin.2]; linarith [hmargin.1]]
  have hround : |(s i - 1 / 2) - (round (s i - 1 / 2) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round (s i - 1 / 2)
  have hne_int : (round (s i - 1 / 2) - k i : ℤ) ≠ 0 := by
    intro h
    exact hi (by rw [lblVec]; exact (sub_eq_zero.mp h).symm)
  have h_one_le : (1 : ℤ) ≤ |round (s i - 1 / 2) - k i| := Int.one_le_abs hne_int
  have h_one_le_real :
      (1 : ℝ) ≤ |((round (s i - 1 / 2) : ℝ)) - (k i : ℝ)| := by
    have hcast : ((round (s i - 1 / 2) - k i : ℤ) : ℝ)
        = (round (s i - 1 / 2) : ℝ) - (k i : ℝ) := by push_cast; ring
    have : (1 : ℝ) ≤ ((|round (s i - 1 / 2) - k i| : ℤ) : ℝ) := by exact_mod_cast h_one_le
    rwa [Int.cast_abs, hcast] at this
  have htri :
      |((round (s i - 1 / 2) : ℝ)) - (k i : ℝ)| ≤
        |(s i - 1 / 2) - (round (s i - 1 / 2) : ℝ)| + |(s i - 1 / 2) - (k i : ℝ)| := by
    calc |((round (s i - 1 / 2) : ℝ)) - (k i : ℝ)|
        = |((round (s i - 1 / 2) : ℝ) - (s i - 1 / 2)) + ((s i - 1 / 2) - (k i : ℝ))| := by
          ring_nf
      _ ≤ |((round (s i - 1 / 2) : ℝ) - (s i - 1 / 2))| + |(s i - 1 / 2) - (k i : ℝ)| :=
          abs_add_le _ _
      _ = |(s i - 1 / 2) - (round (s i - 1 / 2) : ℝ)| + |(s i - 1 / 2) - (k i : ℝ)| := by
          rw [abs_sub_comm]
  linarith

lemma cubeBumpPer_eq_single
    {ψ : (Fin d → ℝ) → ℝ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hψ_margin : ∀ y ∈ tsupport ψ, ∀ i, δ ≤ y i ∧ y i ≤ 1 - δ)
    (s : Fin d → ℝ) :
    cubeBumpPer ψ s = ψ (s - fun i => ((lblVec s) i : ℝ)) := by
  rw [cubeBumpPer_apply]
  refine tsum_eq_single (lblVec s) (fun k hk => ?_)
  exact cubeBump_translate_eq_zero_of_ne_lblVec hδ_pos hδ_le hψ_margin s hk

/-- The locally unique nonzero translate. -/
def cubeBumpSingle (ψ : (Fin d → ℝ) → ℝ) (s₀ : Fin d → ℝ) :
    (Fin d → ℝ) → ℝ :=
  fun s => ψ (s - fun i => ((lblVec s₀) i : ℝ))

lemma cubeBumpSingle_contDiff {ψ : (Fin d → ℝ) → ℝ}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ψ) (s₀ : Fin d → ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (cubeBumpSingle ψ s₀) := by
  unfold cubeBumpSingle
  exact hψ_smooth.comp (contDiff_id.sub contDiff_const)

lemma cubeBumpPer_eventuallyEq_single
    {ψ : (Fin d → ℝ) → ℝ} {δ : ℝ} (hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / 2)
    (hψ_margin : ∀ y ∈ tsupport ψ, ∀ i, δ ≤ y i ∧ y i ≤ 1 - δ)
    (s₀ : Fin d → ℝ) :
    cubeBumpPer ψ =ᶠ[𝓝 s₀] cubeBumpSingle ψ s₀ := by
  set η : ℝ := δ / 2 with hη_def
  have hηpos : 0 < η := by rw [hη_def]; linarith
  have hball_open : IsOpen ({s : Fin d → ℝ | ∀ i, |s i - s₀ i| < η}) := by
    have hset : ({s : Fin d → ℝ | ∀ i, |s i - s₀ i| < η})
        = ⋂ i : Fin d, {s : Fin d → ℝ | |s i - s₀ i| < η} := by
      ext s; simp [Set.mem_iInter]
    rw [hset]
    refine isOpen_iInter_of_finite (fun i => ?_)
    have hcont : Continuous (fun s : Fin d → ℝ => s i - s₀ i) :=
      (continuous_apply i).sub continuous_const
    exact isOpen_lt (continuous_abs.comp hcont) continuous_const
  have hmem : s₀ ∈ {s : Fin d → ℝ | ∀ i, |s i - s₀ i| < η} := by
    intro i; simpa using hηpos
  refine eventuallyEq_of_mem (hball_open.mem_nhds hmem) (fun s hs => ?_)
  change cubeBumpPer ψ s = ψ (s - fun i => ((lblVec s₀) i : ℝ))
  rw [cubeBumpPer_apply]
  refine tsum_eq_single (lblVec s₀) (fun k hk => ?_)
  have hexists : ∃ i, k i ≠ lblVec s₀ i := by
    by_contra hall
    exact hk (funext fun i => not_not.mp (fun h => hall ⟨i, h⟩))
  obtain ⟨i, hi⟩ := hexists
  refine image_eq_zero_of_notMem_tsupport ?_
  intro hmemSupp
  have hmargin := hψ_margin _ hmemSupp i
  have hcoord : (s - fun j => (k j : ℝ)) i = s i - (k i : ℝ) := by simp [Pi.sub_apply]
  rw [hcoord] at hmargin
  have hbound : |(s i - 1 / 2) - (k i : ℝ)| ≤ 1 / 2 - δ := by
    rw [abs_le]; constructor <;> [linarith [hmargin.2]; linarith [hmargin.1]]
  have hne_int : (round (s₀ i - 1 / 2) - k i : ℤ) ≠ 0 := by
    intro h
    exact hi (by rw [lblVec]; exact (sub_eq_zero.mp h).symm)
  have h_one_le : (1 : ℤ) ≤ |round (s₀ i - 1 / 2) - k i| := Int.one_le_abs hne_int
  have h_one_le_real :
      (1 : ℝ) ≤ |((round (s₀ i - 1 / 2) : ℝ)) - (k i : ℝ)| := by
    have hcast : ((round (s₀ i - 1 / 2) - k i : ℤ) : ℝ)
        = (round (s₀ i - 1 / 2) : ℝ) - (k i : ℝ) := by push_cast; ring
    have : (1 : ℝ) ≤ ((|round (s₀ i - 1 / 2) - k i| : ℤ) : ℝ) := by exact_mod_cast h_one_le
    rwa [Int.cast_abs, hcast] at this
  have hround : |(s₀ i - 1 / 2) - (round (s₀ i - 1 / 2) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round (s₀ i - 1 / 2)
  have hclose : |s i - s₀ i| < η := hs i
  have hmid : |(s₀ i - 1 / 2) - (s i - 1 / 2)| = |s i - s₀ i| := by
    rw [show (s₀ i - 1 / 2) - (s i - 1 / 2) = -(s i - s₀ i) by ring, abs_neg]
  have htri :
      |((round (s₀ i - 1 / 2) : ℝ)) - (k i : ℝ)| ≤
        |(s₀ i - 1 / 2) - (round (s₀ i - 1 / 2) : ℝ)|
          + |(s₀ i - 1 / 2) - (s i - 1 / 2)|
          + |(s i - 1 / 2) - (k i : ℝ)| := by
    calc |((round (s₀ i - 1 / 2) : ℝ)) - (k i : ℝ)|
        = |((round (s₀ i - 1 / 2) : ℝ) - (s₀ i - 1 / 2))
            + ((s₀ i - 1 / 2) - (s i - 1 / 2))
            + ((s i - 1 / 2) - (k i : ℝ))| := by ring_nf
      _ ≤ |((round (s₀ i - 1 / 2) : ℝ) - (s₀ i - 1 / 2))
            + ((s₀ i - 1 / 2) - (s i - 1 / 2))|
            + |(s i - 1 / 2) - (k i : ℝ)| := abs_add_le _ _
      _ ≤ |((round (s₀ i - 1 / 2) : ℝ) - (s₀ i - 1 / 2))|
            + |((s₀ i - 1 / 2) - (s i - 1 / 2))|
            + |(s i - 1 / 2) - (k i : ℝ)| := by
            have := abs_add_le ((round (s₀ i - 1 / 2) : ℝ) - (s₀ i - 1 / 2))
              ((s₀ i - 1 / 2) - (s i - 1 / 2))
            linarith
      _ = |(s₀ i - 1 / 2) - (round (s₀ i - 1 / 2) : ℝ)|
            + |(s₀ i - 1 / 2) - (s i - 1 / 2)|
            + |(s i - 1 / 2) - (k i : ℝ)| := by
            rw [abs_sub_comm ((round (s₀ i - 1 / 2) : ℝ)) (s₀ i - 1 / 2)]
  rw [hmid] at htri
  have : (1 : ℝ) < 1 + η - δ := by linarith
  linarith

lemma cubeBumpPer_contDiff
    {ψ : (Fin d → ℝ) → ℝ} (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ψ)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hψ_margin : ∀ y ∈ tsupport ψ, ∀ i, δ ≤ y i ∧ y i ≤ 1 - δ) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (cubeBumpPer ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  exact (cubeBumpSingle_contDiff hψ_smooth s₀).contDiffAt.congr_of_eventuallyEq
    (cubeBumpPer_eventuallyEq_single hδ_pos hδ_le hψ_margin s₀)

lemma cubeBumpPer_periodic (ψ : (Fin d → ℝ) → ℝ) :
    ∀ (n : Fin d → ℤ) s, cubeBumpPer ψ (s + fun i => (n i : ℝ)) = cubeBumpPer ψ s := by
  intro n s
  rw [cubeBumpPer_apply, cubeBumpPer_apply]
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun k => k - n
      invFun := fun k => k + n
      left_inv := fun k => by ext i; simp
      right_inv := fun k => by ext i; simp }
  have heq := e.tsum_eq
    (f := fun k : Fin d → ℤ => ψ (s - fun i => (k i : ℝ)))
  have hkey : ∀ k : Fin d → ℤ,
      ψ ((s + fun i => (n i : ℝ)) - fun i => (k i : ℝ))
        = ψ (s - fun i => ((e k) i : ℝ)) := by
    intro k
    congr 1
    funext i
    have hek : (e k) i = k i - n i := rfl
    change s i + (n i : ℝ) - (k i : ℝ) = s i - ((e k) i : ℝ)
    rw [hek]; push_cast; ring
  calc (∑' k : Fin d → ℤ, ψ ((s + fun i => (n i : ℝ)) - fun i => (k i : ℝ)))
      = ∑' k : Fin d → ℤ, ψ (s - fun i => ((e k) i : ℝ)) := tsum_congr hkey
    _ = ∑' k : Fin d → ℤ, ψ (s - fun i => ((k i) : ℝ)) := heq


/-- On the half-open cell an interior-supported bump equals its periodization. -/
theorem cubeBumpPer_eq_on_cell {ψ : (Fin d → ℝ) → ℝ}
    (hψ_sub : tsupport ψ ⊆ Set.pi Set.univ (fun _ : Fin d => Ioo (0 : ℝ) 1))
    {s : Fin d → ℝ} (hs : s ∈ piCell d) : cubeBumpPer ψ s = ψ s := by
  classical
  rw [cubeBumpPer_apply]
  have hsingle : (∑' k : Fin d → ℤ, ψ (s - fun i => (k i : ℝ))) =
      ψ (s - fun i => ((0 : Fin d → ℤ) i : ℝ)) := by
    apply tsum_eq_single 0
    intro k hk
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
      contrapose! hk
      exact funext hk
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hm := hψ_sub hmem i (mem_univ i)
    have hsi := hs i
    change 0 < s i - (k i : ℝ) ∧ s i - (k i : ℝ) < 1 at hm
    have hklo : (-1 : ℝ) < (k i : ℝ) := by linarith [hsi.1]
    have hkhi : (k i : ℝ) < 1 := by linarith [hsi.2]
    have hlo : (-1 : ℤ) < k i := by exact_mod_cast hklo
    have hhi : k i < (1 : ℤ) := by exact_mod_cast hkhi
    omega
  simpa only [Pi.zero_apply, Int.cast_zero,
    show (fun _ : Fin d => (0 : ℝ)) = 0 from rfl, sub_zero] using hsingle

/-- Any smooth bump supported strictly inside the cell extends to a smooth periodic test. -/
def periodicTest {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ Set.pi Set.univ (fun _ : Fin d => Ioo (0 : ℝ) 1)) :
    SmoothPeriodic d := by
  let hδ := exists_delta_of_tsupport_subset_openCube hcompact hsupp
  refine ⟨fun x => cubeBumpPer ψ (WithLp.ofLp x), ?_, ?_⟩
  · exact (cubeBumpPer_contDiff hψ hδ.choose_spec.1 hδ.choose_spec.2.1
      hδ.choose_spec.2.2).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff
  · intro k x
    exact cubeBumpPer_periodic ψ k (WithLp.ofLp x)

/-- Smooth periodic tests separate integrable functions on the coordinate cell. -/
theorem ae_eq_of_integral_smoothPeriodic_eq {f g : (Fin d → ℝ) → ℝ}
    (hf : Integrable f (volume.restrict (piCell d)))
    (hg : Integrable g (volume.restrict (piCell d)))
    (h : ∀ φ : SmoothPeriodic d,
      (∫ x in piCell d, f x * φ (WithLp.toLp 2 x)) =
        ∫ x in piCell d, g x * φ (WithLp.toLp 2 x)) :
    f =ᵐ[volume.restrict (piCell d)] g := by
  let U : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Ioo (0 : ℝ) 1)
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hvanish : ∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∫ x, ψ x • (f x - g x) ∂volume.restrict (piCell d) = 0 := by
    intro ψ hψ hc hs
    have hfg := h (periodicTest hψ hc hs)
    have hb : ∀ x ∈ piCell d, periodicTest hψ hc hs (WithLp.toLp 2 x) = ψ x :=
      fun x hx => cubeBumpPer_eq_on_cell hs hx
    have hmeas : MeasurableSet (piCell d) :=
      MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
    have hfψ : Integrable (fun x => f x * ψ x) (volume.restrict (piCell d)) :=
      hf.mul_of_top_left (hψ.continuous.memLp_top_of_hasCompactSupport hc _)
    have hgψ : Integrable (fun x => g x * ψ x) (volume.restrict (piCell d)) :=
      hg.mul_of_top_left (hψ.continuous.memLp_top_of_hasCompactSupport hc _)
    have heq : (∫ x in piCell d, f x * ψ x) = ∫ x in piCell d, g x * ψ x := by
      simpa only [setIntegral_congr_fun hmeas (fun x hx => congrArg (f x * ·) (hb x hx)),
        setIntegral_congr_fun hmeas (fun x hx => congrArg (g x * ·) (hb x hx))] using hfg
    simp only [smul_eq_mul]
    simp_rw [mul_sub, mul_comm (ψ _)]
    rw [integral_sub hfψ hgψ, heq, sub_self]
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hf.sub hg).locallyIntegrable.locallyIntegrableOn U) hvanish
  have hpi : piCell d =ᵐ[volume] U := by
    simpa only [piCell, U, Set.pi, Set.mem_univ, forall_const, volume_pi] using
      (Measure.ae_eq_set_pi (I := Set.univ) (μ := fun _ : Fin d => (volume : Measure ℝ))
        (s := fun _ => Ioc (0 : ℝ) 1) (t := fun _ => Ioo (0 : ℝ) 1)
        (fun _ _ => Ioo_ae_eq_Ioc.symm))
  have hUae : ∀ᵐ x ∂volume.restrict (piCell d), x ∈ U := by
    rw [Measure.restrict_congr_set hpi]
    exact ae_restrict_mem hU.measurableSet
  filter_upwards [hz, hUae] with x hx hxu
  exact sub_eq_zero.mp (hx hxu)

end TorusBump

/-- Weak derivatives are unique up to Haar almost-everywhere equality. -/
theorem HasWeakDeriv.unique {d : ℕ} {i : Fin d} {f g g' : UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakDeriv i f g) (h' : HasWeakDeriv i f g') : g =ᵐ[torusMeasure d] g' := by
  let q : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun x => torusQuotient d (WithLp.toLp 2 x)
  have hmp : MeasurePreserving q (volume.restrict (piCell d)) (torusMeasure d) :=
    (torusQuotient_measurePreserving d).comp (toLp_cell_measurePreserving d)
  have hae : (g ∘ q) =ᵐ[volume.restrict (piCell d)] (g' ∘ q) := by
    apply TorusBump.ae_eq_of_integral_smoothPeriodic_eq
      (hmp.integrable_comp_of_integrable h.2.1)
      (hmp.integrable_comp_of_integrable h'.2.1)
    intro φ
    have ht (G : UnitAddTorus (Fin d) → ℝ) :=
      (toLp_cell_measurePreserving d).integral_comp
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
        (fun x => G (torusQuotient d x) * φ x)
    exact (ht g).trans ((h.2.2 φ).trans ((h'.2.2 φ).symm.trans (ht g').symm))
  have hz : eLpNorm (fun x => g x - g' x) 1 (torusMeasure d) = 0 := by
    rw [← quotient_eLpNorm d, ← euclideanCell_eLpNorm d]
    exact eLpNorm_eq_zero_of_ae_zero (hae.mono fun x hx => sub_eq_zero.mpr hx)
  have hzero := (eLpNorm_eq_zero_iff (by norm_num : (1 : ℝ≥0∞) ≠ 0)).mp hz
  exact hzero.mono fun x hx => sub_eq_zero.mp hx

/-- Uniqueness is equality, rather than equality of representatives, on native L¹ classes. -/
theorem HasWeakDerivLp.unique {d : ℕ} {i : Fin d} {f g g' : Lp ℝ 1 (torusMeasure d)}
    (h : HasWeakDerivLp i f g) (h' : HasWeakDerivLp i f g') : g = g' :=
  Lp.ext (HasWeakDeriv.unique h h')

/-- The zero function has zero weak derivative, without any integrability side condition. -/
theorem hasWeakDeriv_zero {d : ℕ} (i : Fin d) :
    HasWeakDeriv i (fun _ => 0) (fun _ => 0) := by
  refine ⟨integrable_zero _ _ _, integrable_zero _ _ _, fun φ => ?_⟩
  simp

/-! ## Experimental stationary-paper consumer

These definitions adapt `Papers/FerreiraGomesUcer2025/Spec/Solutions.lean` without importing
that higher layer. They are evidence for the model, not replacement public specifications.
The source ultimately derives from StationaryMFG (Copyright (c) 2026 Diogo Gomes,
Apache 2.0); this version is modified. See `docs/TORUS_MODEL.md` for deliberate differences.
-/

/-- A Euclidean momentum vector assembled from the coordinate representatives of native L1. -/
noncomputable def torusMomentum {d : ℕ}
    (Du : Fin d → Lp ℝ 1 (torusMeasure d)) (x : UnitAddTorus (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => Du i x)

/-- The Euclidean gradient of a smooth test, descended through the cell section. -/
noncomputable def SmoothPeriodic.gradientToTorus {d : ℕ} (φ : SmoothPeriodic d)
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => φ.derivToTorus i x)

/-- An extended Hamiltonian with an actual right limit at zero mass.
This packages the zero-mass part of (H2), rather than evaluating an unproved `limUnder`.
Only nonnegative mass matters for the solution concepts. -/
structure StationaryHamiltonianExtension {d : ℕ}
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) where
  value : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → WithTop ℝ
  of_pos : ∀ x p m, 0 < m → value x p m = (H x p m : WithTop ℝ)
  at_zero : ∀ᵐ x ∂torusMeasure d, ∀ p,
    Filter.Tendsto (fun m : ℝ => (H x p m : WithTop ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (value x p 0))

/-- The strong Hamilton--Jacobi equation, with Euclidean momentum and torus a.e. classes. -/
def IsStationaryStrongHJB {d : ℕ}
    (V : UnitAddTorus (Fin d) → ℝ)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (Hbar : StationaryHamiltonianExtension H)
    (Du : Fin d → Lp ℝ 1 (torusMeasure d)) (m u : Lp ℝ 1 (torusMeasure d)) : Prop :=
  (∀ᵐ x ∂torusMeasure d,
    Hbar.value x (torusMomentum Du x) (m x) ≤ ((V x - u x : ℝ) : WithTop ℝ)) ∧
  ∀ᵐ x ∂torusMeasure d, 0 < m x →
    Hbar.value x (torusMomentum Du x) (m x) = ((V x - u x : ℝ) : WithTop ℝ)

/-- The strong transport integrand, using the Euclidean inner product. -/
noncomputable def stationaryTransportIntegrand {d : ℕ}
    (J : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d))
    (Du : Fin d → Lp ℝ 1 (torusMeasure d)) (m : Lp ℝ 1 (torusMeasure d))
    (φ : SmoothPeriodic d) (x : UnitAddTorus (Fin d)) : ℝ :=
  (m x - 1) * φ.toTorus x +
    inner ℝ (J x (torusMomentum Du x) (m x)) (φ.gradientToTorus x)

/-- Integrable flux and bounded smooth tests make the transport integral genuine. -/
theorem stationaryTransportIntegrand_integrable {d : ℕ}
    {J : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)}
    (Du : Fin d → Lp ℝ 1 (torusMeasure d)) (m : Lp ℝ 1 (torusMeasure d))
    (hJ : Integrable (fun x => J x (torusMomentum Du x) (m x)) (torusMeasure d))
    (φ : SmoothPeriodic d) :
    Integrable (stationaryTransportIntegrand J Du m φ) (torusMeasure d) := by
  have hmass := ((L1.integrable_coeFn m).sub (integrable_const (1 : ℝ))).mul_of_top_right
    φ.toTorus_memLp_top
  have hcoord (i : Fin d) :
      Integrable (fun x => J x (torusMomentum Du x) (m x) i) (torusMeasure d) := by
    simpa [PiLp.inner_apply] using hJ.inner_const (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have hflux := integrable_finsetSum Finset.univ (fun i _ =>
    (hcoord i).mul_of_top_right (φ.derivToTorus_memLp_top i))
  convert hmass.add hflux using 1
  ext x
  simp [stationaryTransportIntegrand, SmoothPeriodic.gradientToTorus,
    PiLp.inner_apply, mul_comm]

/-- Strong transport: integrable flux and the equation for every smooth periodic test.
The preceding theorem proves all these test integrands integrable. -/
def IsStationaryStrongTransport {d : ℕ}
    (J : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d))
    (Du : Fin d → Lp ℝ 1 (torusMeasure d)) (m : Lp ℝ 1 (torusMeasure d)) : Prop :=
  Integrable (fun x => J x (torusMomentum Du x) (m x)) (torusMeasure d) ∧
  ∀ φ : SmoothPeriodic d,
    ∫ x, stationaryTransportIntegrand J Du m φ x ∂torusMeasure d = 0

/-- The two strong equations. Positivity, Sobolev membership and the paper's exponents remain
separate hypotheses, just as in the source specification. -/
def IsStationaryStrongSolution {d : ℕ}
    (V : UnitAddTorus (Fin d) → ℝ)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (Hbar : StationaryHamiltonianExtension H)
    (J : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d))
    (Du : Fin d → Lp ℝ 1 (torusMeasure d)) (m u : Lp ℝ 1 (torusMeasure d)) : Prop :=
  IsStationaryStrongHJB V Hbar Du m u ∧ IsStationaryStrongTransport J Du m

/-- Weak test pairs use the paper's essential positive lower bound, so changing representatives
on a null set cannot change admissibility. All norm conditions are native `MemLp`. -/
structure IsStationaryWeakTestPair {d : ℕ}
    (Dv : Fin d → Lp ℝ 1 (torusMeasure d)) (μ v : Lp ℝ 1 (torusMeasure d)) : Prop where
  lower : ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂torusMeasure d, c ≤ μ x
  density_bounded : MemLp (μ : UnitAddTorus (Fin d) → ℝ) ⊤ (torusMeasure d)
  value_bounded : MemLp (v : UnitAddTorus (Fin d) → ℝ) ⊤ (torusMeasure d)
  gradient_bounded : ∀ i, MemLp (Dv i : UnitAddTorus (Fin d) → ℝ) ⊤ (torusMeasure d)
  gradient_weak : ∀ i, HasWeakDerivLp i v (Dv i)

/-- The stationary variational integrand, written entirely on the group carrier. -/
noncomputable def stationaryWeakIntegrand {d : ℕ}
    (V : UnitAddTorus (Fin d) → ℝ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (DpH : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d))
    (Du Dv : Fin d → Lp ℝ 1 (torusMeasure d))
    (m u μ v : Lp ℝ 1 (torusMeasure d)) (x : UnitAddTorus (Fin d)) : ℝ :=
  (-v x - H x (torusMomentum Dv x) (μ x) + V x) * (μ x - m x) +
    μ x * inner ℝ (DpH x (torusMomentum Dv x) (μ x))
      (torusMomentum Dv x - torusMomentum Du x) + (μ x - 1) * (v x - u x)

/-- Weak solutions satisfy an actual, integrable variational inequality for every test pair.
Deriving this integrability from each growth hypothesis is a separate unproved obligation. -/
def IsStationaryWeakSolution {d : ℕ}
    (V : UnitAddTorus (Fin d) → ℝ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (DpH : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d))
    (Du : Fin d → Lp ℝ 1 (torusMeasure d)) (m u : Lp ℝ 1 (torusMeasure d)) : Prop :=
  ∀ (Dv : Fin d → Lp ℝ 1 (torusMeasure d)) (μ v : Lp ℝ 1 (torusMeasure d)),
    IsStationaryWeakTestPair Dv μ v →
    Integrable (stationaryWeakIntegrand V H DpH Du Dv m u μ v) (torusMeasure d) ∧
    0 ≤ ∫ x, stationaryWeakIntegrand V H DpH Du Dv m u μ v x ∂torusMeasure d

/-- The numerical part of simple power growth, with the Euclidean norm on both momentum and
`DpH`. The paper's regularity and derivative-identification clauses are separate. -/
structure StationaryPowerGrowthBounds {d : ℕ}
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (DpH : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)) (C α β : ℝ) : Prop where
  constant_pos : 0 < C
  momentum_exponent : 1 < α
  density_exponent : 0 < β
  upper : ∀ᵐ x ∂torusMeasure d, ∀ m, 0 < m → H x 0 m ≤ -(m ^ β) / C + C
  derivative_upper : ∀ᵐ x ∂torusMeasure d, ∀ p m, 0 < m →
    ‖DpH x p m‖ ≤ C * (‖p‖ ^ (α - 1) + m ^ (β - β / α) + 1)
  lower : ∀ᵐ x ∂torusMeasure d, ∀ p m, 0 < m →
    ‖p‖ ^ α / C - C * (m ^ β + 1) ≤ H x p m

/-- Sup-coordinate and Euclidean momentum norms differ by at most `sqrt d`. -/
theorem momentum_norm_bounds {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.ofLp p‖ ≤ ‖p‖ ∧ ‖p‖ ≤ Real.sqrt d * ‖WithLp.ofLp p‖ := by
  constructor
  · simpa using (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).dist_le_mul p 0
  · have h := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin d => ℝ)).dist_le_mul
      (WithLp.ofLp p) 0
    simpa [Real.sqrt_eq_rpow] using h

/-- The sibling's extended-norm triangle estimate requires no carrier conversion on the torus. -/
theorem torus_eLpNorm_add_le {d : ℕ} {p : ℝ≥0∞}
    {f g : UnitAddTorus (Fin d) → ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (f + g) p (torusMeasure d) ≤
      eLpNorm f p (torusMeasure d) + eLpNorm g p (torusMeasure d) :=
  eLpNorm_add_le hp

/-- The same short estimate displayed on Euclidean lifts: exactly three norm-bridge rewrites. -/
theorem lifted_eLpNorm_add_le {d : ℕ} {p : ℝ≥0∞}
    {f g : UnitAddTorus (Fin d) → ℝ}
    (hp : 1 ≤ p) :
    eLpNorm ((f + g) ∘ torusQuotient d) p (volume.restrict (euclideanCell d)) ≤
      eLpNorm (f ∘ torusQuotient d) p (volume.restrict (euclideanCell d)) +
      eLpNorm (g ∘ torusQuotient d) p (volume.restrict (euclideanCell d)) := by
  rw [quotient_eLpNorm, quotient_eLpNorm, quotient_eLpNorm]
  exact torus_eLpNorm_add_le hp

end
end AnalysisBase.Domains
