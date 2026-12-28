/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Cylinder
import AnalysisBase.Spec.Sobolev.CylinderTrace

/-!
# Time primitives with values in spatial Lp

The integral primitive of an integrable spatial-Lp-valued time derivative has a value at
every time in the closed interval, is absolutely continuous, and has the expected endpoint
and increment formulas.
`SpatialLp` is defined in `AnalysisBase.Spec.Sobolev.CylinderTrace`.
These are construction lemmas. Identifying such a primitive with an arbitrary cylinder weak
Sobolev class is a separate theorem, not assumed or asserted here.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AnalysisBase.Sobolev.CylinderTrace

private theorem primitive_absolutelyContinuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ r in a..t, g r) a b := by
  have hnorm := hg.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  apply squeeze_zero' ?_ ?_ hnorm
  · exact .of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with J hJ
  apply Finset.sum_le_sum
  intro i hi
  have ha := hJ.1 i hi |>.1
  have hb := hJ.1 i hi |>.2
  have hga := hg.mono_set (uIcc_subset_uIcc left_mem_uIcc ha)
  have hgb := hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hb)
  rw [dist_eq_norm, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left hga hgb,
    intervalIntegral.integral_interval_sub_left hga.norm hgb.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- A continuous time representative agrees with the given cylinder Lp class on a.e. slice.
No existence assertion is built into this predicate. -/
def IsTimeRepresentative {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Cylinder.CylinderLp d T p) (U : ℝ → SpatialLp d p) : Prop :=
  ContinuousOn U (Icc 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x => (U t) x) =ᵐ[AnalysisBase.Domains.torusMeasure d] (fun x => u (t, x))

/-- The zero cylinder class has a continuous time representative. -/
theorem isTimeRepresentative_zero (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsTimeRepresentative (0 : Cylinder.CylinderLp d T p) (fun _ => 0) := by
  refine ⟨continuousOn_const, ?_⟩
  have hz : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x => (0 : Cylinder.CylinderLp d T p) (t, x))
        =ᵐ[AnalysisBase.Domains.torusMeasure d] 0 :=
    Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℝ p _)
  filter_upwards [hz] with t ht
  exact (Lp.coeFn_zero ℝ p _).trans ht.symm

/-- The time primitive with a prescribed terminal value. Integrability is required by its lemmas. -/
noncomputable def terminalPrimitive {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : ℝ) (uT : SpatialLp d p) (g : ℝ → SpatialLp d p) (s : ℝ) : SpatialLp d p :=
  uT - ∫ t in s..T, g t

/-- The prescribed endpoint is attained as an equality of spatial Lp classes. -/
@[simp] theorem terminalPrimitive_terminal {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : ℝ) (uT : SpatialLp d p) (g : ℝ → SpatialLp d p) :
    terminalPrimitive T uT g T = uT := by
  simp [terminalPrimitive]

/-- Zero derivative data preserves any prescribed terminal value, including nonzero values. -/
@[simp] theorem terminalPrimitive_zero_derivative {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : ℝ) (uT : SpatialLp d p) (s : ℝ) :
    terminalPrimitive T uT (fun _ => 0) s = uT := by
  simp [terminalPrimitive]

/-- The increments of the primitive are exactly the integrals of its time derivative data. -/
theorem terminalPrimitive_sub {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} {uT : SpatialLp d p} {g : ℝ → SpatialLp d p}
    (hg : IntervalIntegrable g volume 0 T) {s t : ℝ}
    (hs : s ∈ uIcc 0 T) (ht : t ∈ uIcc 0 T) :
    terminalPrimitive T uT g t - terminalPrimitive T uT g s = ∫ r in s..t, g r := by
  have hsT := hg.mono_set (uIcc_subset_uIcc hs right_mem_uIcc)
  have hts := hg.mono_set (uIcc_subset_uIcc ht hs)
  have h := intervalIntegral.integral_add_adjacent_intervals hts hsT
  simp only [terminalPrimitive]
  rw [← h, intervalIntegral.integral_symm t s]
  abel

/-- Integrable derivative data produces an absolutely continuous curve of spatial Lp classes. -/
theorem terminalPrimitive_absolutelyContinuous {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} (uT : SpatialLp d p) {g : ℝ → SpatialLp d p}
    (hg : IntervalIntegrable g volume 0 T) :
    AbsolutelyContinuousOnInterval (terminalPrimitive T uT g) 0 T := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => uT) 0 T := by
    exact (LipschitzWith.const uT).lipschitzOnWith.absolutelyContinuousOnInterval
  have hp := primitive_absolutelyContinuous hg.symm
  have hsum := hc.add hp.symm
  apply hsum.congr
  intro s hs
  simp [terminalPrimitive, intervalIntegral.integral_symm T s, sub_eq_add_neg]

/-- Every slice, including both endpoints, varies continuously in spatial Lp. -/
theorem terminalPrimitive_continuousOn {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} (uT : SpatialLp d p) {g : ℝ → SpatialLp d p}
    (hg : IntervalIntegrable g volume 0 T) :
    ContinuousOn (terminalPrimitive T uT g) (uIcc 0 T) :=
  (terminalPrimitive_absolutelyContinuous uT hg).continuousOn

/-- The derivative of the primitive is the prescribed spatial-Lp-valued data almost everywhere. -/
theorem terminalPrimitive_ae_hasDerivAt {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} (uT : SpatialLp d p) {g : ℝ → SpatialLp d p}
    (hg : IntervalIntegrable g volume 0 T) :
    ∀ᵐ s ∂volume.restrict (uIcc 0 T),
      HasDerivAt (terminalPrimitive T uT g) (g s) s := by
  filter_upwards [ae_restrict_of_ae hg.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_uIcc] with s hs hsm
  have heq : terminalPrimitive T uT g = fun t => uT + ∫ r in T..t, g r := by
    funext t
    simp [terminalPrimitive, intervalIntegral.integral_symm T t, sub_eq_add_neg]
  rw [heq]
  exact (hs hsm T right_mem_uIcc).const_add uT

/-- A slice increment bound from integrable derivative data. -/
theorem norm_terminalPrimitive_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} {uT : SpatialLp d p} {g : ℝ → SpatialLp d p}
    (hg : IntervalIntegrable g volume 0 T) {s t : ℝ}
    (hs : s ∈ uIcc 0 T) (ht : t ∈ uIcc 0 T) :
    ‖terminalPrimitive T uT g t - terminalPrimitive T uT g s‖ ≤
      |∫ r in s..t, ‖g r‖| := by
  rw [terminalPrimitive_sub hg hs ht]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- A terminal-value bound on every time slice. -/
theorem norm_terminalPrimitive_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : ℝ) (uT : SpatialLp d p) (g : ℝ → SpatialLp d p) (s : ℝ)
    (_hg : IntervalIntegrable g volume s T) :
    ‖terminalPrimitive T uT g s‖ ≤ ‖uT‖ + |∫ r in s..T, ‖g r‖| := by
  exact (norm_sub_le _ _).trans
    (add_le_add_right intervalIntegral.norm_integral_le_abs_integral_norm _)

/-- A continuous spatial-Lp representative is uniquely determined by its interior a.e. class.
The positive length hypothesis is essential for recovering endpoint values. -/
theorem continuousOn_eq_of_ae_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} (hT : 0 < T) {u v : ℝ → SpatialLp d p}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (huv : u =ᵐ[volume.restrict (Ioo 0 T)] v) : EqOn u v (Icc 0 T) := by
  have huv' : u =ᵐ[volume.restrict (Icc 0 T)] v := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact Measure.eqOn_Icc_of_ae_eq volume hT.ne huv' hu hv

/-- A cylinder class has at most one continuous spatial-Lp representative on a positive interval. -/
theorem IsTimeRepresentative.unique {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} (hT : 0 < T) {u : Cylinder.CylinderLp d T p}
    {U V : ℝ → SpatialLp d p} (hU : IsTimeRepresentative u U)
    (hV : IsTimeRepresentative u V) : EqOn U V (Icc 0 T) := by
  apply continuousOn_eq_of_ae_eq hT hU.1 hV.1
  filter_upwards [hU.2, hV.2] with t htU htV
  exact Lp.ext (htU.trans htV.symm)

/-- Pointwise uniqueness of a continuous spatial-Lp representative at any time in `[0, T]`. -/
theorem IsTimeRepresentative.eval_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} (hT : 0 < T) {u : Cylinder.CylinderLp d T p}
    {U V : ℝ → SpatialLp d p} (hU : IsTimeRepresentative u U)
    (hV : IsTimeRepresentative u V) {s : ℝ} (hs : s ∈ Icc 0 T) :
    U s = V s :=
  hU.unique hT hV hs

/-- Addition of cylinder classes corresponds to pointwise addition of continuous time
representatives. -/
theorem IsTimeRepresentative.add {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    {u v : Cylinder.CylinderLp d T p} {U V : ℝ → SpatialLp d p}
    (hU : IsTimeRepresentative u U) (hV : IsTimeRepresentative v V) :
    IsTimeRepresentative (u + v) (U + V) := by
  refine ⟨hU.1.add hV.1, ?_⟩
  have huv : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x => (u + v : Cylinder.CylinderLp d T p) (t, x))
        =ᵐ[AnalysisBase.Domains.torusMeasure d] (fun x => u (t, x) + v (t, x)) :=
    Measure.ae_ae_of_ae_prod (Lp.coeFn_add u v)
  filter_upwards [hU.2, hV.2, huv] with t htU htV htuv
  exact (Lp.coeFn_add (U t) (V t)).trans ((htU.add htV).trans htuv.symm)

/-- Scalar multiplication of cylinder classes corresponds to pointwise scalar multiplication of
continuous time representatives. -/
theorem IsTimeRepresentative.smul {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    {u : Cylinder.CylinderLp d T p} {U : ℝ → SpatialLp d p}
    (c : ℝ) (hU : IsTimeRepresentative u U) :
    IsTimeRepresentative (c • u) (c • U) := by
  refine ⟨continuousOn_const.smul hU.1, ?_⟩
  have hcu : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x => (c • u : Cylinder.CylinderLp d T p) (t, x))
        =ᵐ[AnalysisBase.Domains.torusMeasure d] (fun x => c • u (t, x)) :=
    Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c u)
  filter_upwards [hU.2, hcu] with t htU htcu
  exact (Lp.coeFn_smul c (U t)).trans ((htU.const_smul c).trans htcu.symm)

/-- Subtraction of cylinder classes corresponds to pointwise subtraction of continuous time
representatives. -/
theorem IsTimeRepresentative.sub {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    {u v : Cylinder.CylinderLp d T p} {U V : ℝ → SpatialLp d p}
    (hU : IsTimeRepresentative u U) (hV : IsTimeRepresentative v V) :
    IsTimeRepresentative (u - v) (U - V) := by
  simpa [sub_eq_add_neg] using hU.add (by simpa using hV.smul (-1 : ℝ))

/-- A uniform slice bound in terms of the terminal value and the L1 time norm of the derivative. -/
theorem norm_terminalPrimitive_le_uniform {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} (hT : 0 ≤ T) (uT : SpatialLp d p) {g : ℝ → SpatialLp d p}
    (hg : IntervalIntegrable g volume 0 T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖terminalPrimitive T uT g s‖ ≤ ‖uT‖ + ∫ r in (0 : ℝ)..T, ‖g r‖ := by
  have hs' : s ∈ uIcc 0 T := by simpa [uIcc_of_le hT] using hs
  have hsT := hg.mono_set (uIcc_subset_uIcc hs' right_mem_uIcc)
  apply (norm_terminalPrimitive_le T uT g s hsT).trans
  apply add_le_add_right
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg hs.2 (fun _ _ => norm_nonneg _))]
  exact intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
    (.of_forall fun _ => norm_nonneg _) hg.norm

/-- Zero terminal data gives the basic slice Poincaré bound directly from the primitive. -/
theorem norm_terminalPrimitive_zero_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} (hT : 0 ≤ T) {g : ℝ → SpatialLp d p}
    (hg : IntervalIntegrable g volume 0 T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖terminalPrimitive T (0 : SpatialLp d p) g s‖ ≤ ∫ r in (0 : ℝ)..T, ‖g r‖ := by
  simpa using norm_terminalPrimitive_le_uniform hT (0 : SpatialLp d p) hg hs

/-- The zero-terminal primitive satisfies an L1-in-time Poincaré inequality with constant T. -/
theorem terminalPrimitive_poincare_l1 {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} (hT : 0 ≤ T) {g : ℝ → SpatialLp d p}
    (hg : IntervalIntegrable g volume 0 T) :
    (∫ s in (0 : ℝ)..T, ‖terminalPrimitive T (0 : SpatialLp d p) g s‖) ≤
      T * ∫ r in (0 : ℝ)..T, ‖g r‖ := by
  have hu := (terminalPrimitive_continuousOn (0 : SpatialLp d p) hg).norm
  have hui : IntervalIntegrable
      (fun s => ‖terminalPrimitive T (0 : SpatialLp d p) g s‖) volume 0 T :=
    hu.intervalIntegrable
  calc
    _ ≤ ∫ _s in (0 : ℝ)..T, ∫ r in (0 : ℝ)..T, ‖g r‖ := by
      apply intervalIntegral.integral_mono_on hT hui intervalIntegrable_const
      intro s hs
      exact norm_terminalPrimitive_zero_le hT hg hs
    _ = _ := by simp

/-- Every integrable derivative primitive belongs to each time Lq space on the finite interval. -/
theorem terminalPrimitive_memLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} (hT : 0 ≤ T) (uT : SpatialLp d p) {g : ℝ → SpatialLp d p}
    (hg : IntervalIntegrable g volume 0 T) (q : ℝ≥0∞) :
    MemLp (terminalPrimitive T uT g) q (volume.restrict (Ioo 0 T)) := by
  have hc : ContinuousOn (terminalPrimitive T uT g) (Icc 0 T) := by
    simpa [uIcc_of_le hT] using terminalPrimitive_continuousOn uT hg
  apply MemLp.of_bound
    (hc.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self) (‖uT‖ + ∫ r in (0 : ℝ)..T, ‖g r‖)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact norm_terminalPrimitive_le_uniform hT uT hg (Ioo_subset_Icc_self ht)

/-- The zero-terminal primitive satisfies Poincaré in the native iterated Lp norm.
This is a theorem for Lp-valued derivative curves; identification with the cylinder weak
Sobolev graph is not part of this statement. -/
theorem terminalPrimitive_poincare {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} (hT : 0 < T) {g : ℝ → SpatialLp d p}
    (hg : MemLp g p (volume.restrict (Ioo 0 T))) :
    eLpNorm (terminalPrimitive T (0 : SpatialLp d p) g) p (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal T * eLpNorm g p (volume.restrict (Ioo 0 T)) := by
  have hgi := hg.integrable (Fact.out : 1 ≤ p)
  have hgiv : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hgi
  have hU := terminalPrimitive_memLp hT.le (0 : SpatialLp d p) hgiv p
  have hbound : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ‖terminalPrimitive T (0 : SpatialLp d p) g s‖ₑ ≤
        eLpNorm g 1 (volume.restrict (Ioo 0 T)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hgi, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    convert norm_terminalPrimitive_zero_le hT.le hgiv (Ioo_subset_Icc_self hs) using 1
    rw [intervalIntegral.integral_of_le hT.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have he := eLpNorm_le_of_ae_enorm_bound (p := p) hU.aestronglyMeasurable hbound
  have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (Fact.out : 1 ≤ p) hg.aestronglyMeasurable
  have hmass : (volume.restrict (Ioo (0 : ℝ) T)) univ = ENNReal.ofReal T := by simp
  simp only [smul_eq_mul, hmass] at he
  simp only [hmass, ENNReal.toReal_one, div_one, one_div] at hcompare
  calc
    _ ≤ eLpNorm g 1 (volume.restrict (Ioo 0 T)) * ENNReal.ofReal T ^ p.toReal⁻¹ := he
    _ ≤ (eLpNorm g p (volume.restrict (Ioo 0 T)) *
        ENNReal.ofReal T ^ (1 - p.toReal⁻¹)) * ENNReal.ofReal T ^ p.toReal⁻¹ :=
      mul_le_mul_left hcompare _
    _ = _ := by
      rw [mul_assoc, ← ENNReal.rpow_add _ _ (by positivity) ENNReal.ofReal_ne_top]
      simp [mul_comm]

end AnalysisBase.Sobolev.CylinderTrace
