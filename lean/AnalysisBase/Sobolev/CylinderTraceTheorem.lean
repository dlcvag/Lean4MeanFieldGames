/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Cylinder
import AnalysisBase.Sobolev.CylinderTrace
import AnalysisBase.Sobolev.CylinderGreen
import AnalysisBase.Sobolev.CylinderRepresentative

/-!
# Slice trace theorem, terminal kernel characterization, and Green formulas on the Sobolev graph

This file connects the scalar canonical time representative from
`AnalysisBase.Sobolev.CylinderRepresentative` to the cylinder weak derivative graph
`SobolevGraph d T p`:

1. Every element `u : SobolevGraph d T p` (`0 < T`, `1 ≤ p ≤ ∞`) admits a continuous time
   representative `sobolevTimeRep hT.le u : ℝ → SpatialLp d p` satisfying
   `IsTimeRepresentative (u.1 none) (sobolevTimeRep hT.le u)`.
2. For every `s ∈ Icc 0 T`, evaluation at time `s` defines a bounded linear operator
   `sliceTrace hT p hs : SobolevGraph d T p →L[ℝ] SpatialLp d p` bounded by the Sobolev graph
   norm, with Hölder (or `L¹` integral) continuity in `s`.
3. The kernel of the terminal trace `terminalTrace hT p = sliceTrace hT p (right_mem_Icc.mpr hT.le)`
   coincides with the candidate weak boundary subspace `terminalWeakGraph d T p`, and prescribing
   terminal data `uT : SpatialLp d p` defines a closed affine subspace of `SobolevGraph d T p`.
4. Zero-terminal Sobolev classes satisfy slice and cylinder `L^p` Poincaré inequalities, and pairs
   of Sobolev classes with conjugate exponents satisfy the temporal Green integration-by-parts
   formula with `terminalTrace` and `initialTrace` boundary pairings.
-/

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTrace AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderRepresentative
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev.CylinderTraceTheorem

noncomputable section

/-- The value and time-derivative components of any element of `SobolevGraph d T p` satisfy
`HasWeakTimeDeriv`. -/
theorem SobolevGraph.hasWeakTimeDeriv {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    HasWeakTimeDeriv (d := d) (T := T) (u.1 none) (u.1 (some none)) :=
  ((mem_weakGraph_iff u.1).mp u.2).1

/-- The value and `i`-th spatial-derivative components of any element of `SobolevGraph d T p`
satisfy `HasWeakSpaceDeriv i`. -/
theorem SobolevGraph.hasWeakSpaceDeriv {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) (i : Fin d) :
    HasWeakSpaceDeriv (d := d) (T := T) i (u.1 none) (u.1 (some (some i))) :=
  ((mem_weakGraph_iff u.1).mp u.2).2 i

/-- Canonical continuous time representative `ℝ → SpatialLp d p` associated to a Sobolev class
`u : SobolevGraph d T p`. -/
def sobolevTimeRep {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) : ℝ → SpatialLp d p :=
  canonicalTimeRep hT (Lp.memLp (u.1 none)) (Lp.memLp (u.1 (some none)))

/-- The canonical time representative of a Sobolev class is continuous on `[0, T]` with values in
`SpatialLp d p`. -/
theorem continuousOn_sobolevTimeRep {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    ContinuousOn (sobolevTimeRep hT u) (Icc 0 T) :=
  continuousOn_canonicalTimeRep hT (Lp.memLp (u.1 none)) (Lp.memLp (u.1 (some none)))

/-- Central representative theorem: for `0 < T`, every `u : SobolevGraph d T p` has
`sobolevTimeRep hT.le u` as a continuous `SpatialLp d p`-valued time representative of its value
component `u.1 none`. -/
theorem isTimeRepresentative_sobolevTimeRep {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    IsTimeRepresentative (u.1 none) (sobolevTimeRep hT.le u) := by
  have h := HasWeakTimeDeriv.isTimeRepresentative_canonicalTimeRep hT
    (Lp.memLp (u.1 none)) (Lp.memLp (u.1 (some none))) (SobolevGraph.hasWeakTimeDeriv u)
  rwa [Lp.toLp_coeFn] at h

/-- Any continuous time representative of `u.1 none` agrees with `sobolevTimeRep hT.le u` at every
point of `[0, T]`. -/
theorem sobolevTimeRep_unique {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) {U : ℝ → SpatialLp d p}
    (hU : IsTimeRepresentative (u.1 none) U) :
    EqOn U (sobolevTimeRep hT.le u) (Icc 0 T) :=
  hU.unique hT (isTimeRepresentative_sobolevTimeRep hT u)

theorem sobolevTimeRep_zero {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    sobolevTimeRep hT.le (0 : SobolevGraph d T p) s = 0 :=
  (isTimeRepresentative_sobolevTimeRep hT 0).eval_eq hT (isTimeRepresentative_zero d T p) hs

theorem sobolevTimeRep_add {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : SobolevGraph d T p) {s : ℝ} (hs : s ∈ Icc 0 T) :
    sobolevTimeRep hT.le (u + v) s =
      sobolevTimeRep hT.le u s + sobolevTimeRep hT.le v s :=
  (isTimeRepresentative_sobolevTimeRep hT (u + v)).eval_eq hT
    ((isTimeRepresentative_sobolevTimeRep hT u).add
      (isTimeRepresentative_sobolevTimeRep hT v)) hs

theorem sobolevTimeRep_smul {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℝ) (u : SobolevGraph d T p) {s : ℝ} (hs : s ∈ Icc 0 T) :
    sobolevTimeRep hT.le (c • u) s = c • sobolevTimeRep hT.le u s :=
  (isTimeRepresentative_sobolevTimeRep hT (c • u)).eval_eq hT
    ((isTimeRepresentative_sobolevTimeRep hT u).smul c) hs

theorem sobolevTimeRep_sub {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : SobolevGraph d T p) {s : ℝ} (hs : s ∈ Icc 0 T) :
    sobolevTimeRep hT.le (u - v) s =
      sobolevTimeRep hT.le u s - sobolevTimeRep hT.le v s :=
  (isTimeRepresentative_sobolevTimeRep hT (u - v)).eval_eq hT
    ((isTimeRepresentative_sobolevTimeRep hT u).sub
      (isTimeRepresentative_sobolevTimeRep hT v)) hs

/-- Uniform bound on every slice of `sobolevTimeRep` in terms of the Sobolev graph norm `‖u‖`. -/
theorem norm_sobolevTimeRep_le {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖sobolevTimeRep hT.le u s‖ ≤
      (T⁻¹ * T ^ (1 - p.toReal⁻¹) + 2 * T ^ (1 - p.toReal⁻¹)) * ‖u‖ := by
  have h1 := norm_canonicalTimeRep_le hT.le (Lp.memLp (u.1 none))
    (Lp.memLp (u.1 (some none))) hs
  simp only [Lp.toLp_coeFn] at h1
  have hu0 : ‖u.1 none‖ ≤ ‖u‖ := norm_le_pi_norm u.1 none
  have hu1 : ‖u.1 (some none)‖ ≤ ‖u‖ := norm_le_pi_norm u.1 (some none)
  have hT_cancel : T⁻¹ * T ^ (1 - p.toReal⁻¹) * T + T ^ (1 - p.toReal⁻¹) =
      2 * T ^ (1 - p.toReal⁻¹) := by
    calc
      T⁻¹ * T ^ (1 - p.toReal⁻¹) * T + T ^ (1 - p.toReal⁻¹) =
          (T⁻¹ * T) * T ^ (1 - p.toReal⁻¹) + T ^ (1 - p.toReal⁻¹) := by ring
      _ = 2 * T ^ (1 - p.toReal⁻¹) := by
        rw [inv_mul_cancel₀ hT.ne']
        ring
  rw [hT_cancel] at h1
  have hpos1 : 0 ≤ T⁻¹ * T ^ (1 - p.toReal⁻¹) := by positivity
  have hpos2 : 0 ≤ 2 * T ^ (1 - p.toReal⁻¹) := by positivity
  calc
    ‖sobolevTimeRep hT.le u s‖ ≤
        T⁻¹ * T ^ (1 - p.toReal⁻¹) * ‖u.1 none‖ +
          2 * T ^ (1 - p.toReal⁻¹) * ‖u.1 (some none)‖ := h1
    _ ≤ T⁻¹ * T ^ (1 - p.toReal⁻¹) * ‖u‖ + 2 * T ^ (1 - p.toReal⁻¹) * ‖u‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hu0 hpos1)
        (mul_le_mul_of_nonneg_left hu1 hpos2)
    _ = (T⁻¹ * T ^ (1 - p.toReal⁻¹) + 2 * T ^ (1 - p.toReal⁻¹)) * ‖u‖ := by ring

/-- Algebraic linear map evaluating the canonical time representative at `s ∈ Icc 0 T`. -/
def sliceTraceLinearMap {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {s : ℝ} (hs : s ∈ Icc 0 T) : SobolevGraph d T p →ₗ[ℝ] SpatialLp d p where
  toFun u := sobolevTimeRep hT.le u s
  map_add' u v := sobolevTimeRep_add hT u v hs
  map_smul' c u := by simpa using sobolevTimeRep_smul hT c u hs

/-- Bounded linear slice trace operator on `SobolevGraph d T p` at time `s ∈ Icc 0 T`. -/
def sliceTrace {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {s : ℝ} (hs : s ∈ Icc 0 T) : SobolevGraph d T p →L[ℝ] SpatialLp d p :=
  (sliceTraceLinearMap hT p hs).mkContinuous
    (T⁻¹ * T ^ (1 - p.toReal⁻¹) + 2 * T ^ (1 - p.toReal⁻¹))
    (fun u => norm_sobolevTimeRep_le hT u hs)

@[simp] theorem sliceTrace_apply {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} (hs : s ∈ Icc 0 T) (u : SobolevGraph d T p) :
    sliceTrace hT p hs u = sobolevTimeRep hT.le u s :=
  rfl

/-- Norm bound for the slice trace of `u : SobolevGraph d T p` at `s ∈ Icc 0 T` by the Sobolev
graph norm `‖u‖`. -/
theorem norm_sliceTrace_apply_le {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} (hs : s ∈ Icc 0 T) (u : SobolevGraph d T p) :
    ‖sliceTrace hT p hs u‖ ≤
      (T⁻¹ * T ^ (1 - p.toReal⁻¹) + 2 * T ^ (1 - p.toReal⁻¹)) * ‖u‖ :=
  norm_sobolevTimeRep_le hT u hs

/-- Operator norm bound for `sliceTrace hT p hs`. -/
theorem norm_sliceTrace_le {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖sliceTrace (d := d) hT p hs‖ ≤
      T⁻¹ * T ^ (1 - p.toReal⁻¹) + 2 * T ^ (1 - p.toReal⁻¹) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Increments of `sliceTrace` between `s, t ∈ Icc 0 T` are given by the spatial `L^p` class of
the interval integral of the weak time derivative `u.1 (some none)`. -/
theorem sliceTrace_sub_eq_toLp_intervalSlice {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (u : SobolevGraph d T p) :
    sliceTrace hT p ht u - sliceTrace hT p hs u =
      (memLp_intervalSlice hs ht (Lp.memLp (u.1 (some none)))).toLp
        (fun x => ∫ r in s..t, u.1 (some none) (r, x)) :=
  canonicalTimeRep_sub hT.le (Lp.memLp (u.1 none)) (Lp.memLp (u.1 (some none))) hs ht

/-- Hölder time-increment bound for `sliceTrace` controlled by the weak time derivative norm. -/
theorem norm_sliceTrace_sub_le {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (u : SobolevGraph d T p) :
    ‖sliceTrace hT p ht u - sliceTrace hT p hs u‖ ≤
      |t - s| ^ (1 - p.toReal⁻¹) * ‖u.1 (some none)‖ := by
  simpa [sliceTrace_apply, sobolevTimeRep, Lp.toLp_coeFn] using
    norm_canonicalTimeRep_sub_le hT.le (Lp.memLp (u.1 none))
      (Lp.memLp (u.1 (some none))) hs ht

/-- Bounded linear terminal trace operator at `t = T` on `SobolevGraph d T p`. -/
abbrev terminalTrace {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevGraph d T p →L[ℝ] SpatialLp d p :=
  sliceTrace hT p (right_mem_Icc.mpr hT.le)

/-- Bounded linear initial trace operator at `t = 0` on `SobolevGraph d T p`. -/
abbrev initialTrace {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevGraph d T p →L[ℝ] SpatialLp d p :=
  sliceTrace hT p (left_mem_Icc.mpr hT.le)

/-- The guard in the specification `initialSlice` always holds for `0 ≤ T`: the initial slice of
the reconstructed representative of a Sobolev class is in `Lp`. -/
theorem memLp_canonicalRep_initial_slice {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    MemLp (fun x => canonicalRep T (u.1 none) (u.1 (some none)) (0, x)) p (torusMeasure d) :=
  memLp_canonicalRep_slice hT (Lp.memLp (u.1 none)) (Lp.memLp (u.1 (some none)))
    (left_mem_Icc.mpr hT)

/-- The bounded linear initial trace takes the value of the specification `initialSlice`. -/
theorem initialTrace_apply_eq_initialSlice {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    initialTrace hT p u = initialSlice u := by
  rw [initialSlice, dif_pos (memLp_canonicalRep_initial_slice hT.le u)]
  exact canonicalTimeRep_of_mem hT.le (Lp.memLp (u.1 none)) (Lp.memLp (u.1 (some none)))
    (left_mem_Icc.mpr hT.le)

/-- At each `s ∈ Icc 0 T`, `sliceTrace hT p hs u` agrees almost everywhere on `𝕋^d` with the
slice `x ↦ canonicalRep T (u.1 none) (u.1 (some none)) (s, x)`. -/
theorem sliceTrace_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} (hs : s ∈ Icc 0 T) (u : SobolevGraph d T p) :
    (sliceTrace hT p hs u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun x => canonicalRep T (u.1 none) (u.1 (some none)) (s, x) := by
  change (sobolevTimeRep hT.le u s : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] _
  unfold sobolevTimeRep
  rw [canonicalTimeRep_of_mem hT.le _ _ hs]
  exact MemLp.coeFn_toLp _

/-- The terminal trace `terminalTrace hT p u` agrees almost everywhere on `𝕋^d` with
`terminalTraceFun T (u.1 none) (u.1 (some none))`. -/
theorem terminalTrace_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    (terminalTrace hT p u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      terminalTraceFun T (u.1 none) (u.1 (some none)) := by
  change (sobolevTimeRep hT.le u T : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] _
  unfold sobolevTimeRep
  rw [canonicalTimeRep_terminal hT.le]
  exact MemLp.coeFn_toLp _

/-- Slice congruence: if `(f, g)` and `(f', g')` agree almost everywhere on the cylinder, then
their canonical representatives agree almost everywhere on `𝕋^d` at every slice `t ∈ Icc 0 T`. -/
theorem canonicalRep_congr_ae_slice {d : ℕ} {T : ℝ}
    {f f' g g' : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : f =ᵐ[cylinderMeasure d T] f') (hg : g =ᵐ[cylinderMeasure d T] g')
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (fun x => canonicalRep T f g (t, x)) =ᵐ[torusMeasure d]
      fun x => canonicalRep T f' g' (t, x) := by
  have hf_swap : ∀ᵐ x ∂torusMeasure d,
      (fun s => f (s, x)) =ᵐ[volume.restrict (Ioo 0 T)] fun s => f' (s, x) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf)
  have hg_swap : ∀ᵐ x ∂torusMeasure d,
      (fun s => g (s, x)) =ᵐ[volume.restrict (Ioo 0 T)] fun s => g' (s, x) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg)
  filter_upwards [hf_swap, hg_swap] with x hfx hgx
  have hprim_eq : ∀ s ∈ Icc 0 T,
      scalarTerminalPrimitive T g (s, x) = scalarTerminalPrimitive T g' (s, x) := by
    intro s hs
    simp only [scalarTerminalPrimitive, intervalIntegral.integral_of_le hs.2,
      integral_Ioc_eq_integral_Ioo]
    congr 1
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hgx' : ∀ᵐ r ∂volume, r ∈ Ioo 0 T → g (r, x) = g' (r, x) :=
      (ae_restrict_iff' measurableSet_Ioo).mp hgx
    filter_upwards [hgx'] with r hr hrs
    exact hr ⟨lt_of_le_of_lt hs.1 hrs.1, hrs.2⟩
  have hmean_eq : terminalTraceFun T f g x = terminalTraceFun T f' g' x := by
    simp only [terminalTraceFun, timeMean]
    congr 1
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hfx' : ∀ᵐ s ∂volume, s ∈ Ioo 0 T → f (s, x) = f' (s, x) :=
      (ae_restrict_iff' measurableSet_Ioo).mp hfx
    filter_upwards [hfx'] with s hs hs_mem
    rw [hs hs_mem, hprim_eq s (Ioo_subset_Icc_self hs_mem)]
  simp only [canonicalRep, hmean_eq, hprim_eq t ht]

/-- For a classical `C¹` periodic test `φ`, `canonicalRep` recovers `φ.toCylinder` everywhere. -/
theorem canonicalRep_c1 {d : ℕ} {T : ℝ} (hT : 0 < T) (φ : C1PeriodicTest d)
    (z : ℝ × UnitAddTorus (Fin d)) :
    canonicalRep T φ.toCylinder φ.timeDeriv z = φ.toCylinder z := by
  have hprim : ∀ s x,
      scalarTerminalPrimitive T φ.timeDeriv (s, x) =
        φ.toCylinder (s, x) - φ.toCylinder (T, x) := by
    intro s x
    have hderiv : ∀ r ∈ uIcc s T,
        HasDerivAt (fun r => φ.toCylinder (r, x)) (φ.timeDeriv (r, x)) r :=
      fun r _ => φ.hasDerivAt_time x r
    have hint : IntervalIntegrable (fun r => φ.timeDeriv (r, x)) volume s T :=
      (φ.continuous_timeDeriv x).intervalIntegrable s T
    simp [scalarTerminalPrimitive, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hterm : ∀ x, terminalTraceFun T φ.toCylinder φ.timeDeriv x = φ.toCylinder (T, x) := by
    intro x
    have hsum : (fun s => φ.toCylinder (s, x) - scalarTerminalPrimitive T φ.timeDeriv (s, x)) =
        fun _ => φ.toCylinder (T, x) := by
      ext s
      simp [hprim s x]
    simp [terminalTraceFun, timeMean, hsum, max_eq_left hT.le, inv_mul_cancel_left₀ hT.ne']
  simp [canonicalRep, hterm z.2, hprim z.1 z.2]

/-- On embedded `C¹` periodic test functions `c1SobolevGraph hT.le p φ`, the slice trace operator
at time `s ∈ Icc 0 T` agrees with the spatial `L^p` class of the pointwise slice
`x ↦ φ.toCylinder (s, x)`. -/
theorem sliceTrace_c1 {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {s : ℝ} (hs : s ∈ Icc 0 T) (φ : C1PeriodicTest d) :
    sliceTrace hT p hs (c1SobolevGraph hT.le p φ) =
      ((φ.slice_memLp_top s).mono_exponent le_top).toLp (fun x => φ.toCylinder (s, x)) := by
  apply Lp.ext
  have h1 := sliceTrace_ae_eq hT hs (c1SobolevGraph hT.le p φ)
  have hf : ((c1SobolevGraph hT.le p φ).1 none : _ → ℝ) =ᵐ[cylinderMeasure d T] φ.toCylinder :=
    MemLp.coeFn_toLp ((φ.toCylinder_memLp_top T).mono_exponent le_top)
  have hg : ((c1SobolevGraph hT.le p φ).1 (some none) : _ → ℝ)
      =ᵐ[cylinderMeasure d T] φ.timeDeriv :=
    MemLp.coeFn_toLp ((φ.timeDeriv_memLp_top T).mono_exponent le_top)
  have h2 := canonicalRep_congr_ae_slice hf hg hs
  have h3 : (fun x => canonicalRep T φ.toCylinder φ.timeDeriv (s, x)) =
      fun x => φ.toCylinder (s, x) := by
    ext x
    exact canonicalRep_c1 hT φ (s, x)
  rw [h3] at h2
  exact (h1.trans h2).trans
    (MemLp.coeFn_toLp ((φ.slice_memLp_top s).mono_exponent le_top)).symm

/-- For `u : SobolevGraph d T p` and a test `φ : C1PeriodicTest d` vanishing at `t = 0`, the time
direction residual equals the spatial boundary pairing of `terminalTrace hT p u` with
`φ(T, ·)`. -/
theorem directionResidual_none_of_vanishesAt_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p)
    (φ : C1PeriodicTest d) (hφ0 : φ.VanishesAt 0) :
    directionResidual none φ u.1 =
      ∫ x, terminalTrace hT p u x * φ.toCylinder (T, x) ∂torusMeasure d := by
  simp only [directionResidual, testDeriv, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, testPairing_apply]
  rw [HasWeakTimeDeriv.integral_add_timeDeriv_of_vanishesAt_zero hT
      (SobolevGraph.hasWeakTimeDeriv u) φ hφ0]
  refine integral_congr_ae ?_
  filter_upwards [terminalTrace_ae_eq hT u] with x hx
  rw [hx]

/-- Terminal kernel theorem: an element `u : SobolevGraph d T p` belongs to the candidate weak
terminal subspace `terminalWeakGraph d T p` if and only if its terminal slice trace vanishes. -/
theorem mem_terminalWeakGraph_iff_terminalTrace_eq_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    u.1 ∈ terminalWeakGraph d T p ↔ terminalTrace hT p u = 0 := by
  simp only [terminalWeakGraph, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun hres => ?_, fun h0 ⟨i, φ, hφ⟩ => ?_⟩
  · apply Lp.ext
    refine (ae_eq_zero_of_integral_smoothPeriodic
      ((Lp.memLp (terminalTrace hT p u)).integrable (Fact.out : 1 ≤ p)) fun ψ => ?_).trans
      (Lp.coeFn_zero ℝ p (torusMeasure d)).symm
    let φ := C1PeriodicTest.separated (fun t : ℝ => t) contDiff_id ψ
    have hφ0 : φ.VanishesAt 0 := C1PeriodicTest.separated_vanishesAt contDiff_id ψ rfl
    have h1 := hres ⟨none, φ, fun _ => hφ0⟩
    rw [directionResidual_none_of_vanishesAt_zero hT u φ hφ0] at h1
    have h2 : (∫ x, terminalTrace hT p u x * φ.toCylinder (T, x) ∂torusMeasure d) =
        T * ∫ x, terminalTrace hT p u x * ψ.toTorus x ∂torusMeasure d := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp [φ]
      ring
    rw [h2, mul_eq_zero] at h1
    exact h1.resolve_left hT.ne'
  · cases i with
    | none =>
      rw [directionResidual_none_of_vanishesAt_zero hT u φ (hφ rfl), h0,
        ← integral_zero (UnitAddTorus (Fin d)) ℝ]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ p (torusMeasure d)] with x hx
      rw [hx]
      simp
    | some j =>
      have hj := (SobolevGraph.hasWeakSpaceDeriv u j).2.2 φ
      simp only [directionResidual, testDeriv, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, testPairing_apply]
      linarith

/-- The kernel of `terminalTrace hT p` in `SobolevGraph d T p` is the pullback of
`terminalWeakGraph d T p`. -/
theorem ker_terminalTrace {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LinearMap.ker (terminalTrace (d := d) hT p).toLinearMap =
      (terminalWeakGraph d T p).comap (weakGraph d T p).subtype := by
  ext u
  simp [mem_terminalWeakGraph_iff_terminalTrace_eq_zero hT u]

/-- Subset of `SobolevGraph d T p` attaining prescribed terminal trace `uT : SpatialLp d p`. -/
def terminalDataSet {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (uT : SpatialLp d p) : Set (SobolevGraph d T p) :=
  terminalTrace hT p ⁻¹' {uT}

/-- The set of Sobolev classes with prescribed terminal trace `uT` is closed in the Sobolev graph
norm. -/
theorem isClosed_terminalDataSet {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (uT : SpatialLp d p) :
    IsClosed (terminalDataSet hT p uT) :=
  isClosed_singleton.preimage (terminalTrace hT p).continuous

/-- Affine subspace of `SobolevGraph d T p` with prescribed terminal trace `uT : SpatialLp d p`. -/
def terminalDataAffineSubspace {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (uT : SpatialLp d p) : AffineSubspace ℝ (SobolevGraph d T p) :=
  (AffineSubspace.mk' uT (⊥ : Submodule ℝ (SpatialLp d p))).comap
    (terminalTrace hT p).toLinearMap.toAffineMap

@[simp] theorem coe_terminalDataAffineSubspace {d : ℕ} {T : ℝ} (hT : 0 < T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (uT : SpatialLp d p) :
    (terminalDataAffineSubspace hT p uT : Set (SobolevGraph d T p)) =
      terminalDataSet hT p uT := by
  ext u
  simp [terminalDataAffineSubspace, terminalDataSet, sub_eq_zero]

/-- The affine subspace of `SobolevGraph d T p` with prescribed terminal data `uT` is closed. -/
theorem isClosed_terminalDataAffineSubspace {d : ℕ} {T : ℝ} (hT : 0 < T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (uT : SpatialLp d p) :
    IsClosed (terminalDataAffineSubspace hT p uT : Set (SobolevGraph d T p)) := by
  rw [coe_terminalDataAffineSubspace]
  exact isClosed_terminalDataSet hT p uT

/-- Slice Poincaré inequality for `u : SobolevGraph d T p` with zero terminal data: the spatial
`L^p` norm at time `s ∈ Icc 0 T` is controlled by `(T - s) ^ (1 - p.toReal⁻¹)` times the cylinder
`L^p` norm of the weak time derivative. -/
theorem norm_sliceTrace_le_of_mem_terminalWeakGraph {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (hs : s ∈ Icc 0 T)
    (u : SobolevGraph d T p) (hu : u.1 ∈ terminalWeakGraph d T p) :
    ‖sliceTrace hT p hs u‖ ≤ (T - s) ^ (1 - p.toReal⁻¹) * ‖u.1 (some none)‖ := by
  have huT : terminalTrace hT p u = 0 :=
    (mem_terminalWeakGraph_iff_terminalTrace_eq_zero hT u).mp hu
  have hsub := norm_sliceTrace_sub_le hT hs (right_mem_Icc.mpr hT.le) u
  change ‖terminalTrace hT p u - sliceTrace hT p hs u‖ ≤ _ at hsub
  rwa [huT, zero_sub, norm_neg, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hsub

/-- Uniform slice Poincaré inequality on `[0, T]` for `u : SobolevGraph d T p` with zero terminal
data. -/
theorem norm_sliceTrace_le_uniform_of_mem_terminalWeakGraph {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (hs : s ∈ Icc 0 T)
    (u : SobolevGraph d T p) (hu : u.1 ∈ terminalWeakGraph d T p) :
    ‖sliceTrace hT p hs u‖ ≤ T ^ (1 - p.toReal⁻¹) * ‖u.1 (some none)‖ := by
  refine (norm_sliceTrace_le_of_mem_terminalWeakGraph hT hs u hu).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact Real.rpow_le_rpow (sub_nonneg.mpr hs.2) (by linarith [hs.1])
    (one_sub_toReal_inv_nonneg p)

/-- Any `u : SobolevGraph d T p` in `terminalWeakGraph d T p` agrees almost everywhere on the
cylinder with the scalar terminal primitive of its weak time derivative. -/
theorem ae_eq_scalarTerminalPrimitive_of_mem_terminalWeakGraph {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p)
    (hu : u.1 ∈ terminalWeakGraph d T p) :
    (u.1 none : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      scalarTerminalPrimitive T (u.1 (some none)) := by
  have huT : terminalTrace hT p u = 0 :=
    (mem_terminalWeakGraph_iff_terminalTrace_eq_zero hT u).mp hu
  have huT_zero : terminalTraceFun T (u.1 none) (u.1 (some none)) =ᵐ[torusMeasure d] 0 :=
    (terminalTrace_ae_eq hT u).symm.trans (by rw [huT]; exact Lp.coeFn_zero ℝ p _)
  have huT_cyl : (fun z : ℝ × UnitAddTorus (Fin d) =>
      terminalTraceFun T (u.1 none) (u.1 (some none)) z.2) =ᵐ[cylinderMeasure d T] 0 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp huT_zero
  filter_upwards [HasWeakTimeDeriv.ae_eq_canonicalRep hT (SobolevGraph.hasWeakTimeDeriv u),
    huT_cyl] with z hz hzT
  dsimp [canonicalRep] at hz
  change terminalTraceFun T (u.1 none) (u.1 (some none)) z.2 = 0 at hzT
  linarith

/-- Cylinder `eLpNorm` Poincaré inequality for `u : SobolevGraph d T p` with zero terminal data. -/
theorem eLpNorm_value_le_of_mem_terminalWeakGraph {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p)
    (hu : u.1 ∈ terminalWeakGraph d T p) :
    eLpNorm (u.1 none) p (cylinderMeasure d T) ≤
      ENNReal.ofReal T * eLpNorm (u.1 (some none)) p (cylinderMeasure d T) := by
  rw [eLpNorm_congr_ae (ae_eq_scalarTerminalPrimitive_of_mem_terminalWeakGraph hT u hu)]
  exact eLpNorm_scalarTerminalPrimitive_le hT.le (Lp.memLp (u.1 (some none)))

/-- Cylinder `L^p` norm Poincaré inequality for `u : SobolevGraph d T p` with zero terminal data:
`‖u.1 none‖ ≤ T * ‖u.1 (some none)‖`. -/
theorem norm_value_le_of_mem_terminalWeakGraph {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p)
    (hu : u.1 ∈ terminalWeakGraph d T p) :
    ‖u.1 none‖ ≤ T * ‖u.1 (some none)‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp (u.1 (some none))).eLpNorm_ne_top)
    (eLpNorm_value_le_of_mem_terminalWeakGraph hT u hu)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hT.le] at h1

private lemma canonicalRep_ac_and_deriv {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : Integrable g (cylinderMeasure d T)) :
    ∀ᵐ x ∂torusMeasure d,
      AbsolutelyContinuousOnInterval (fun t => canonicalRep T f g (t, x)) 0 T ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          deriv (fun s => canonicalRep T f g (s, x)) t = g (t, x) := by
  filter_upwards [ae_intervalIntegrable_of_integrable hT hg] with x ⟨_, hgx_iv⟩
  have hP_ac : AbsolutelyContinuousOnInterval
      (fun t => scalarTerminalPrimitive T g (t, x)) 0 T := by
    have hsymm := (hgx_iv.symm).absolutelyContinuousOnInterval_intervalIntegral
      (a := T) left_mem_uIcc
    exact hsymm.symm.congr fun t _ => (scalarTerminalPrimitive_eq_integral_symm T g t x).symm
  have hc_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ => terminalTraceFun T f g x) 0 T :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨hc_ac.add hP_ac, ?_⟩
  filter_upwards [ae_restrict_of_ae hgx_iv.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  have ht_uIcc : t ∈ uIcc 0 T := by
    rw [uIcc_of_le hT]
    exact Ioo_subset_Icc_self ht_mem
  have h_eq_fn : (fun s => canonicalRep T f g (s, x)) =
      fun s => terminalTraceFun T f g x + ∫ r in T..s, g (r, x) := by
    funext s
    simp [canonicalRep, scalarTerminalPrimitive_eq_integral_symm]
  rw [h_eq_fn]
  exact ((ht ht_uIcc T right_mem_uIcc).const_add _).deriv

/-- Temporal Green integration-by-parts formula on the cylinder Sobolev graph for conjugate
exponents `[ENNReal.HolderTriple p q 1]`, with boundary pairings given by `terminalTrace` and
`initialTrace`. -/
theorem sobolev_time_green {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 1]
    (u : SobolevGraph d T p) (v : SobolevGraph d T q) :
    (∫ z, u.1 none z * v.1 (some none) z ∂cylinderMeasure d T) +
      (∫ z, u.1 (some none) z * v.1 none z ∂cylinderMeasure d T) =
      (∫ x, terminalTrace hT p u x * terminalTrace hT q v x ∂torusMeasure d) -
        ∫ x, initialTrace hT p u x * initialTrace hT q v x ∂torusMeasure d := by
  let u_rep := canonicalRep T (u.1 none) (u.1 (some none))
  let v_rep := canonicalRep T (v.1 none) (v.1 (some none))
  have hu_wk := SobolevGraph.hasWeakTimeDeriv u
  have hv_wk := SobolevGraph.hasWeakTimeDeriv v
  have hu_ae : (u.1 none : _ → ℝ) =ᵐ[cylinderMeasure d T] u_rep :=
    HasWeakTimeDeriv.ae_eq_canonicalRep hT hu_wk
  have hv_ae : (v.1 none : _ → ℝ) =ᵐ[cylinderMeasure d T] v_rep :=
    HasWeakTimeDeriv.ae_eq_canonicalRep hT hv_wk
  have hu_rep_lp : MemLp u_rep p (cylinderMeasure d T) := (Lp.memLp (u.1 none)).ae_eq hu_ae
  have hv_rep_lp : MemLp v_rep q (cylinderMeasure d T) := (Lp.memLp (v.1 none)).ae_eq hv_ae
  have huv_int : Integrable (fun z => u_rep z * v.1 (some none) z) (cylinderMeasure d T) :=
    hu_rep_lp.integrable_mul (Lp.memLp (v.1 (some none)))
  have hvu_int : Integrable (fun z => u.1 (some none) z * v_rep z) (cylinderMeasure d T) :=
    (Lp.memLp (u.1 (some none))).integrable_mul hv_rep_lp
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have hu0_lp := memLp_canonicalRep_slice hT.le (Lp.memLp (u.1 none))
    (Lp.memLp (u.1 (some none))) h0_mem
  have hv0_lp := memLp_canonicalRep_slice hT.le (Lp.memLp (v.1 none))
    (Lp.memLp (v.1 (some none))) h0_mem
  have huT_lp := memLp_canonicalRep_slice hT.le (Lp.memLp (u.1 none))
    (Lp.memLp (u.1 (some none))) hT_mem
  have hvT_lp := memLp_canonicalRep_slice hT.le (Lp.memLp (v.1 none))
    (Lp.memLp (v.1 (some none))) hT_mem
  have h0_int : Integrable (fun x => u_rep (0, x) * v_rep (0, x)) (torusMeasure d) :=
    hu0_lp.integrable_mul hv0_lp
  have hT_int : Integrable (fun x => u_rep (T, x) * v_rep (T, x)) (torusMeasure d) :=
    huT_lp.integrable_mul hvT_lp
  have h_lhs1 : (∫ z, u.1 none z * v.1 (some none) z ∂cylinderMeasure d T) =
      ∫ z, u_rep z * v.1 (some none) z ∂cylinderMeasure d T :=
    integral_congr_ae (hu_ae.mul (ae_eq_refl _))
  have h_lhs2 : (∫ z, u.1 (some none) z * v.1 none z ∂cylinderMeasure d T) =
      ∫ z, u.1 (some none) z * v_rep z ∂cylinderMeasure d T :=
    integral_congr_ae ((ae_eq_refl _).mul hv_ae)
  have h_rhsT : (∫ x, terminalTrace hT p u x * terminalTrace hT q v x ∂torusMeasure d) =
      ∫ x, u_rep (T, x) * v_rep (T, x) ∂torusMeasure d :=
    integral_congr_ae ((sliceTrace_ae_eq hT hT_mem u).mul (sliceTrace_ae_eq hT hT_mem v))
  have h_rhs0 : (∫ x, initialTrace hT p u x * initialTrace hT q v x ∂torusMeasure d) =
      ∫ x, u_rep (0, x) * v_rep (0, x) ∂torusMeasure d :=
    integral_congr_ae ((sliceTrace_ae_eq hT h0_mem u).mul (sliceTrace_ae_eq hT h0_mem v))
  rw [h_lhs1, h_lhs2, h_rhsT, h_rhs0]
  have huv_int' : Integrable (fun z => u_rep z * v.1 (some none) z)
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := huv_int
  have hvu_int' : Integrable (fun z => u.1 (some none) z * v_rep z)
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hvu_int
  change (∫ z, u_rep z * v.1 (some none) z ∂(volume.restrict (Ioo 0 T)).prod (torusMeasure d)) +
      (∫ z, u.1 (some none) z * v_rep z ∂(volume.restrict (Ioo 0 T)).prod (torusMeasure d)) = _
  rw [integral_prod_symm _ huv_int', integral_prod_symm _ hvu_int']
  have heq : (fun x => ∫ t in Ioo 0 T, u_rep (t, x) * v.1 (some none) (t, x)) =ᵐ[torusMeasure d]
      fun x => (u_rep (T, x) * v_rep (T, x) - u_rep (0, x) * v_rep (0, x)) -
        ∫ t in Ioo 0 T, u.1 (some none) (t, x) * v_rep (t, x) := by
    filter_upwards [canonicalRep_ac_and_deriv hT.le (u.1 none) hu_wk.2.1,
      canonicalRep_ac_and_deriv hT.le (v.1 none) hv_wk.2.1] with x ⟨hux_ac, hdu_ae⟩ ⟨hvx_ac, hdv_ae⟩
    have h_ibp := hux_ac.integral_mul_deriv_eq_deriv_mul hvx_ac
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at h_ibp
    have h1 : (∫ t in Ioo 0 T, u_rep (t, x) * v.1 (some none) (t, x)) =
        ∫ t in Ioo 0 T, u_rep (t, x) * deriv (fun s => v_rep (s, x)) t := by
      refine integral_congr_ae ?_
      filter_upwards [hdv_ae] with t ht
      rw [ht]
    have h2 : (∫ t in Ioo 0 T, deriv (fun s => u_rep (s, x)) t * v_rep (t, x)) =
        ∫ t in Ioo 0 T, u.1 (some none) (t, x) * v_rep (t, x) := by
      refine integral_congr_ae ?_
      filter_upwards [hdu_ae] with t ht
      rw [ht]
    rw [h1, h_ibp, h2]
  have hdiff : Integrable (fun x => u_rep (T, x) * v_rep (T, x) - u_rep (0, x) * v_rep (0, x))
      (torusMeasure d) := hT_int.sub h0_int
  have hvu_right : Integrable (fun x => ∫ t in Ioo 0 T, u.1 (some none) (t, x) * v_rep (t, x))
      (torusMeasure d) := hvu_int'.integral_prod_right
  rw [integral_congr_ae heq, integral_sub hdiff hvu_right, integral_sub hT_int h0_int]
  ring

/-- Temporal Green formula when `u` belongs to `terminalWeakGraph d T p`: the terminal boundary
pairing vanishes, leaving only the initial boundary pairing at `t = 0`. -/
theorem sobolev_time_green_of_mem_terminalWeakGraph_left {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 1]
    (u : SobolevGraph d T p) (hu : u.1 ∈ terminalWeakGraph d T p)
    (v : SobolevGraph d T q) :
    (∫ z, u.1 none z * v.1 (some none) z ∂cylinderMeasure d T) +
      (∫ z, u.1 (some none) z * v.1 none z ∂cylinderMeasure d T) =
      -∫ x, initialTrace hT p u x * initialTrace hT q v x ∂torusMeasure d := by
  have huT : terminalTrace hT p u = 0 :=
    (mem_terminalWeakGraph_iff_terminalTrace_eq_zero hT u).mp hu
  have hT_zero : (∫ x, terminalTrace hT p u x * terminalTrace hT q v x ∂torusMeasure d) = 0 := by
    rw [huT, ← integral_zero (UnitAddTorus (Fin d)) ℝ]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ p (torusMeasure d)] with x hx
    rw [hx]
    simp
  rw [sobolev_time_green hT u v, hT_zero, zero_sub]

/-- Temporal Green formula when `v` belongs to `terminalWeakGraph d T q`: the terminal boundary
pairing vanishes, leaving only the initial boundary pairing at `t = 0`. -/
theorem sobolev_time_green_of_mem_terminalWeakGraph_right {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 1]
    (u : SobolevGraph d T p) (v : SobolevGraph d T q)
    (hv : v.1 ∈ terminalWeakGraph d T q) :
    (∫ z, u.1 none z * v.1 (some none) z ∂cylinderMeasure d T) +
      (∫ z, u.1 (some none) z * v.1 none z ∂cylinderMeasure d T) =
      -∫ x, initialTrace hT p u x * initialTrace hT q v x ∂torusMeasure d := by
  have hvT : terminalTrace hT q v = 0 :=
    (mem_terminalWeakGraph_iff_terminalTrace_eq_zero hT v).mp hv
  have hT_zero : (∫ x, terminalTrace hT p u x * terminalTrace hT q v x ∂torusMeasure d) = 0 := by
    rw [hvT, ← integral_zero (UnitAddTorus (Fin d)) ℝ]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ q (torusMeasure d)] with x hx
    rw [hx]
    simp
  rw [sobolev_time_green hT u v, hT_zero, zero_sub]

/-- Spatial Green integration-by-parts formula for a Sobolev class `u : SobolevGraph d T p`
against the Sobolev embedding `c1SobolevGraph hT q φ` of any `C¹` periodic test `φ`. -/
theorem sobolev_space_green_c1 {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : SobolevGraph d T p) (φ : C1PeriodicTest d) (i : Fin d) :
    (∫ z, u.1 none z * (c1SobolevGraph hT q φ).1 (some (some i)) z ∂cylinderMeasure d T) +
      (∫ z, u.1 (some (some i)) z * (c1SobolevGraph hT q φ).1 none z ∂cylinderMeasure d T) =
      0 := by
  have hφ0 : ((c1SobolevGraph hT q φ).1 none : _ → ℝ) =ᵐ[cylinderMeasure d T] φ.toCylinder :=
    MemLp.coeFn_toLp ((φ.toCylinder_memLp_top T).mono_exponent le_top)
  have hφi : ((c1SobolevGraph hT q φ).1 (some (some i)) : _ → ℝ)
      =ᵐ[cylinderMeasure d T] φ.spaceDeriv i :=
    MemLp.coeFn_toLp ((φ.spaceDeriv_memLp_top T i).mono_exponent le_top)
  have h1 : (∫ z, u.1 none z * (c1SobolevGraph hT q φ).1 (some (some i)) z ∂cylinderMeasure d T) =
      ∫ z, u.1 none z * φ.spaceDeriv i z ∂cylinderMeasure d T :=
    integral_congr_ae ((ae_eq_refl _).mul hφi)
  have h2 : (∫ z, u.1 (some (some i)) z * (c1SobolevGraph hT q φ).1 none z ∂cylinderMeasure d T) =
      ∫ z, u.1 (some (some i)) z * φ.toCylinder z ∂cylinderMeasure d T :=
    integral_congr_ae ((ae_eq_refl _).mul hφ0)
  rw [h1, h2, (SobolevGraph.hasWeakSpaceDeriv u i).2.2 φ]
  ring

end
end AnalysisBase.Sobolev.CylinderTraceTheorem
