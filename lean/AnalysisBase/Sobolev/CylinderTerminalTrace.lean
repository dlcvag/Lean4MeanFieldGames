/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CylinderTraceTheorem

/-!
# Terminal trace on the space-time cylinder `(0, T) × 𝕋^d`

This module develops the terminal trace `terminalSlice` at `t = T` on the first-order cylinder
Sobolev graph `SobolevGraph d T p` (`0 < T`, `1 ≤ p ≤ ∞`), matching the initial trace
`AnalysisBase.Sobolev.CylinderTraceTheorem.initialSlice` via the time-reversal involution
`t ↦ T - t`:

* `timeReverseMap`, `timeReverseTest`, and `timeReverseSobolev`: time reversal `(t, x) ↦ (T - t, x)`
  preserves `cylinderMeasure d T`, acts as an involutive linear isometry equivalence on
  `SobolevGraph d T p`, and swaps `terminalTrace` and `initialTrace` (and more generally
  `sliceTrace hT p s` with `sliceTrace hT p (T - s)`).
* `terminalSlice` and existence/uniqueness theorems (`memLp_canonicalRep_terminal_slice`,
  `terminalTrace_apply_eq_terminalSlice`, `norm_terminalSlice_le`, `exists_unique_terminalSlice`,
  `terminalSlice_unique_of_integral_eq`).
* Agreement with the classical boundary value `u(T, ·)` for functions continuous up to `t = T`
  (`terminalSlice_ae_eq_of_continuousOn`, `terminalSlice_ae_eq_of_continuousOn_Icc`) and for
  `C¹` periodic tests (`terminalSlice_c1`).
* Integration by parts in time retaining both endpoint traces `terminalSlice` and `initialSlice`
  against `C¹` periodic tests (`cylinder_time_integration_by_parts_c1`) and conjugate Sobolev
  classes (`cylinder_time_integration_by_parts_sobolev`).

Sources: Evans, *Partial Differential Equations* (`evansPartialDifferentialEquations2010`), Section
5.9.2, Theorem 2 (printed p. 302); Gilbarg and Trudinger, *Elliptic Partial Differential Equations
of Second Order* (`GilTru`), Chapter 7.
-/

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTrace AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderRepresentative AnalysisBase.Sobolev.CylinderTraceTheorem
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev.CylinderTerminalTrace

noncomputable section

/-! ### Time reversal `(t, x) ↦ (T - t, x)` on tests, weak derivatives, and `SobolevGraph` -/

/-- Time reversal `(t, x) ↦ (T - t, x)` on `ℝ × 𝕋^d`. -/
def timeReverseMap {d : ℕ} (T : ℝ) (z : ℝ × UnitAddTorus (Fin d)) :
    ℝ × UnitAddTorus (Fin d) :=
  (T - z.1, z.2)

@[simp] theorem timeReverseMap_involutive {d : ℕ} (T : ℝ) (z : ℝ × UnitAddTorus (Fin d)) :
    timeReverseMap T (timeReverseMap T z) = z := by
  simp [timeReverseMap]

/-- Time reversal preserves `cylinderMeasure d T`. -/
theorem measurePreserving_timeReverse (d : ℕ) (T : ℝ) :
    MeasurePreserving (timeReverseMap (d := d) T) (cylinderMeasure d T) (cylinderMeasure d T) := by
  have hpre : (fun t : ℝ => T - t) ⁻¹' Ioo 0 T = Ioo 0 T := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have ht_mp : MeasurePreserving (fun t : ℝ => T - t) (volume.restrict (Ioo 0 T))
      (volume.restrict (Ioo 0 T)) := by
    have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) T).restrict_preimage_emb
      (Homeomorph.subLeft T).measurableEmbedding (Ioo 0 T)
    rwa [hpre] at h1
  exact ht_mp.prod (MeasurePreserving.id (torusMeasure d))

/-- Time-reversed periodic `C¹` test `(t, x) ↦ φ (T - t, x)`. -/
def timeReverseTest {d : ℕ} (T : ℝ) (φ : C1PeriodicTest d) : C1PeriodicTest d where
  toFun p := φ (T - p.1, p.2)
  contDiff := φ.contDiff.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  periodic t := φ.periodic (T - t)

@[simp] theorem timeReverseTest_toCylinder {d : ℕ} (T : ℝ) (φ : C1PeriodicTest d)
    (z : ℝ × UnitAddTorus (Fin d)) :
    (timeReverseTest T φ).toCylinder z = φ.toCylinder (timeReverseMap T z) :=
  rfl

@[simp] theorem timeReverseTest_timeDeriv {d : ℕ} (T : ℝ) (φ : C1PeriodicTest d)
    (z : ℝ × UnitAddTorus (Fin d)) :
    (timeReverseTest T φ).timeDeriv z = -φ.timeDeriv (timeReverseMap T z) := by
  have h1 : HasDerivAt (fun s : ℝ => (timeReverseTest T φ).toCylinder (s, z.2))
      ((timeReverseTest T φ).timeDeriv z) z.1 :=
    (timeReverseTest T φ).hasDerivAt_time z.2 z.1
  have h2 : HasDerivAt (fun s : ℝ => φ.toCylinder (T - s, z.2))
      (-φ.timeDeriv (T - z.1, z.2)) z.1 := by
    have ha := φ.hasDerivAt_time z.2 (T - z.1)
    have hb : HasDerivAt (fun s : ℝ => T - s) (-1) z.1 := (hasDerivAt_id z.1).const_sub T
    have hc := ha.comp z.1 hb
    simpa only [Function.comp_def, mul_neg, mul_one] using hc
  have heq : (fun s : ℝ => (timeReverseTest T φ).toCylinder (s, z.2)) =
      fun s => φ.toCylinder (T - s, z.2) := by
    ext s
    rfl
  rw [heq] at h1
  exact h1.unique h2

@[simp] theorem timeReverseTest_spaceDeriv {d : ℕ} (T : ℝ) (φ : C1PeriodicTest d) (i : Fin d)
    (z : ℝ × UnitAddTorus (Fin d)) :
    (timeReverseTest T φ).spaceDeriv i z = φ.spaceDeriv i (timeReverseMap T z) := by
  rcases z with ⟨t, x⟩
  let y := torusSection d x
  have hy : torusQuotient d y = x := (cellEquiv d).symm_apply_apply x
  have h1 : (timeReverseTest T φ).spaceDeriv i (t, x) =
      partialDeriv i (fun w => (timeReverseTest T φ) (t, w)) y := by
    rw [← hy, (timeReverseTest T φ).spaceDeriv_lift t y i,
      (timeReverseTest T φ).partialDeriv_slice t y i]
  have h2 : φ.spaceDeriv i (timeReverseMap T (t, x)) =
      partialDeriv i (fun w => φ (T - t, w)) y := by
    change φ.spaceDeriv i (T - t, x) = _
    rw [← hy, φ.spaceDeriv_lift (T - t) y i, φ.partialDeriv_slice (T - t) y i]
  rw [h1, h2]
  rfl

@[simp] theorem timeReverseTest_vanishesAt_zero_iff {d : ℕ} (T : ℝ) (φ : C1PeriodicTest d) :
    (timeReverseTest T φ).VanishesAt 0 ↔ φ.VanishesAt T := by
  simp [C1PeriodicTest.VanishesAt, timeReverseTest]

@[simp] theorem timeReverseTest_vanishesAt_terminal_iff {d : ℕ} (T : ℝ) (φ : C1PeriodicTest d) :
    (timeReverseTest T φ).VanishesAt T ↔ φ.VanishesAt 0 := by
  simp [C1PeriodicTest.VanishesAt, timeReverseTest]

@[simp] theorem timeReverseTest_interiorTime_iff {d : ℕ} (T : ℝ) (φ : C1PeriodicTest d) :
    (timeReverseTest T φ).InteriorTime T ↔ φ.InteriorTime T := by
  simp [C1PeriodicTest.InteriorTime, and_comm]

/-- Weak time differentiation under time reversal `t ↦ T - t`:
if `g` is the weak time derivative of `f`, then `-g ∘ rev` is the weak time derivative of
`f ∘ rev`. -/
theorem hasWeakTimeDeriv_timeReverse {d : ℕ} {T : ℝ} {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakTimeDeriv (d := d) (T := T) f g) :
    HasWeakTimeDeriv (d := d) (T := T) (f ∘ timeReverseMap T)
      (fun z => -g (timeReverseMap T z)) := by
  have hmp := measurePreserving_timeReverse d T
  have hme : MeasurableEmbedding (timeReverseMap (d := d) T) :=
    ((Homeomorph.subLeft T).prodCongr (Homeomorph.refl _)).measurableEmbedding
  refine ⟨hmp.integrable_comp_of_integrable h.1, hmp.integrable_comp_of_integrable h.2.1.neg,
    fun φ hφ => ?_⟩
  have hψ : (timeReverseTest T φ).InteriorTime T :=
    (timeReverseTest_interiorTime_iff T φ).mpr hφ
  have h_eq := h.2.2 (timeReverseTest T φ) hψ
  have hL : (∫ z, (-g (timeReverseMap T z)) * φ.toCylinder z ∂cylinderMeasure d T) =
      -(∫ z, g z * (timeReverseTest T φ).toCylinder z ∂cylinderMeasure d T) := by
    have hchg := hmp.integral_comp hme (fun w => -g w * φ.toCylinder (timeReverseMap T w))
    have hcomp : (fun z => -g (timeReverseMap T z) * φ.toCylinder z) =
        fun z => -g (timeReverseMap T z) *
          φ.toCylinder (timeReverseMap T (timeReverseMap T z)) := by
      ext z
      simp only [timeReverseMap_involutive]
    rw [hcomp]
    change ∫ z, (fun w => -g w * φ.toCylinder (timeReverseMap T w)) (timeReverseMap T z)
      ∂cylinderMeasure d T = _
    rw [hchg, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [timeReverseTest_toCylinder]
    ring
  have hR : (∫ z, (f ∘ timeReverseMap T) z * φ.timeDeriv z ∂cylinderMeasure d T) =
      -(∫ z, f z * (timeReverseTest T φ).timeDeriv z ∂cylinderMeasure d T) := by
    have hchg := hmp.integral_comp hme (fun w => f w * φ.timeDeriv (timeReverseMap T w))
    have hcomp : (fun z => (f ∘ timeReverseMap T) z * φ.timeDeriv z) =
        fun z => f (timeReverseMap T z) *
          φ.timeDeriv (timeReverseMap T (timeReverseMap T z)) := by
      ext z
      simp only [Function.comp_apply, timeReverseMap_involutive]
    rw [hcomp]
    change ∫ z, (fun w => f w * φ.timeDeriv (timeReverseMap T w)) (timeReverseMap T z)
      ∂cylinderMeasure d T = _
    rw [hchg, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp [timeReverseTest_timeDeriv]
  rw [hL, hR, h_eq, neg_neg]

/-- Weak spatial differentiation commutes with time reversal `t ↦ T - t`. -/
theorem hasWeakSpaceDeriv_timeReverse {d : ℕ} {T : ℝ} {i : Fin d}
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakSpaceDeriv (d := d) (T := T) i f g) :
    HasWeakSpaceDeriv (d := d) (T := T) i (f ∘ timeReverseMap T) (g ∘ timeReverseMap T) := by
  have hmp := measurePreserving_timeReverse d T
  have hme : MeasurableEmbedding (timeReverseMap (d := d) T) :=
    ((Homeomorph.subLeft T).prodCongr (Homeomorph.refl _)).measurableEmbedding
  refine ⟨hmp.integrable_comp_of_integrable h.1, hmp.integrable_comp_of_integrable h.2.1,
    fun φ => ?_⟩
  have h_eq := h.2.2 (timeReverseTest T φ)
  have hL : (∫ z, (g ∘ timeReverseMap T) z * φ.toCylinder z ∂cylinderMeasure d T) =
      ∫ z, g z * (timeReverseTest T φ).toCylinder z ∂cylinderMeasure d T := by
    have hchg := hmp.integral_comp hme (fun w => g w * φ.toCylinder (timeReverseMap T w))
    have hcomp : (fun z => (g ∘ timeReverseMap T) z * φ.toCylinder z) =
        fun z => g (timeReverseMap T z) *
          φ.toCylinder (timeReverseMap T (timeReverseMap T z)) := by
      ext z
      simp only [Function.comp_apply, timeReverseMap_involutive]
    rw [hcomp]
    change ∫ z, (fun w => g w * φ.toCylinder (timeReverseMap T w)) (timeReverseMap T z)
      ∂cylinderMeasure d T = _
    rw [hchg]
    rfl
  have hR : (∫ z, (f ∘ timeReverseMap T) z * φ.spaceDeriv i z ∂cylinderMeasure d T) =
      ∫ z, f z * (timeReverseTest T φ).spaceDeriv i z ∂cylinderMeasure d T := by
    have hchg := hmp.integral_comp hme (fun w => f w * φ.spaceDeriv i (timeReverseMap T w))
    have hcomp : (fun z => (f ∘ timeReverseMap T) z * φ.spaceDeriv i z) =
        fun z => f (timeReverseMap T z) *
          φ.spaceDeriv i (timeReverseMap T (timeReverseMap T z)) := by
      ext z
      simp only [Function.comp_apply, timeReverseMap_involutive]
    rw [hcomp]
    change ∫ z, (fun w => f w * φ.spaceDeriv i (timeReverseMap T w)) (timeReverseMap T z)
      ∂cylinderMeasure d T = _
    rw [hchg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp [timeReverseTest_spaceDeriv]
  rw [hL, hR, h_eq]

private def revCompLp {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CylinderLp d T p →ₗ[ℝ] CylinderLp d T p :=
  Lp.compMeasurePreservingₗ ℝ (timeReverseMap (d := d) T) (measurePreserving_timeReverse d T)

private lemma revCompLp_coeFn {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : CylinderLp d T p) :
    (⇑(revCompLp T p g) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      (⇑g ∘ timeReverseMap T) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_timeReverse d T)

private lemma revCompLp_involutive {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : CylinderLp d T p) : revCompLp T p (revCompLp T p g) = g := by
  apply Lp.ext
  have hmp := measurePreserving_timeReverse d T
  have h1 := revCompLp_coeFn T p (revCompLp T p g)
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp (revCompLp_coeFn T p g)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1]
  simpa [Function.comp, timeReverseMap_involutive] using hz2

private lemma norm_revCompLp {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : CylinderLp d T p) : ‖revCompLp T p g‖ = ‖g‖ :=
  Lp.norm_compMeasurePreserving g (measurePreserving_timeReverse d T)

private def timeReverseJet {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Jet d T p ≃ₗᵢ[ℝ] Jet d T p where
  toFun u j := match j with
    | none => revCompLp T p (u none)
    | some none => -revCompLp T p (u (some none))
    | some (some i) => revCompLp T p (u (some (some i)))
  map_add' u v := by
    funext j
    rcases j with _ | _ | i <;> dsimp
    · exact map_add (revCompLp T p) (u none) (v none)
    · rw [map_add, neg_add_rev, add_comm]
    · exact map_add (revCompLp T p) (u (some (some i))) (v (some (some i)))
  map_smul' c u := by
    funext j
    rcases j with _ | _ | i <;> dsimp
    · exact map_smul (revCompLp T p) c (u none)
    · rw [map_smul, smul_neg]
    · exact map_smul (revCompLp T p) c (u (some (some i)))
  invFun u j := match j with
    | none => revCompLp T p (u none)
    | some none => -revCompLp T p (u (some none))
    | some (some i) => revCompLp T p (u (some (some i)))
  left_inv u := by
    funext j
    rcases j with _ | _ | i <;> dsimp <;> simp [revCompLp_involutive]
  right_inv u := by
    funext j
    rcases j with _ | _ | i <;> dsimp <;> simp [revCompLp_involutive]
  norm_map' u := by
    simp only [Pi.norm_def]
    congr 1
    refine Finset.sup_congr rfl fun j _ => ?_
    rw [← NNReal.coe_inj, coe_nnnorm, coe_nnnorm]
    rcases j with _ | _ | i <;> dsimp
    · exact norm_revCompLp T p (u none)
    · exact (norm_neg _).trans (norm_revCompLp T p (u (some none)))
    · exact norm_revCompLp T p (u (some (some i)))

private lemma timeReverseJet_involutive {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : Jet d T p) : timeReverseJet T p (timeReverseJet T p u) = u := by
  funext j
  rcases j with _ | _ | i <;> dsimp [timeReverseJet] <;> simp [revCompLp_involutive]

private lemma timeReverseJet_mem_weakGraph {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Jet d T p} (hu : u ∈ weakGraph d T p) :
    timeReverseJet T p u ∈ weakGraph d T p := by
  rw [mem_weakGraph_iff] at hu ⊢
  have h0 : (⇑(timeReverseJet T p u none) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      (u none ∘ timeReverseMap T) := by
    dsimp [timeReverseJet]
    exact revCompLp_coeFn T p (u none)
  have ht : (⇑(timeReverseJet T p u (some none)) : ℝ × UnitAddTorus (Fin d) → ℝ)
      =ᵐ[cylinderMeasure d T] fun z => -(u (some none) (timeReverseMap T z)) := by
    dsimp [timeReverseJet]
    exact (Lp.coeFn_neg (revCompLp T p (u (some none)))).trans
      (revCompLp_coeFn T p (u (some none))).neg
  refine ⟨(hasWeakTimeDeriv_congr h0 ht).mpr (hasWeakTimeDeriv_timeReverse hu.1), fun i => ?_⟩
  have hi : (⇑(timeReverseJet T p u (some (some i))) : ℝ × UnitAddTorus (Fin d) → ℝ)
      =ᵐ[cylinderMeasure d T] (u (some (some i)) ∘ timeReverseMap T) := by
    dsimp [timeReverseJet]
    exact revCompLp_coeFn T p (u (some (some i)))
  exact (hasWeakSpaceDeriv_congr h0 hi).mpr (hasWeakSpaceDeriv_timeReverse (hu.2 i))

/-- Involutive linear isometry equivalence on `SobolevGraph d T p` induced by time reversal
`t ↦ T - t`. -/
def timeReverseSobolev {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevGraph d T p ≃ₗᵢ[ℝ] SobolevGraph d T p where
  toFun u := ⟨timeReverseJet T p u.1, timeReverseJet_mem_weakGraph u.2⟩
  invFun u := ⟨timeReverseJet T p u.1, timeReverseJet_mem_weakGraph u.2⟩
  map_add' u v := Subtype.ext (map_add (timeReverseJet T p) u.1 v.1)
  map_smul' c u := Subtype.ext (map_smul (timeReverseJet T p) (c : ℝ) u.1)
  left_inv u := Subtype.ext (timeReverseJet_involutive T p u.1)
  right_inv u := Subtype.ext (timeReverseJet_involutive T p u.1)
  norm_map' u := (timeReverseJet T p).norm_map u.1

/-- Time reversal on `SobolevGraph d T p` is an involution. -/
theorem timeReverseSobolev_involutive {d : ℕ} (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) : timeReverseSobolev T p (timeReverseSobolev T p u) = u :=
  Subtype.ext (timeReverseJet_involutive T p u.1)

/-- Time reversal relates `sliceTrace` at `s` and `T - s` on `SobolevGraph d T p`. -/
theorem sliceTrace_timeReverseSobolev {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {s : ℝ} (hs : s ∈ Icc 0 T) (u : SobolevGraph d T p) :
    sliceTrace hT p hs (timeReverseSobolev T p u) =
      sliceTrace hT p (s := T - s) (mem_Icc.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩) u := by
  let U : ℝ → SpatialLp d p := fun t =>
    if ht : t ∈ Icc 0 T then sobolevTimeRep hT.le u (T - t) else 0
  have hU_cont : ContinuousOn U (Icc 0 T) := by
    have h1 : ContinuousOn (fun t : ℝ => sobolevTimeRep hT.le u (T - t)) (Icc 0 T) :=
      (continuousOn_sobolevTimeRep hT.le u).comp (continuous_const.sub continuous_id).continuousOn
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine h1.congr fun t ht => ?_
    dsimp only [U]
    exact dite_eq_left ht
  have hU_rep : IsTimeRepresentative ((timeReverseSobolev T p u).1 none) U := by
    refine ⟨hU_cont, ?_⟩
    have hu_rep := (isTimeRepresentative_sobolevTimeRep hT u).2
    have hpre : (fun t : ℝ => T - t) ⁻¹' Ioo 0 T = Ioo 0 T := by
      ext t
      simp only [mem_preimage, mem_Ioo]
      exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    have ht_mp : MeasurePreserving (fun t : ℝ => T - t) (volume.restrict (Ioo 0 T))
        (volume.restrict (Ioo 0 T)) := by
      have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) T).restrict_preimage_emb
        (Homeomorph.subLeft T).measurableEmbedding (Ioo 0 T)
      rwa [hpre] at h1
    have hu_rev : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (fun x => (sobolevTimeRep hT.le u (T - t)) x) =ᵐ[torusMeasure d]
          fun x => u.1 none (T - t, x) :=
      ht_mp.quasiMeasurePreserving.ae hu_rep
    have hcomp_ae : (⇑((timeReverseSobolev T p u).1 none) : ℝ × UnitAddTorus (Fin d) → ℝ)
        =ᵐ[cylinderMeasure d T] fun z => u.1 none (T - z.1, z.2) := by
      dsimp [timeReverseSobolev, timeReverseJet]
      exact revCompLp_coeFn T p (u.1 none)
    have hcomp_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (fun x => u.1 none (T - t, x)) =ᵐ[torusMeasure d]
          fun x => (timeReverseSobolev T p u).1 none (t, x) :=
      Measure.ae_ae_of_ae_prod hcomp_ae.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_rev, hcomp_slice] with t ht h1 h2
    have hUt : U t = sobolevTimeRep hT.le u (T - t) := by
      dsimp only [U]
      exact dite_eq_left (Ioo_subset_Icc_self ht)
    rw [hUt]
    exact h1.trans h2
  have h_eq := sobolevTimeRep_unique hT (timeReverseSobolev T p u) hU_rep hs
  have hUs : U s = sobolevTimeRep hT.le u (T - s) := by
    dsimp only [U]
    exact dite_eq_left hs
  rw [hUs] at h_eq
  rw [sliceTrace_apply, sliceTrace_apply]
  exact h_eq.symm

/-- `terminalTrace` is the `initialTrace` of the time-reversed Sobolev class. -/
theorem terminalTrace_eq_initialTrace_timeReverse {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    terminalTrace hT p u = initialTrace hT p (timeReverseSobolev T p u) := by
  have h := (sliceTrace_timeReverseSobolev hT p (left_mem_Icc.mpr hT.le) u).symm
  rw [sliceTrace_apply, sliceTrace_apply, sub_zero] at h
  dsimp only [terminalTrace, initialTrace]
  rw [sliceTrace_apply, sliceTrace_apply]
  exact h

/-- `initialTrace` is the `terminalTrace` of the time-reversed Sobolev class. -/
theorem initialTrace_eq_terminalTrace_timeReverse {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    initialTrace hT p u = terminalTrace hT p (timeReverseSobolev T p u) := by
  have h := (sliceTrace_timeReverseSobolev hT p (right_mem_Icc.mpr hT.le) u).symm
  rw [sliceTrace_apply, sliceTrace_apply, sub_self] at h
  dsimp only [terminalTrace, initialTrace]
  rw [sliceTrace_apply, sliceTrace_apply]
  exact h

/-! ### The terminal slice definition, existence, uniqueness, and norm bound -/

open Classical in
/-- The terminal slice of a cylinder Sobolev class `u`: the spatial `Lp` class of
`x ↦ canonicalRep T (u.1 none) (u.1 (some none)) (T, x)`, the representative reconstructed from
the value `u.1 none` and the weak time derivative `u.1 (some none)`, at time `t = T`.

The guard holds for all `0 ≤ T` by `memLp_canonicalRep_terminal_slice`, and for `0 < T` this
agrees with `terminalTrace hT p u` (`terminalTrace_apply_eq_terminalSlice`). -/
def terminalSlice {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) : SpatialLp d p :=
  if h : MemLp (fun x => canonicalRep T (u.1 none) (u.1 (some none)) (T, x)) p
      (torusMeasure d) then
    h.toLp _
  else 0

/-- The guard in `terminalSlice` always holds for `0 ≤ T`: the terminal slice of the
reconstructed representative of a Sobolev class is in `Lp`. -/
theorem memLp_canonicalRep_terminal_slice {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    MemLp (fun x => canonicalRep T (u.1 none) (u.1 (some none)) (T, x)) p (torusMeasure d) :=
  memLp_canonicalRep_slice hT (Lp.memLp (u.1 none)) (Lp.memLp (u.1 (some none)))
    (right_mem_Icc.mpr hT)

/-- The bounded linear terminal trace operator `terminalTrace hT p` evaluates to `terminalSlice`
when `0 < T`. -/
theorem terminalTrace_apply_eq_terminalSlice {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    terminalTrace hT p u = terminalSlice u := by
  rw [terminalSlice, dite_eq_left (memLp_canonicalRep_terminal_slice hT.le u)]
  exact canonicalTimeRep_of_mem hT.le (Lp.memLp (u.1 none)) (Lp.memLp (u.1 (some none)))
    (right_mem_Icc.mpr hT.le)

/-- `terminalSlice` is the `initialSlice` of the time-reversed Sobolev class. -/
theorem terminalSlice_eq_initialSlice_timeReverse {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    terminalSlice u = initialSlice (timeReverseSobolev T p u) := by
  rw [← terminalTrace_apply_eq_terminalSlice hT u,
    ← initialTrace_apply_eq_initialSlice hT (timeReverseSobolev T p u),
    terminalTrace_eq_initialTrace_timeReverse hT p u]

/-- Norm bound for `terminalSlice u` in terms of the Sobolev graph norm `‖u‖`. -/
theorem norm_terminalSlice_le {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    ‖terminalSlice u‖ ≤
      (T⁻¹ * T ^ (1 - p.toReal⁻¹) + 2 * T ^ (1 - p.toReal⁻¹)) * ‖u‖ := by
  rw [← terminalTrace_apply_eq_terminalSlice hT u]
  exact norm_sliceTrace_apply_le hT (right_mem_Icc.mpr hT.le) u

/-- Existence and uniqueness of the terminal trace for any pair `(f, g)` in `L^p((0, T) × 𝕋^d)`
satisfying `HasWeakTimeDeriv f g`: there is a unique `SpatialLp d p` class attained at `t = T` by
a continuous `SpatialLp d p`-valued time representative of `f`. -/
theorem exists_unique_terminalTrace_of_hasWeakTimeDeriv {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T))
    (hfg : HasWeakTimeDeriv (d := d) (T := T) f g) :
    ∃! uT : SpatialLp d p,
      ∃ U : ℝ → SpatialLp d p, IsTimeRepresentative (hf.toLp f) U ∧ U T = uT := by
  refine ⟨canonicalTimeRep hT.le hf hg T,
    ⟨canonicalTimeRep hT.le hf hg,
      HasWeakTimeDeriv.isTimeRepresentative_canonicalTimeRep hT hf hg hfg, rfl⟩,
    ?_⟩
  rintro uT ⟨U, hU, rfl⟩
  exact hU.eval_eq hT (HasWeakTimeDeriv.isTimeRepresentative_canonicalTimeRep hT hf hg hfg)
    (right_mem_Icc.mpr hT.le)

/-- Existence and uniqueness of the terminal trace `terminalSlice u` on `SobolevGraph d T p`. -/
theorem exists_unique_terminalSlice {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    ∃! uT : SpatialLp d p,
      ∃ U : ℝ → SpatialLp d p, IsTimeRepresentative (u.1 none) U ∧ U T = uT := by
  refine ⟨terminalSlice u,
    ⟨sobolevTimeRep hT.le u, isTimeRepresentative_sobolevTimeRep hT u,
      by simpa only [sliceTrace_apply] using terminalTrace_apply_eq_terminalSlice hT u⟩,
    ?_⟩
  rintro uT ⟨U, hU, rfl⟩
  rw [← terminalTrace_apply_eq_terminalSlice hT u]
  exact hU.eval_eq hT (isTimeRepresentative_sobolevTimeRep hT u) (right_mem_Icc.mpr hT.le)

/-- Uniqueness of the terminal trace by Green's identity: any `uT : SpatialLp d p` that gives the
right-hand boundary pairing against all `C¹` periodic tests vanishing at `t = 0` equals
`terminalSlice u`. -/
theorem terminalSlice_unique_of_integral_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : SobolevGraph d T p) (uT : SpatialLp d p)
    (h : ∀ φ : C1PeriodicTest d, φ.VanishesAt 0 →
      (∫ z, u.1 none z * φ.timeDeriv z ∂cylinderMeasure d T) +
        (∫ z, u.1 (some none) z * φ.toCylinder z ∂cylinderMeasure d T) =
        ∫ x, uT x * φ.toCylinder (T, x) ∂torusMeasure d) :
    uT = terminalSlice u := by
  rw [← terminalTrace_apply_eq_terminalSlice hT u]
  apply Lp.ext
  have hdiff : Integrable (fun x => uT x - terminalTrace hT p u x) (torusMeasure d) :=
    ((Lp.memLp uT).sub (Lp.memLp (terminalTrace hT p u))).integrable (Fact.out : 1 ≤ p)
  have h_zero : (fun x => uT x - terminalTrace hT p u x) =ᵐ[torusMeasure d] 0 := by
    refine ae_eq_zero_of_integral_smoothPeriodic hdiff fun ψ => ?_
    let φ := C1PeriodicTest.separated (fun t : ℝ => t) contDiff_id ψ
    have hφ0 : φ.VanishesAt 0 := C1PeriodicTest.separated_vanishesAt contDiff_id ψ rfl
    have h1 := h φ hφ0
    have h2 : (∫ z, u.1 none z * φ.timeDeriv z ∂cylinderMeasure d T) +
        (∫ z, u.1 (some none) z * φ.toCylinder z ∂cylinderMeasure d T) =
        ∫ x, terminalTrace hT p u x * φ.toCylinder (T, x) ∂torusMeasure d := by
      rw [add_comm]
      have hres := directionResidual_none_of_vanishesAt_zero hT u φ hφ0
      simpa only [directionResidual, testDeriv, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        testPairing_apply] using hres
    have huT_int : Integrable (fun x => uT x * ψ.toTorus x) (torusMeasure d) :=
      ((Lp.memLp uT).integrable (Fact.out : 1 ≤ p)).mul_of_top_left ψ.toTorus_memLp_top
    have htr_int : Integrable (fun x => terminalTrace hT p u x * ψ.toTorus x)
        (torusMeasure d) :=
      ((Lp.memLp (terminalTrace hT p u)).integrable (Fact.out : 1 ≤ p)).mul_of_top_left
        ψ.toTorus_memLp_top
    have h_eq : ∫ x, (uT x - terminalTrace hT p u x) * ψ.toTorus x ∂torusMeasure d =
        (∫ x, uT x * ψ.toTorus x ∂torusMeasure d) -
          ∫ x, terminalTrace hT p u x * ψ.toTorus x ∂torusMeasure d := by
      have : (fun x => (uT x - terminalTrace hT p u x) * ψ.toTorus x) =
          fun x => uT x * ψ.toTorus x - terminalTrace hT p u x * ψ.toTorus x := by
        ext x
        ring
      rw [this, integral_sub huT_int htr_int]
    have hT_fac : (∫ x, uT x * φ.toCylinder (T, x) ∂torusMeasure d) =
        T * ∫ x, uT x * ψ.toTorus x ∂torusMeasure d := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp [φ]
      ring
    have hT_fac2 : (∫ x, terminalTrace hT p u x * φ.toCylinder (T, x) ∂torusMeasure d) =
        T * ∫ x, terminalTrace hT p u x * ψ.toTorus x ∂torusMeasure d := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp [φ]
      ring
    have hT_mul : T * ∫ x, (uT x - terminalTrace hT p u x) * ψ.toTorus x ∂torusMeasure d = 0 := by
      rw [h_eq, mul_sub, ← hT_fac, ← hT_fac2, ← h1, ← h2, sub_self]
    exact (mul_eq_zero.mp hT_mul).resolve_left hT.ne'
  filter_upwards [h_zero] with x hx
  simp only [Pi.zero_apply] at hx
  linarith

/-! ### Agreement with pointwise values `u(T, ·)` for continuous-up-to-`T` and `C¹` functions -/

private lemma exists_mem_Ioo_of_ae {c d : ℝ} (hcd : c < d) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ioo c d), P t) : ∃ t ∈ Ioo c d, P t := by
  by_contra h
  push Not at h
  have hnot : ∀ᵐ t ∂volume.restrict (Ioo c d), ¬ P t :=
    ae_restrict_of_forall_mem measurableSet_Ioo h
  have hfalse : ∀ᵐ t ∂volume.restrict (Ioo c d), False := by
    filter_upwards [hP, hnot] with t ht1 ht2
    exact ht2 ht1
  have hzero : volume (Ioo c d) = 0 := by
    have h1 := ae_iff.mp hfalse
    simpa [Measure.restrict_apply MeasurableSet.univ] using h1
  rw [Real.volume_Ioo] at hzero
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (d - c) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)
  exact hpos.ne' hzero

/-- If `(f₀, g)` satisfies `HasWeakTimeDeriv f₀ g` on `(0, T) × 𝕋^d` (`MemLp` for `1 ≤ p ≤ ∞`)
and `f₀` agrees a.e. on the cylinder with a function `f` that is continuous on `[a, T] × 𝕋^d`
(`0 ≤ a < T`), then `terminalTraceFun T f₀ g` agrees `torusMeasure d`-a.e. with
`x ↦ f (T, x)`. -/
theorem terminalTraceFun_ae_eq_of_continuousOn {d : ℕ} {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a)
    (haT : a < T) {p : ℝ≥0∞} [Fact (1 ≤ p)] {f₀ g f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf₀ : MemLp f₀ p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T))
    (hfg : HasWeakTimeDeriv (d := d) (T := T) f₀ g)
    (hf_ae : f₀ =ᵐ[cylinderMeasure d T] f)
    (hf_cont : ContinuousOn f (Icc a T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) :
    terminalTraceFun T f₀ g =ᵐ[torusMeasure d] fun x => f (T, x) := by
  let K : Set (ℝ × UnitAddTorus (Fin d)) := Icc a T ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf_cont
  have h_slice_memLp : ∀ s ∈ Icc a T, MemLp (fun x => f (s, x)) p (torusMeasure d) := by
    intro s hs
    have hsc : Continuous (fun x => f (s, x)) :=
      hf_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hs, mem_univ _⟩
    exact (memLp_top_of_bound hsc.aestronglyMeasurable M
      (Eventually.of_forall fun x => hM (s, x) ⟨hs, mem_univ _⟩)).mono_exponent le_top
  let F : ℝ → SpatialLp d p := fun s =>
    if hs : s ∈ Icc a T then (h_slice_memLp s hs).toLp (fun x => f (s, x)) else 0
  have hF_cont : ContinuousOn F (Icc a T) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hf_cont) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
    have hFt : F t = (h_slice_memLp t ht).toLp (fun x => f (t, x)) := dite_eq_left ht
    have hFs : F s = (h_slice_memLp s hs).toLp (fun x => f (s, x)) := dite_eq_left hs
    rw [hFt, hFs, dist_eq_norm, Lp.norm_def]
    have h_ae_diff : (⇑((h_slice_memLp t ht).toLp (fun x => f (t, x)) -
        (h_slice_memLp s hs).toLp (fun x => f (s, x))) : UnitAddTorus (Fin d) → ℝ)
        =ᵐ[torusMeasure d] fun x => f (t, x) - f (s, x) :=
      (Lp.coeFn_sub _ _).trans ((h_slice_memLp t ht).coeFn_toLp.sub (h_slice_memLp s hs).coeFn_toLp)
    have h_meas : AEStronglyMeasurable (fun x => f (t, x) - f (s, x)) (torusMeasure d) :=
      ((h_slice_memLp t ht).aestronglyMeasurable.sub (h_slice_memLp s hs).aestronglyMeasurable)
    have h_enorm : eLpNorm (fun x => f (t, x) - f (s, x)) p (torusMeasure d) ≤
        ENNReal.ofReal (ε / 2) := by
      have h_bd : ∀ᵐ x ∂torusMeasure d, ‖f (t, x) - f (s, x)‖ₑ ≤ ENNReal.ofReal (ε / 2) := by
        refine Eventually.of_forall fun x => ?_
        have hd : dist (t, x) (s, x) < δ := by simpa [Prod.dist_eq] using hdist
        have hfx := (hδ (t, x) ⟨ht, mem_univ _⟩ (s, x) ⟨hs, mem_univ _⟩ hd).le
        rw [← ofReal_norm, ← dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal hfx
      exact (eLpNorm_le_of_ae_enorm_bound (p := p) h_meas h_bd).trans_eq
        (by simp [MeasureTheory.measure_univ])
    rw [eLpNorm_congr_ae h_ae_diff]
    calc
      (eLpNorm (fun x => f (t, x) - f (s, x)) p (torusMeasure d)).toReal
          ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enorm
      _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
      _ < ε := half_lt_self hε
  let U := canonicalTimeRep hT.le hf₀ hg
  have hU_cont : ContinuousOn U (Icc a T) :=
    (continuousOn_canonicalTimeRep hT.le hf₀ hg).mono fun s hs => ⟨ha.trans hs.1, hs.2⟩
  have hU_rep : IsTimeRepresentative (hf₀.toLp f₀) U :=
    HasWeakTimeDeriv.isTimeRepresentative_canonicalTimeRep hT hf₀ hg hfg
  have h_ae_slice : ∀ᵐ t ∂volume.restrict (Ioo a T), U t = F t := by
    have h_mono : volume.restrict (Ioo a T) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono (Ioo_subset_Ioo_left ha) le_rfl
    have h_coe : (⇑(hf₀.toLp f₀) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T] f :=
      hf₀.coeFn_toLp.trans hf_ae
    have h2 : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (fun x => (hf₀.toLp f₀) (t, x)) =ᵐ[torusMeasure d] fun x => f (t, x) :=
      Measure.ae_ae_of_ae_prod h_coe
    have h1' : ∀ᵐ t ∂volume.restrict (Ioo a T),
        (fun x => (U t) x) =ᵐ[torusMeasure d] fun x => (hf₀.toLp f₀) (t, x) :=
      ae_mono h_mono hU_rep.2
    have h2' : ∀ᵐ t ∂volume.restrict (Ioo a T),
        (fun x => (hf₀.toLp f₀) (t, x)) =ᵐ[torusMeasure d] fun x => f (t, x) :=
      ae_mono h_mono h2
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h1', h2'] with t ht ht1 ht2
    apply Lp.ext
    have hFt : (⇑(F t) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] fun x => f (t, x) := by
      have ht_mem : t ∈ Icc a T := Ioo_subset_Icc_self ht
      have hFt_eq : F t = (h_slice_memLp t ht_mem).toLp (fun x => f (t, x)) :=
        dite_eq_left ht_mem
      rw [hFt_eq]
      exact (h_slice_memLp t ht_mem).coeFn_toLp
    exact (ht1.trans ht2).trans hFt.symm
  have hseq : ∀ n : ℕ, ∃ t ∈ Ioo (max a (T - 1 / ((n : ℝ) + 1))) T, U t = F t := by
    intro n
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h_low : max a (T - 1 / ((n : ℝ) + 1)) < T := max_lt haT (by linarith)
    have h_sub : Ioo (max a (T - 1 / ((n : ℝ) + 1))) T ⊆ Ioo a T :=
      Ioo_subset_Ioo_left (le_max_left _ _)
    have h_ae_n : ∀ᵐ t ∂volume.restrict (Ioo (max a (T - 1 / ((n : ℝ) + 1))) T), U t = F t :=
      ae_mono (Measure.restrict_mono h_sub le_rfl) h_ae_slice
    exact exists_mem_Ioo_of_ae h_low h_ae_n
  choose seq hseq_mem hseq_eq using hseq
  have h_tendsto : Tendsto seq atTop (𝓝[Icc a T] T) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n =>
      ⟨(le_max_left a _).trans (hseq_mem n).1.le, (hseq_mem n).2.le⟩⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hseq_mem n).2), neg_sub]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have h2 : T - 1 / ((n : ℝ) + 1) < seq n := lt_of_le_of_lt (le_max_right _ _) (hseq_mem n).1
    linarith
  have hT_mem : T ∈ Icc a T := right_mem_Icc.mpr haT.le
  have hU_lim : Tendsto (fun n => U (seq n)) atTop (𝓝 (U T)) :=
    (hU_cont T hT_mem).tendsto.comp h_tendsto
  have hF_lim : Tendsto (fun n => F (seq n)) atTop (𝓝 (F T)) :=
    (hF_cont T hT_mem).tendsto.comp h_tendsto
  have hU_eq_F : U T = F T :=
    tendsto_nhds_unique (by simpa only [hseq_eq] using hU_lim) hF_lim
  have hU_term : U T = (memLp_terminalTraceFun hT.le hf₀ hg).toLp (terminalTraceFun T f₀ g) :=
    canonicalTimeRep_terminal hT.le hf₀ hg
  have hF_term : F T = (h_slice_memLp T hT_mem).toLp (fun x => f (T, x)) :=
    dite_eq_left hT_mem
  rw [hU_term, hF_term] at hU_eq_F
  have h_res := (memLp_terminalTraceFun hT.le hf₀ hg).coeFn_toLp.symm.trans
    ((Lp.ext_iff.mp hU_eq_F).trans (h_slice_memLp T hT_mem).coeFn_toLp)
  exact h_res

/-- For `u : SobolevGraph d T p` (`0 < T`, `1 ≤ p ≤ ∞`), if `u.1 none` agrees a.e. on `(0, T) × 𝕋^d`
with a function `f` continuous on `[a, T] × 𝕋^d` (`0 ≤ a < T`), then `terminalSlice u` agrees
`torusMeasure d`-a.e. with `x ↦ f (T, x)`. -/
theorem terminalSlice_ae_eq_of_continuousOn {d : ℕ} {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a)
    (haT : a < T) {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf_ae : (u.1 none : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T] f)
    (hf_cont : ContinuousOn f (Icc a T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) :
    (terminalSlice u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] fun x => f (T, x) := by
  have h1 : (terminalSlice u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      terminalTraceFun T (u.1 none) (u.1 (some none)) := by
    rw [← terminalTrace_apply_eq_terminalSlice hT u]
    exact terminalTrace_ae_eq hT u
  have h2 := terminalTraceFun_ae_eq_of_continuousOn hT ha haT (Lp.memLp (u.1 none))
    (Lp.memLp (u.1 (some none))) (SobolevGraph.hasWeakTimeDeriv u) hf_ae hf_cont
  exact h1.trans h2

/-- Specialization of `terminalSlice_ae_eq_of_continuousOn` to functions continuous on the entire
closed cylinder `[0, T] × 𝕋^d`. -/
theorem terminalSlice_ae_eq_of_continuousOn_Icc {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : SobolevGraph d T p) {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf_ae : (u.1 none : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T] f)
    (hf_cont : ContinuousOn f (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) :
    (terminalSlice u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] fun x => f (T, x) :=
  terminalSlice_ae_eq_of_continuousOn hT le_rfl hT u hf_ae hf_cont

/-- For an embedded `C¹` periodic test `c1SobolevGraph hT.le p φ`, `terminalSlice` recovers the
spatial `Lp` class of `x ↦ φ.toCylinder (T, x)`. -/
theorem terminalSlice_c1 {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : C1PeriodicTest d) :
    terminalSlice (c1SobolevGraph hT.le p φ) =
      ((φ.slice_memLp_top T).mono_exponent le_top).toLp (fun x => φ.toCylinder (T, x)) := by
  rw [← terminalTrace_apply_eq_terminalSlice hT]
  exact sliceTrace_c1 hT p (right_mem_Icc.mpr hT.le) φ

/-! ### Integration by parts in time with both endpoint traces -/

/-- Integration by parts in time for a cylinder Sobolev class `u : SobolevGraph d T p` against any
`C¹` periodic test `φ`, retaining both endpoint traces `terminalSlice u` and `initialSlice u`:
`∫∫ u ∂ₜφ + ∫∫ (∂ₜu) φ = ∫ (terminalSlice u) φ(T) - ∫ (initialSlice u) φ(0)`. -/
theorem cylinder_time_integration_by_parts_c1 {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : SobolevGraph d T p) (φ : C1PeriodicTest d) :
    (∫ z, u.1 none z * φ.timeDeriv z ∂cylinderMeasure d T) +
      (∫ z, u.1 (some none) z * φ.toCylinder z ∂cylinderMeasure d T) =
      (∫ x, terminalSlice u x * φ.toCylinder (T, x) ∂torusMeasure d) -
        ∫ x, initialSlice u x * φ.toCylinder (0, x) ∂torusMeasure d := by
  have h_bd := HasWeakTimeDeriv.integral_add_timeDeriv_eq_boundary hT
    (SobolevGraph.hasWeakTimeDeriv u) φ
  have hT_eq : (∫ x, canonicalRep T (u.1 none) (u.1 (some none)) (T, x) *
      φ.toCylinder (T, x) ∂torusMeasure d) =
      ∫ x, terminalSlice u x * φ.toCylinder (T, x) ∂torusMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [sliceTrace_ae_eq hT (right_mem_Icc.mpr hT.le) u] with x hx
    rw [← terminalTrace_apply_eq_terminalSlice hT u, hx]
  have h0_eq : (∫ x, canonicalRep T (u.1 none) (u.1 (some none)) (0, x) *
      φ.toCylinder (0, x) ∂torusMeasure d) =
      ∫ x, initialSlice u x * φ.toCylinder (0, x) ∂torusMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [sliceTrace_ae_eq hT (left_mem_Icc.mpr hT.le) u] with x hx
    rw [← initialTrace_apply_eq_initialSlice hT u, hx]
  rw [hT_eq, h0_eq] at h_bd
  linarith

/-- Integration by parts in time for a pair of cylinder Sobolev classes with Hölder-conjugate
exponents `[ENNReal.HolderTriple p q 1]`, retaining both endpoint traces `terminalSlice` and
`initialSlice`:
`∫∫ u ∂ₜv + ∫∫ (∂ₜu) v = ∫ u(T) v(T) - ∫ u(0) v(0)`. -/
theorem cylinder_time_integration_by_parts_sobolev {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 1]
    (u : SobolevGraph d T p) (v : SobolevGraph d T q) :
    (∫ z, u.1 none z * v.1 (some none) z ∂cylinderMeasure d T) +
      (∫ z, u.1 (some none) z * v.1 none z ∂cylinderMeasure d T) =
      (∫ x, terminalSlice u x * terminalSlice v x ∂torusMeasure d) -
        ∫ x, initialSlice u x * initialSlice v x ∂torusMeasure d := by
  simpa only [terminalTrace_apply_eq_terminalSlice hT, initialTrace_apply_eq_initialSlice hT] using
    sobolev_time_green hT u v

end

end AnalysisBase.Sobolev.CylinderTerminalTrace
