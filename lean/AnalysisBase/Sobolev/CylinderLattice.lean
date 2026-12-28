/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CylinderTraceTheorem
import AnalysisBase.Sobolev.CylinderNegativePart

/-!
# Truncation and lattice closure for weak derivatives on the space-time cylinder

This module proves Stampacchia's truncation and lattice formulas on the space-time cylinder
`(0, T) × 𝕋^d` following Evans & Gariepy (`evansgariepy2015`, Section 4.2.2, Theorem 4.4) and
Brezis (`brezisFunctionalAnalysisSobolev2010`, Section 8.2, Corollary 8.11 and Section 9.1,
Proposition 9.5): `cylinder_time_positive_part`, `cylinder_space_positive_part`,
`cylinder_weak_derivative_zero_on_zero_set`, `cylinder_sobolev_max`, and `negative_part_sobolev`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderRepresentative AnalysisBase.Sobolev.CylinderTraceTheorem

namespace AnalysisBase.Sobolev

noncomputable section

private theorem memLp_bounded_mul_cyl {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    {a : ℝ × UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (ha : AEStronglyMeasurable a (cylinderMeasure d T))
    (hC : ∀ᵐ z ∂cylinderMeasure d T, ‖a z‖ ≤ C)
    (g : CylinderLp d T p) : MemLp (fun z => a z * g z) p (cylinderMeasure d T) := by
  apply ((Lp.memLp g).const_mul C).mono (ha.mul (Lp.aestronglyMeasurable g))
  filter_upwards [hC] with z hz; simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hz.trans (le_abs_self C)) (abs_nonneg _)

private lemma aestronglyMeasurable_positiveMask {d : ℕ} {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : AEStronglyMeasurable f (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun z => if 0 < f z then (1 : ℝ) else 0) (cylinderMeasure d T) := by
  have hm : Measurable (fun z => if 0 < hf.mk f z then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_lt measurable_const hf.measurable_mk) measurable_const
  exact hm.aestronglyMeasurable.congr (hf.ae_eq_mk.mono fun z hz => by simp [hz])

private lemma hasWeakTimeDeriv_neg {d : ℕ} {T : ℝ} {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakTimeDeriv (d := d) (T := T) f g) :
    HasWeakTimeDeriv (d := d) (T := T) (fun z => -f z) (fun z => -g z) :=
  ⟨h.1.neg, h.2.1.neg, fun φ hφ => by simp_rw [neg_mul, integral_neg, h.2.2 φ hφ]⟩
private lemma hasWeakTimeDeriv_add {d : ℕ} {T : ℝ} {f₁ g₁ f₂ g₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h₁ : HasWeakTimeDeriv (d := d) (T := T) f₁ g₁)
    (h₂ : HasWeakTimeDeriv (d := d) (T := T) f₂ g₂) :
    HasWeakTimeDeriv (d := d) (T := T) (fun z => f₁ z + f₂ z) (fun z => g₁ z + g₂ z) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩; simp_rw [add_mul]
  rw [integral_add (integrable_mul_test h₁.2.1 (φ.toCylinder_memLp_top T))
      (integrable_mul_test h₂.2.1 (φ.toCylinder_memLp_top T)),
    integral_add (integrable_mul_test h₁.1 (φ.timeDeriv_memLp_top T))
      (integrable_mul_test h₂.1 (φ.timeDeriv_memLp_top T)), h₁.2.2 φ hφ, h₂.2.2 φ hφ]; ring
private lemma hasWeakTimeDeriv_sub {d : ℕ} {T : ℝ} {f₁ g₁ f₂ g₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h₁ : HasWeakTimeDeriv (d := d) (T := T) f₁ g₁)
    (h₂ : HasWeakTimeDeriv (d := d) (T := T) f₂ g₂) :
    HasWeakTimeDeriv (d := d) (T := T) (fun z => f₁ z - f₂ z) (fun z => g₁ z - g₂ z) := by
  simpa only [sub_eq_add_neg] using hasWeakTimeDeriv_add h₁ (hasWeakTimeDeriv_neg h₂)
private lemma hasWeakSpaceDeriv_neg {d : ℕ} {T : ℝ} {i : Fin d}
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ} (h : HasWeakSpaceDeriv (d := d) (T := T) i f g) :
    HasWeakSpaceDeriv (d := d) (T := T) i (fun z => -f z) (fun z => -g z) :=
  ⟨h.1.neg, h.2.1.neg, fun φ => by simp_rw [neg_mul, integral_neg, h.2.2 φ]⟩
private lemma hasWeakSpaceDeriv_add {d : ℕ} {T : ℝ} {i : Fin d}
    {f₁ g₁ f₂ g₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h₁ : HasWeakSpaceDeriv (d := d) (T := T) i f₁ g₁)
    (h₂ : HasWeakSpaceDeriv (d := d) (T := T) i f₂ g₂) :
    HasWeakSpaceDeriv (d := d) (T := T) i (fun z => f₁ z + f₂ z) (fun z => g₁ z + g₂ z) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ => ?_⟩; simp_rw [add_mul]
  rw [integral_add (integrable_mul_test h₁.2.1 (φ.toCylinder_memLp_top T))
      (integrable_mul_test h₂.2.1 (φ.toCylinder_memLp_top T)),
    integral_add (integrable_mul_test h₁.1 (φ.spaceDeriv_memLp_top T i))
      (integrable_mul_test h₂.1 (φ.spaceDeriv_memLp_top T i)), h₁.2.2 φ, h₂.2.2 φ]; ring
private lemma hasWeakSpaceDeriv_sub {d : ℕ} {T : ℝ} {i : Fin d}
    {f₁ g₁ f₂ g₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h₁ : HasWeakSpaceDeriv (d := d) (T := T) i f₁ g₁)
    (h₂ : HasWeakSpaceDeriv (d := d) (T := T) i f₂ g₂) :
    HasWeakSpaceDeriv (d := d) (T := T) i (fun z => f₁ z - f₂ z) (fun z => g₁ z - g₂ z) := by
  simpa only [sub_eq_add_neg] using hasWeakSpaceDeriv_add h₁ (hasWeakSpaceDeriv_neg h₂)


/-- Positive part weak time derivative on `(0, T) × 𝕋^d`, from the negative-part rule applied to
`-f`, since `f⁺ = (-f)⁻`. -/
theorem hasWeakTimeDeriv_posPart {d : ℕ} {T : ℝ} {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : HasWeakTimeDeriv (d := d) (T := T) f g) :
    HasWeakTimeDeriv (d := d) (T := T)
      (fun z => max (f z) 0) (fun z => if 0 < f z then g z else 0) :=
  (hasWeakTimeDeriv_congr (Eventually.of_forall fun z => by simp)
    (Eventually.of_forall fun z => by by_cases hz : 0 < f z <;> simp [hz])).mp
    (CylinderNegativePart.hasWeakTimeDeriv_negPart (hasWeakTimeDeriv_neg hfg))

/-- Positive part weak spatial derivative on `(0, T) × 𝕋^d`, from the negative-part rule applied
to `-f`, since `f⁺ = (-f)⁻`. -/
theorem hasWeakSpaceDeriv_posPart {d : ℕ} {T : ℝ} (i : Fin d) {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : HasWeakSpaceDeriv (d := d) (T := T) i f g) :
    HasWeakSpaceDeriv (d := d) (T := T) i
      (fun z => max (f z) 0) (fun z => if 0 < f z then g z else 0) :=
  (hasWeakSpaceDeriv_congr (Eventually.of_forall fun z => by simp)
    (Eventually.of_forall fun z => by by_cases hz : 0 < f z <;> simp [hz])).mp
    (CylinderNegativePart.hasWeakSpaceDeriv_negPart (hasWeakSpaceDeriv_neg hfg))


/-- **Stampacchia's theorem for weak time derivatives on `(0, T) × 𝕋^d`**
(Evans & Gariepy `evansgariepy2015`, Section 4.2.2, Theorem 4.4(iii); Brezis
`brezisFunctionalAnalysisSobolev2010`, Section 8.2, Corollary 8.11). -/
theorem cylinder_time_positive_part {d : ℕ} {T : ℝ} {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : Cylinder.HasWeakTimeDeriv (d := d) (T := T) f g) :
    Cylinder.HasWeakTimeDeriv (d := d) (T := T)
      (fun z => max (f z) 0) (fun z => if 0 < f z then g z else 0) ∧
    Cylinder.HasWeakTimeDeriv (d := d) (T := T)
      (fun z => max (-f z) 0) (fun z => if f z < 0 then -g z else 0) ∧
    Cylinder.HasWeakTimeDeriv (d := d) (T := T) (fun z => |f z|)
      (fun z => if 0 < f z then g z else if f z < 0 then -g z else 0) := by
  have hpos := hasWeakTimeDeriv_posPart hfg
  have hneg : HasWeakTimeDeriv (d := d) (T := T)
      (fun z => max (-f z) 0) (fun z => if f z < 0 then -g z else 0) :=
    (hasWeakTimeDeriv_congr EventuallyEq.rfl (Eventually.of_forall fun z => by simp)).mp
      (hasWeakTimeDeriv_posPart (hasWeakTimeDeriv_neg hfg))
  refine ⟨hpos, hneg, (hasWeakTimeDeriv_congr ?_ ?_).mp (hasWeakTimeDeriv_add hpos hneg)⟩
  · refine Eventually.of_forall fun z => ?_; dsimp only; by_cases hz : 0 ≤ f z
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), add_zero, abs_of_nonneg hz]
    · have hz' := le_of_not_ge hz
      rw [max_eq_right hz', max_eq_left (neg_nonneg.mpr hz'), zero_add, abs_of_nonpos hz']
  · refine Eventually.of_forall fun z => ?_; dsimp only; by_cases hz : 0 < f z
    · simp [hz, not_lt_of_ge hz.le]
    · simp [hz]
/-- **Stampacchia's theorem for weak spatial derivatives on `(0, T) × 𝕋^d`**
(Evans & Gariepy `evansgariepy2015`, Section 4.2.2, Theorem 4.4(iii); Brezis
`brezisFunctionalAnalysisSobolev2010`, Section 9.1, Proposition 9.5). -/
theorem cylinder_space_positive_part {d : ℕ} {T : ℝ} (i : Fin d)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : Cylinder.HasWeakSpaceDeriv (d := d) (T := T) i f g) :
    Cylinder.HasWeakSpaceDeriv (d := d) (T := T) i
      (fun z => max (f z) 0) (fun z => if 0 < f z then g z else 0) ∧
    Cylinder.HasWeakSpaceDeriv (d := d) (T := T) i
      (fun z => max (-f z) 0) (fun z => if f z < 0 then -g z else 0) ∧
    Cylinder.HasWeakSpaceDeriv (d := d) (T := T) i (fun z => |f z|)
      (fun z => if 0 < f z then g z else if f z < 0 then -g z else 0) := by
  have hpos := hasWeakSpaceDeriv_posPart i hfg
  have hneg : HasWeakSpaceDeriv (d := d) (T := T) i
      (fun z => max (-f z) 0) (fun z => if f z < 0 then -g z else 0) :=
    (hasWeakSpaceDeriv_congr EventuallyEq.rfl (Eventually.of_forall fun z => by simp)).mp
      (hasWeakSpaceDeriv_posPart i (hasWeakSpaceDeriv_neg hfg))
  refine ⟨hpos, hneg, (hasWeakSpaceDeriv_congr ?_ ?_).mp (hasWeakSpaceDeriv_add hpos hneg)⟩
  · refine Eventually.of_forall fun z => ?_; dsimp only; by_cases hz : 0 ≤ f z
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), add_zero, abs_of_nonneg hz]
    · have hz' := le_of_not_ge hz
      rw [max_eq_right hz', max_eq_left (neg_nonneg.mpr hz'), zero_add, abs_of_nonpos hz']
  · refine Eventually.of_forall fun z => ?_; dsimp only; by_cases hz : 0 < f z
    · simp [hz, not_lt_of_ge hz.le]
    · simp [hz]
/-- **Vanishing of cylinder weak derivatives on the zero level set**
(Evans & Gariepy `evansgariepy2015`, Section 4.2.2, Theorem 4.4(iv)). -/
theorem cylinder_weak_derivative_zero_on_zero_set {d : ℕ} {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} :
    (∀ {g : ℝ × UnitAddTorus (Fin d) → ℝ},
      Cylinder.HasWeakTimeDeriv (d := d) (T := T) f g →
      ∀ᵐ z ∂Cylinder.cylinderMeasure d T, f z = 0 → g z = 0) ∧
    (∀ (i : Fin d) {g : ℝ × UnitAddTorus (Fin d) → ℝ},
      Cylinder.HasWeakSpaceDeriv (d := d) (T := T) i f g →
      ∀ᵐ z ∂Cylinder.cylinderMeasure d T, f z = 0 → g z = 0) := by
  refine ⟨fun {g} hfg => ?_, fun i {g} hfg => ?_⟩
  · obtain ⟨hpos, hneg, -⟩ := cylinder_time_positive_part hfg
    have hdiff : HasWeakTimeDeriv (d := d) (T := T) f
        (fun z => (if 0 < f z then g z else 0) - (if f z < 0 then -g z else 0)) :=
      (hasWeakTimeDeriv_congr
        (Eventually.of_forall fun z => max_zero_sub_max_neg_zero_eq_self (f z))
        EventuallyEq.rfl).mp (hasWeakTimeDeriv_sub hpos hneg)
    filter_upwards [hfg.unique hdiff] with z hz hfz; rw [hz]; simp [hfz]
  · obtain ⟨hpos, hneg, -⟩ := cylinder_space_positive_part i hfg
    have hdiff : HasWeakSpaceDeriv (d := d) (T := T) i f
        (fun z => (if 0 < f z then g z else 0) - (if f z < 0 then -g z else 0)) :=
      (hasWeakSpaceDeriv_congr
        (Eventually.of_forall fun z => max_zero_sub_max_neg_zero_eq_self (f z))
        EventuallyEq.rfl).mp (hasWeakSpaceDeriv_sub hpos hneg)
    filter_upwards [hfg.unique hdiff] with z hz hfz; rw [hz]; simp [hfz]
private lemma memLp_ite_pos {d : ℕ} {T : ℝ} {p : ℝ≥0∞} (u g : CylinderLp d T p) :
    MemLp (fun z => if 0 < u z then g z else 0) p (cylinderMeasure d T) := by
  have h1 : ∀ᵐ z ∂cylinderMeasure d T, ‖if 0 < u z then (1 : ℝ) else 0‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun z => by by_cases hz : 0 < u z <;> simp [hz]
  exact (memLp_bounded_mul_cyl
    (aestronglyMeasurable_positiveMask (Lp.aestronglyMeasurable u)) h1 g).ae_eq
    (Eventually.of_forall fun z => by by_cases hz : 0 < u z <;> simp [hz])
/-- Positive part `u⁺ = max(u, 0)` as an element of `Cylinder.SobolevGraph d T p` (`1 ≤ p ≤ ∞`). -/
def cylinderSobolevPosPart {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Cylinder.SobolevGraph d T p) : Cylinder.SobolevGraph d T p :=
  ⟨fun k => match k with
    | none => ((Lp.memLp (u.1 none)).sup MemLp.zero).toLp (fun z => max (u.1 none z) 0)
    | some dir => (memLp_ite_pos (u.1 none) (u.1 (some dir))).toLp
        (fun z => if 0 < u.1 none z then u.1 (some dir) z else 0),
    by
      rw [mem_weakGraph_iff]
      have hval := MemLp.coeFn_toLp ((Lp.memLp (u.1 none)).sup MemLp.zero)
      refine ⟨(hasWeakTimeDeriv_congr hval
          (MemLp.coeFn_toLp (memLp_ite_pos (u.1 none) (u.1 (some none))))).mpr
          (cylinder_time_positive_part (SobolevGraph.hasWeakTimeDeriv u)).1, fun i => ?_⟩
      exact (hasWeakSpaceDeriv_congr hval
        (MemLp.coeFn_toLp (memLp_ite_pos (u.1 none) (u.1 (some (some i)))))).mpr
        (cylinder_space_positive_part i (SobolevGraph.hasWeakSpaceDeriv u i)).1⟩
private lemma cylinderSobolevPosPart_val_ae {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Cylinder.SobolevGraph d T p) :
    ((cylinderSobolevPosPart u).1 none : ℝ × UnitAddTorus (Fin d) → ℝ)
      =ᵐ[cylinderMeasure d T] fun z => max (u.1 none z) 0 :=
  MemLp.coeFn_toLp ((Lp.memLp (u.1 none)).sup MemLp.zero)
private lemma cylinderSobolevPosPart_deriv_ae {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Cylinder.SobolevGraph d T p) (dir : Option (Fin d)) :
    ((cylinderSobolevPosPart u).1 (some dir) : ℝ × UnitAddTorus (Fin d) → ℝ)
      =ᵐ[cylinderMeasure d T] fun z => if 0 < u.1 none z then u.1 (some dir) z else 0 :=
  MemLp.coeFn_toLp (memLp_ite_pos (u.1 none) (u.1 (some dir)))

/-- **Pointwise maximum in the cylinder Sobolev graph**
(Evans & Gariepy `evansgariepy2015`, Section 4.2.2, Theorem 4.4(i)). -/
theorem cylinder_sobolev_max {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Cylinder.SobolevGraph d T p) :
    ∃ w : Cylinder.SobolevGraph d T p,
      ((w.1 none : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[Cylinder.cylinderMeasure d T]
        fun z => max (u.1 none z) (v.1 none z)) ∧
      ∀ dir : Option (Fin d),
        (w.1 (some dir) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[Cylinder.cylinderMeasure d T]
          fun z => if v.1 none z ≤ u.1 none z then u.1 (some dir) z else v.1 (some dir) z := by
  let diff := v - u; let posDiff := cylinderSobolevPosPart diff
  refine ⟨u + posDiff, ?_, fun dir => ?_⟩
  · filter_upwards [Lp.coeFn_add (u.1 none) (posDiff.1 none),
      cylinderSobolevPosPart_val_ae diff, Lp.coeFn_sub (v.1 none) (u.1 none)] with z hadd hpos hsub
    change (u.1 none + posDiff.1 none) z = _; rw [hadd, Pi.add_apply, hpos]
    change u.1 none z + max ((v.1 none - u.1 none) z) 0 = _; rw [hsub, Pi.sub_apply]
    by_cases h : v.1 none z ≤ u.1 none z
    · rw [max_eq_right (sub_nonpos.mpr h), add_zero, max_eq_left h]
    · have h' := le_of_not_ge h
      rw [max_eq_left (sub_nonneg.mpr h'), max_eq_right h']; ring
  · filter_upwards [Lp.coeFn_add (u.1 (some dir)) (posDiff.1 (some dir)),
      cylinderSobolevPosPart_deriv_ae diff dir, Lp.coeFn_sub (v.1 none) (u.1 none),
      Lp.coeFn_sub (v.1 (some dir)) (u.1 (some dir))] with z hadd hpos hsub_val hsub_der
    change (u.1 (some dir) + posDiff.1 (some dir)) z = _; rw [hadd, Pi.add_apply, hpos]
    change u.1 (some dir) z +
      (if 0 < (v.1 none - u.1 none) z then (v.1 (some dir) - u.1 (some dir)) z else 0) = _
    rw [hsub_val, hsub_der, Pi.sub_apply, Pi.sub_apply]
    by_cases h : v.1 none z ≤ u.1 none z
    · simp [h, not_lt.mpr (sub_nonpos.mpr h)]
    · simp [h, sub_pos.mpr (lt_of_not_ge h)]

private lemma eqOn_Icc_of_continuousOn_ae_eq {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hae : f =ᵐ[volume.restrict (Ioo 0 T)] g) : EqOn f g (Icc 0 T) :=
  (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hf.mono Ioo_subset_Icc_self)
    (hg.mono Ioo_subset_Icc_self)).of_subset_closure hf hg Ioo_subset_Icc_self
    (closure_Ioo hT.ne ▸ subset_rfl)
private lemma ae_continuousOn_canonicalRep {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : Integrable g (cylinderMeasure d T)) :
    ∀ᵐ x ∂torusMeasure d, ContinuousOn (fun t => canonicalRep T f g (t, x)) (Icc 0 T) := by
  filter_upwards [ae_intervalIntegrable_of_integrable hT hg] with x ⟨_, hgx_iv⟩
  have hP_ac : AbsolutelyContinuousOnInterval
      (fun t => scalarTerminalPrimitive T g (t, x)) 0 T := by
    have hsymm := (hgx_iv.symm).absolutelyContinuousOnInterval_intervalIntegral
      (a := T) left_mem_uIcc
    exact hsymm.symm.congr fun t _ => (scalarTerminalPrimitive_eq_integral_symm T g t x).symm
  have hc_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ => terminalTraceFun T f g x) 0 T :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have h_ac : AbsolutelyContinuousOnInterval (fun t => canonicalRep T f g (t, x)) 0 T :=
    hc_ac.add hP_ac
  simpa [uIcc_of_le hT] using h_ac.continuousOn

/-- If `v : Cylinder.SobolevGraph d T p` has value `v.1 none =ᵐ Φ ∘ u.1 none` for a continuous
function `Φ : ℝ → ℝ`, then at every time `s ∈ Icc 0 T` (`0 < T`), `sliceTrace hT p hs v` agrees
almost everywhere on `𝕋^d` with `x ↦ Φ (sliceTrace hT p hs u x)`. -/
theorem sliceTrace_comp_continuous {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u v : Cylinder.SobolevGraph d T p} {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (hval : (v.1 none : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => Φ (u.1 none z)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (sliceTrace hT p hs v : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun x => Φ (sliceTrace hT p hs u x) := by
  let U := canonicalRep T (u.1 none) (u.1 (some none))
  let V := canonicalRep T (v.1 none) (v.1 (some none))
  have hU_ae := HasWeakTimeDeriv.ae_eq_canonicalRep hT (SobolevGraph.hasWeakTimeDeriv u)
  have hV_ae := HasWeakTimeDeriv.ae_eq_canonicalRep hT (SobolevGraph.hasWeakTimeDeriv v)
  have hVU_ae : V =ᵐ[cylinderMeasure d T] fun z => Φ (U z) := by
    filter_upwards [hV_ae, hval, hU_ae] with z hV hvu hU; dsimp only [U, V]; rw [← hV, hvu, hU]
  have hVU_swap : ∀ᵐ x ∂torusMeasure d,
      (fun t => V (t, x)) =ᵐ[volume.restrict (Ioo 0 T)] fun t => Φ (U (t, x)) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hVU_ae)
  have hU_cont := ae_continuousOn_canonicalRep hT.le (f := u.1 none)
    ((Lp.memLp (u.1 (some none))).integrable (Fact.out : 1 ≤ p))
  have hV_cont := ae_continuousOn_canonicalRep hT.le (f := v.1 none)
    ((Lp.memLp (v.1 (some none))).integrable (Fact.out : 1 ≤ p))
  filter_upwards [sliceTrace_ae_eq hT hs v, sliceTrace_ae_eq hT hs u,
    hVU_swap, hU_cont, hV_cont] with x hv_s hu_s hVU_x hUc hVc
  rw [hv_s, hu_s]; exact eqOn_Icc_of_continuousOn_ae_eq hT hVc (hΦ.comp_continuousOn hUc) hVU_x hs
/-- Negative-part truncation in `Cylinder.SobolevGraph d T p` together with slice-trace
compatibility at every `s ∈ Icc 0 T` (`0 < T`). -/
theorem negative_part_sobolev {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : Cylinder.SobolevGraph d T p) :
    ∃ v : Cylinder.SobolevGraph d T p,
      ((v.1 none : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[Cylinder.cylinderMeasure d T]
        fun z => max (-(u.1 none z)) 0) ∧
      ((v.1 (some none) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[Cylinder.cylinderMeasure d T]
        fun z => if u.1 none z < 0 then -(u.1 (some none) z) else 0) ∧
      (∀ i : Fin d, (v.1 (some (some i)) : ℝ × UnitAddTorus (Fin d) → ℝ)
        =ᵐ[Cylinder.cylinderMeasure d T]
          fun z => if u.1 none z < 0 then -(u.1 (some (some i)) z) else 0) ∧
      (∀ (s : ℝ) (hs : s ∈ Icc 0 T),
        (sliceTrace hT p hs v : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
          fun x => max (-(sliceTrace hT p hs u x)) 0) := by
  let v := cylinderSobolevPosPart (-u)
  have hval : (v.1 none : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => max (-(u.1 none z)) 0 := by
    filter_upwards [cylinderSobolevPosPart_val_ae (-u), Lp.coeFn_neg (u.1 none)] with z hv hneg
    rw [hv]; change max ((-u.1 none) z) 0 = _; rw [hneg, Pi.neg_apply]
  have hder (dir : Option (Fin d)) :
      (v.1 (some dir) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
        fun z => if u.1 none z < 0 then -(u.1 (some dir) z) else 0 := by
    filter_upwards [cylinderSobolevPosPart_deriv_ae (-u) dir,
      Lp.coeFn_neg (u.1 none), Lp.coeFn_neg (u.1 (some dir))] with z hv hneg_val hneg_der
    rw [hv]; change (if 0 < (-u.1 none) z then (-u.1 (some dir)) z else 0) = _
    rw [hneg_val, hneg_der, Pi.neg_apply, Pi.neg_apply]; simp
  refine ⟨v, hval, hder none, fun i => hder (some i),
    fun s hs => sliceTrace_comp_continuous hT (continuous_neg.max continuous_const) hval hs⟩
end
end AnalysisBase.Sobolev
