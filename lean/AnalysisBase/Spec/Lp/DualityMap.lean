/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Lp.DualityPower

/-!
# Specification: the real `Lᵖ` duality map

Definitions only, with the one lemma the definition needs in order to elaborate. This file is part
of the trusted specification layer.

## Main definitions

* `AnalysisBase.Lp.dualityMap`: for `p > 1`, the functional `g ↦ ∫ |f|^(p-2) f g` on `Lᵖ`, formed
  with Mathlib's continuous Hölder pairing.
* `AnalysisBase.Lp.memLp_dualityPower`: `|f|^(p-2) f` is in the conjugate space `Lᵠ`, which the
  pairing needs.

Both moved unchanged from `AnalysisBase.Lp.DualityMap`, which imports this file.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology
open AnalysisBase.Monotone

namespace AnalysisBase.Lp

/-- The pointwise duality power of an Lp function belongs to the conjugate Lq space. -/
theorem memLp_dualityPower {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) (f : Lp ℝ (ENNReal.ofReal p) μ) :
    MemLp (fun x => |f x| ^ (p - 2) * f x) (ENNReal.ofReal (Real.conjExponent p)) μ := by
  have hpq := Real.HolderConjugate.conjExponent hp
  apply memLp_nemytskii (H := fun (_ : α) (v : ℝ) => |v| ^ (p - 2) * v)
    (fun _ => aestronglyMeasurable_const)
    (Filter.Eventually.of_forall fun _ => continuous_rpow_sub_two_mul hp)
    hp.le hpq.symm.lt.le (a := fun _ => 0) (C := 1) (by simp)
    ?_ (Lp.memLp f)
  exact Filter.Eventually.of_forall fun x v => by
    simp [abs_rpow_sub_two_mul hp, Real.norm_eq_abs, hpq.div_conj_eq_sub_one]

/-- The real Lp duality map, formed using the continuous Hölder pairing. -/
def dualityMap {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f : Lp ℝ (ENNReal.ofReal p) μ) : StrongDual ℝ (Lp ℝ (ENNReal.ofReal p) μ) := by
  let q := Real.conjExponent p
  have hpq := Real.HolderConjugate.conjExponent hp
  letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  letI : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
    hpq.symm.ennrealOfReal
  exact (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.ofReal q) (ENNReal.ofReal p)
    ((memLp_dualityPower hp f).toLp (fun x => |f x| ^ (p - 2) * f x))

end AnalysisBase.Lp
