/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.CaratheodoryVersion
import Papers.GomesUcer2026.Spec.Definitions

/-!
# Lebesgue measurability of the Hamiltonian

The challenge's `ProblemSetting` asks that each section `z ↦ H z p m`, `m ≥ 0`, be almost-everywhere
measurable on the cylinder, and that `H z` be continuous on `{m ≥ 0}` for almost every `z`: `H` is
a Carathéodory function, as in Problem 1 of the paper. This file gives the two facts that connect
this hypothesis with joint measurability.

* `exists_measurable_version_H`: under `ProblemSetting`, `H` agrees with a jointly Borel function
  at every `(p, m)` with `m ≥ 0`, for almost every `z`. The proofs use joint measurability only
  through almost-everywhere statements, so this version is all they need (`BridgeData.lean`,
  `BridgeConvHJ.lean`).
* `aemeasurable_H_of_aemeasurable_prod`: a Hamiltonian that is measurable for the completed
  product of Lebesgue measures on `Q × ℝ^d × [0,∞)`, and continuous in `(p, m)` for almost every
  `z`, satisfies the section hypothesis. So the hypothesis covers both readings of the paper's
  "measurable": jointly Lebesgue measurable, and Carathéodory.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

namespace Papers.GomesUcer2026

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
  TimeDependentMFGChallenge.Hamiltonian

variable {d : ℕ}

/-- Under `ProblemSetting`, the Hamiltonian has a jointly Borel version on
`SpaceTime d × (Point d × [0,∞))`, equal to it at every `(p, m)` for almost every `z`. -/
theorem exists_measurable_version_H {T : ℝ} {H : SpaceTime d → Point d → ℝ → ℝ}
    {DpH : SpaceTime d → Point d → ℝ → Point d} {m₀ uT : Field d}
    (hset : ProblemSetting T H DpH m₀ uT) :
    ∃ g : SpaceTime d → Point d × {m : ℝ // 0 ≤ m} → ℝ, Measurable (Function.uncurry g) ∧
      ∀ᵐ z ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ) (hm : 0 ≤ m), g z (p, ⟨m, hm⟩) = H z p m := by
  obtain ⟨g, hg, hae⟩ := AnalysisBase.Lp.exists_measurable_ae_eq_of_caratheodory
    (μ := cylMeasure T d) (f := fun z (s : Point d × {m : ℝ // 0 ≤ m}) => H z s.1 s.2)
    (fun s => hset.aemeasurable_H s.1 s.2 s.2.2) (by
      filter_upwards [hset.continuous_H_pm] with z hz
      exact hz.comp_continuous
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) fun s => s.2.2)
  refine ⟨g, hg, ?_⟩
  filter_upwards [hae] with z hz p m hm
  rw [hz]

/-- Both readings of the paper's "measurable" give the section hypothesis of `ProblemSetting`:
if `(z, p, m) ↦ H z p m` is almost-everywhere measurable for the product of Lebesgue measure on
the cylinder and Lebesgue measure on `ℝ^d × [0,∞)`, which is measurability for the completed
product measure, and `H z` is continuous on `{m ≥ 0}` for almost every `z`, then every section
`z ↦ H z p m` with `m ≥ 0` is almost-everywhere measurable. -/
theorem aemeasurable_H_of_aemeasurable_prod {T : ℝ} {H : SpaceTime d → Point d → ℝ → ℝ}
    (hH : AEMeasurable (fun zpm : SpaceTime d × (Point d × ℝ) => H zpm.1 zpm.2.1 zpm.2.2)
      ((cylMeasure T d).prod
        ((volume : Measure (Point d × ℝ)).restrict {pm : Point d × ℝ | 0 ≤ pm.2})))
    (hcont : ∀ᵐ z ∂cylMeasure T d,
      ContinuousOn (fun pm : Point d × ℝ => H z pm.1 pm.2) {pm | 0 ≤ pm.2}) :
    ∀ (p : Point d) (m : ℝ), 0 ≤ m → AEMeasurable (fun z => H z p m) (cylMeasure T d) := by
  intro p m hm
  set K : Set (Point d × ℝ) := {pm | 0 ≤ pm.2} with hK_def
  have hKm : MeasurableSet K := measurableSet_le measurable_const measurable_snd
  refine AnalysisBase.Lp.aemeasurable_section_of_aemeasurable_prod
    (f := fun z (pm : Point d × ℝ) => H z pm.1 pm.2) (K := K) hH hcont (s := (p, m)) hm ?_
  have hs : (0 : ℝ) ≤ (p, m).2 := hm
  generalize (p, m) = s at hs ⊢
  intro U hU
  rw [Measure.restrict_apply' hKm]
  have hcl : s ∈ closure {pm : Point d × ℝ | 0 < pm.2} := by
    refine mem_closure_of_tendsto (f := fun n : ℕ => (s.1, s.2 + 1 / ((n : ℝ) + 1)))
      (b := atTop) ?_ (Eventually.of_forall fun n => ?_)
    · have h := (tendsto_const_nhds (x := s.2)).add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h
      exact tendsto_const_nhds.prodMk_nhds h
    · show 0 < s.2 + 1 / ((n : ℝ) + 1)
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [hs]
  obtain ⟨q, hqU, hq⟩ := mem_closure_iff_nhds.1 hcl (interior U) (interior_mem_nhds.2 hU)
  have hopen : IsOpen (interior U ∩ {pm : Point d × ℝ | 0 < pm.2}) :=
    isOpen_interior.inter (isOpen_lt continuous_const continuous_snd)
  have hpos := hopen.measure_pos (volume : Measure (Point d × ℝ)) ⟨q, hqU, hq⟩
  refine (lt_of_lt_of_le hpos (measure_mono ?_)).ne'
  intro r hr
  have h0 : (0 : ℝ) ≤ r.2 := le_of_lt hr.2
  exact ⟨⟨interior_subset hr.1, h0⟩, h0⟩

end Papers.GomesUcer2026
