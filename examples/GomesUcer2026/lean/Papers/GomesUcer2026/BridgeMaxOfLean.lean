/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.BridgeMaxCongr
import Papers.GomesUcer2026.BridgeConvMFG
import Papers.GomesUcer2026.BridgeConvBV
import Papers.GomesUcer2026.BridgeEnergy
import Papers.GomesUcer2026.BridgeRegularity
import Papers.GomesUcer2026.BridgeBV
import Papers.GomesUcer2026.MaximalDefs
import AnalysisBase.BoundedVariation.CylinderBVTraceUnique

/-!
# The classes, Lean to Challenge, and the initial traces

* `valueClass_of_lean`: `v ∈ 𝒰_Lean(m ∘ cylSecIco)` gives `u ∈ 𝒰(m)` for every challenge function
  `u` equal almost everywhere on the cylinder to the periodic extension `v ∘ cylQ`.
* `initialTrace_unique`: the averaged initial trace is unique almost everywhere.
* `initialTracesAgree_of_lean`, `initialTracesAgree_to_lean`: the comparison of the initial traces
  of the challenge (`InitialTracesAgree`, for every pair of traces) with that of the proofs (for
  every pair of cylinder traces).

Piece of `docs/proposals/GU-BRIDGE-4.md`, Section 3.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic TimeDependentMFGChallenge.Hamiltonian

variable {d : ℕ}

/-- The averaged initial trace is unique almost everywhere. -/
theorem initialTrace_unique {T : ℝ} {u : Q d → ℝ} {a b a' b' : UnitAddTorus (Fin d) → ℝ}
    (h : HasTimeTraces T u a b) (h' : HasTimeTraces T u a' b') :
    a =ᵐ[torusMeasure d] a' := by
  obtain ⟨hT, hu, ha, -, hav, -⟩ := h
  obtain ⟨-, -, ha', -, hav', -⟩ := h'
  refine trace_unique_local hu ha ha' (fun r => Ioo 0 r) ?_ hav hav'
  filter_upwards [Ioo_mem_nhdsGT hT] with r hr
  exact ⟨measurableSet_Ioo, Ioo_subset_Ioo le_rfl hr.2.le,
    by simp [measureReal_def, Real.volume_Ioo, hr.1.le]⟩

section OfLean

variable {T : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
  (DpH : SpaceTime d → Point d → ℝ → Point d) (m₀ uT : TimeDependentMFGChallenge.Field d)
  (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
  (hpow : HypothesisPowerGrowth T Hc DpH)
  [Fact (1 ≤ ENNReal.ofReal hpow.β)] [Fact (1 ≤ ENNReal.ofReal (gamma hpow.α hpow.β))]

include hset hmon in
/-- **`𝒰_Lean(m ∘ cylSecIco) ⊆ 𝒰(m)`, up to representatives.** -/
theorem valueClass_of_lean {m u : STField d} {v : Q d → ℝ}
    (hv : v ∈ ValueClassCyl (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow)
      (fun w => m (cylSecIco d w)))
    (hu : u =ᵐ[cylMeasure T d] fun z => v (cylQ d z)) :
    u ∈ ValueClassU T Hc DpH m₀ uT hpow.α hpow.β m := by
  obtain ⟨gr, τ, a, b, hsol, h4, h5⟩ := hv
  set D := Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow with hD
  have hbv := isBVCylinder_of_lean hsol.value_bv hsol.traces
  have hα0 : 0 ≤ hpow.α := by linarith [hpow.hα]
  have hsol' := isMFGSolution_of_lean Hc DpH m₀ uT hset hmon hpow hbv (by
    simpa only [cylQ_cylSecIco, signedToTorus_signedToCube, cubeQ_cubeSecIco,
      WithLp.toLp_ofLp] using hsol)
  refine ⟨_, _, _, _, isMFGSolution_congr_u hsol' hu.symm, ?_, ?_⟩
  · have hr := solutionRegularity_of_lean hα0 hsol.density_nonneg h4
    refine solutionRegularity_congr_m hr fun z hz => ?_
    exact congrArg m (cylSecIco_cylQ_of_snd_mem hz)
  · exact hjUpper_of_lean Hc D.H (fun _ _ _ => rfl) h5

end OfLean

section Traces

variable {T : ℝ} {Hc : SpaceTime d → Point d → ℝ → ℝ}
  {DpH : SpaceTime d → Point d → ℝ → Point d} {m₀ uT : TimeDependentMFGChallenge.Field d}
  (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
  (hpow : HypothesisPowerGrowth T Hc DpH)

include hset hmon in
/-- The proofs' initial-trace comparison implies the challenge's `InitialTracesAgree`. -/
theorem initialTracesAgree_of_lean {u w : STField d}
    (h : ∀ a a' bT bT' : UnitAddTorus (Fin d) → ℝ,
      HasTimeTraces T (fun z => u (cylSecIco d z)) a bT →
      HasTimeTraces T (fun z => w (cylSecIco d z)) a' bT' →
        ∀ᵐ x ∂torusMeasure d, 0 < (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).m₀ x →
          a x = a' x) :
    InitialTracesAgree T m₀ u w := by
  intro u0 w0 ⟨Du, ν, uEnd, hbu⟩ ⟨Dw, νw, wEnd, hbw⟩
  have hT := hset.horizon_pos
  have h1 := h _ _ _ _ (hasTimeTraces_of_chal hT hbu) (hasTimeTraces_of_chal hT hbw)
  have h2 := (cubeQ_ae_iff (fun x => 0 < (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).m₀ x →
    u0 (cubeSecIco d x) = w0 (cubeSecIco d x))).2 h1
  filter_upwards [h2, ae_restrict_mem (measurableSet_cubeIco d)] with x hx hxm hpos
  rw [Data.ofChallenge_m₀, cubeSecIco_cubeQ_of_mem hxm] at hx
  exact hx hpos

include hset hmon in
/-- The challenge's `InitialTracesAgree`, for functions with traces, implies the proofs' comparison
for every pair of cylinder traces. -/
theorem initialTracesAgree_to_lean {u w : STField d}
    (hu : ∃ (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d),
      IsBVCylinder T u Du ν u0 uEnd)
    (hw : ∃ (Du : STGradient d) (ν : SignedMeasure (SpaceTime d)) (u0 uEnd : Field d),
      IsBVCylinder T w Du ν u0 uEnd)
    (h : InitialTracesAgree T m₀ u w) :
    ∀ a a' bT bT' : UnitAddTorus (Fin d) → ℝ, HasTimeTraces T (fun z => u (cylSecIco d z)) a bT →
      HasTimeTraces T (fun z => w (cylSecIco d z)) a' bT' →
        ∀ᵐ x ∂torusMeasure d, 0 < (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).m₀ x →
          a x = a' x := by
  intro a a' bT bT' hta htb
  obtain ⟨Du, ν, u0, uEnd, hbu⟩ := hu
  obtain ⟨Dw, νw, w0, wEnd, hbw⟩ := hw
  have hT := hset.horizon_pos
  have ea := initialTrace_unique hta (hasTimeTraces_of_chal hT hbu)
  have eb := initialTrace_unique htb (hasTimeTraces_of_chal hT hbw)
  have h1 := h u0 w0 ⟨Du, ν, uEnd, hbu⟩ ⟨Dw, νw, wEnd, hbw⟩
  have h2 := (cubeSecIco_ae_iff (fun x => 0 < m₀ x → u0 x = w0 x)).2 h1
  filter_upwards [ea, eb, h2] with x h3 h4 h5 hpos
  rw [Data.ofChallenge_m₀] at hpos
  rw [h3, h4]
  exact h5 hpos

end Traces

end

end Papers.GomesUcer2026
