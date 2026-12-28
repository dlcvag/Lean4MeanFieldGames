/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfKernelLebesgue
import AnalysisBase.BoundedVariation.PeriodicLiftLp

/-!
# `lem:mollification-convergence-with-adapted.Lebesgue` on the periodic cylinder

The statement of `main.tex` 1286–1335, for `θ` in `L^σ((−2, T+2) × 𝕋ᵈ)` (the paper's `θ` on
`(0, T + τ₁)`; extend by `0` below `t = 0`): for almost every `q` of `(0,T) × 𝕋ᵈ` and every
continuous `G` with `σ`-growth,
`halfMollify K_{ξₙ,τₙ} (G ∘ θ) (q) → G (θ q)`.
It combines `lebesgue_point_cylinder` with `tendsto_halfMollify_halfKernel_comp`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Lp.AdaptedMaximal
open scoped ENNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- **The Lebesgue lemma for the half kernel on the periodic cylinder.** For a.e. `q ∈ (0,T) × 𝕋ᵈ`
and every `G` continuous with `σ`-growth (the paper's `F(t,x,·)`),
`halfMollify (halfKernel ζ̂ ζ̄ τₙ ξₙ) (G ∘ θ) (cylinderSection d q) → G (θ q)`. -/
theorem tendsto_halfMollify_halfKernel_cylinder {ξ τ : ℕ → ℝ} (hξ : Antitone ξ)
    (hτ : Antitone τ) (hξ0 : ∀ n, 0 < ξ n) (hτ0 : ∀ n, 0 < τ n) (hξl : Tendsto ξ atTop (𝓝 0))
    (hτl : Tendsto τ atTop (𝓝 0)) {σ : ℝ} (hσ : 1 ≤ σ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {T : ℝ}
    {θ : ℝ × UnitAddTorus (Fin d) → F} (hθm : Measurable θ)
    (hθ : MemLp θ (ENNReal.ofReal σ) ((volume.restrict (Ioo (-2) (T + 2))).prod (torusMeasure d)))
    {G : F → ℝ} (hG : Continuous G) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ s, |G s| ≤ A * (1 + ‖s‖ ^ σ))
    {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {Mt Mx : ℝ}
    (hζt : Function.support ζt ⊆ Ioo 0 1) (hζx : Function.support ζx ⊆ Metric.closedBall 0 1)
    (hζt0 : ∀ s, 0 ≤ ζt s) (hζx0 : ∀ y, 0 ≤ ζx y) (hMt : ∀ s, ζt s ≤ Mt) (hMx : ∀ y, ζx y ≤ Mx)
    (hζtc : Continuous ζt) (hζxc : Continuous ζx) (hζt1 : ∫ s, ζt s = 1)
    (hζx1 : ∫ y, ζx y = 1) :
    ∀ᵐ q ∂cylinderMeasure d T, Tendsto (fun n =>
      halfMollify (halfKernel ζt ζx (τ n) (ξ n)) (fun q => G (θ q)) (cylinderSection d q))
      atTop (𝓝 (G (θ q))) := by
  have hlm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => θ (p.1, torusQuotient d p.2)) :=
    hθm.comp (measurable_fst.prodMk ((torusQuotient_continuous d).measurable.comp measurable_snd))
  filter_upwards [lebesgue_point_cylinder hξ hτ hξ0 hτ0 hξl hτl hσ hθ] with q hq
  have hlift : θ ((cylinderSection d q).1, torusQuotient d (cylinderSection d q).2) = θ q := by
    simp only [cylinderSection]
    rw [show torusQuotient d (torusSection d q.2) = q.2 from
      AnalysisBase.Domains.PeriodicYoung.quotient_section d q.2]
  have := tendsto_halfMollify_halfKernel_comp hξ0 hτ0 (by linarith) hlm.aestronglyMeasurable hG
    hA0 hA hζt hζx hζt0 hζx0 hMt hMx hζtc hζxc hζt1 hζx1 (cylinderSection d q)
    (by simpa only [hlift] using hq)
  rwa [hlift] at this

end

end AnalysisBase.BoundedVariation
