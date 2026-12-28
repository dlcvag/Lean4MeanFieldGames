/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Pointwise
import AnalysisBase.BoundedVariation.HalfMollifierShiftBound

/-!
# Step 2: measurability of the four-variable integrand `h^c(z + v; z)`

The step `mollification-Lqm-bound-calculation` (`main.tex` 2545-2557) needs the integrand
`(z, v) ↦ h^c(z + v; z)` to be a.e. measurable on `Q × (ℝ × ℝᵈ)`. `Data.measurable_H` is a joint
measurability statement for `H` that cannot be composed with a map `(z, v) ↦ (p, m)`; the package
circumvents it by the Carathéodory route (`aesm_H_comp`). This file runs the same argument on the
product space `Q × (ℝ × ℝᵈ)`:

* `aesm_H_comp_of_qmp`: for a quasi measure preserving `pr : Ω → Q`, a.e. strongly measurable
  `p, m` on `Ω`, `w ↦ H(pr w, p w, m w)` is a.e. strongly measurable on `Ω`;
* `hcAm`: the first branch of `h^c` written with the extensions `Dυ*` and `H(·, Dυ+ℓ, μ)`
  (extended by `0`), which are a.e. strongly measurable on `ℝ × 𝕋ᵈ`;
* `aesm_hcAm`: it is a.e. strongly measurable on the product, and `hcAm_eq` identifies it with
  the paper's `h^c` where the kernel does not vanish.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Domains.Periodization
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Meas

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- Carathéodory composition for `H`, along a quasi measure preserving first argument. -/
theorem aesm_H_comp_of_qmp {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {pr : Ω → Q d}
    (hpr : QuasiMeasurePreserving pr ρ (cylinderMeasure d T)) {p : Ω → E d}
    {mm : Ω → ℝ≥0} (hp : AEStronglyMeasurable p ρ) (hm : AEStronglyMeasurable mm ρ) :
    AEStronglyMeasurable (fun w => D.H (pr w) (p w) (mm w)) ρ := by
  refine AnalysisBase.Lp.aestronglyMeasurable_nemytskii
    (H := fun w (v : E d × ℝ≥0) => D.H (pr w) v.1 v.2) (fun v => ?_) ?_
    (u := fun w => (p w, mm w)) (hp.prodMk hm)
  · exact (aesm_H_section D v).comp_quasiMeasurePreserving hpr
  · filter_upwards [hpr.ae D.continuous_HG] with w hw using hw.1

theorem measurable_duTV : Measurable (duTV D) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i => measurable_duT D i)

variable (ℓ gυ : Q d → E d) (μt : Q d → ℝ)

/-- `H(z', Dυ(z') + ℓ(z'), μ(z'))` extended by `0` outside `(0,T)`. -/
def HextFun : Q d → ℝ :=
  extendTerminal T (fun z' => D.H z' (gυ z' + ℓ z') (Real.toNNReal (μt z'))) (fun _ => 0)

/-- The first branch of `h^c` (`main.tex` 2418): `0` for `t' ≥ T`. -/
def hcA (z z' : Q d) : ℝ :=
  if z'.1 < T then
    D.H z (gυ z' + duTV D z.2 - duTV D z'.2) (Real.toNNReal (μt z)) -
      D.H z' (gυ z' + ℓ z') (Real.toNNReal (μt z'))
  else 0

/-- The second branch of `h^c`: `H(z, Du_T(x), μ(z))` for `t' ≥ T`. -/
def hcB (z z' : Q d) : ℝ :=
  if z'.1 < T then 0 else D.H z (duTV D z.2) (Real.toNNReal (μt z))

theorem hcFun_eq (z z' : Q d) : hcFun D ℓ gυ μt z z' = hcA D ℓ gυ μt z z' + hcB D μt z z' := by
  unfold hcFun hcA hcB
  split_ifs <;> simp

/-- The first branch of `h^c`, as a function on the product, with the extended functions. -/
def hcAm (w : Q d × (ℝ × E d)) : ℝ :=
  if (shiftPt d w.1 w.2).1 < T then
    D.H w.1 (gradExtV D gυ (shiftPt d w.1 w.2) + duTV D w.1.2 - duTV D (shiftPt d w.1 w.2).2)
      (Real.toNNReal (μt w.1)) - HextFun D ℓ gυ μt (shiftPt d w.1 w.2)
  else 0

theorem hcAm_eq (hT : 0 < T) (z : Q d) (v : ℝ × E d) (hz : 0 < z.1) (hv : 0 ≤ v.1) :
    hcAm D ℓ gυ μt (z, v) = hcA D ℓ gυ μt z (shiftPt d z v) := by
  have hw : 0 < (shiftPt d z v).1 := by
    simp only [shiftPt]
    linarith
  unfold hcAm hcA
  by_cases h3 : (shiftPt d z v).1 < T
  · have e1 : gradExtV D gυ (shiftPt d z v) = gυ (shiftPt d z v) := by
      ext i
      simp [gradExtV, gradExt, extendTerminal_of_mem hw h3]
    simp only [h3, if_true, e1, HextFun, extendTerminal_of_mem hw h3]
  · simp [h3]

variable {ℓ gυ μt}

theorem aesm_hcAm (hT : 0 < T) (hg : AEStronglyMeasurable gυ (cylinderMeasure d T))
    (hℓ : AEStronglyMeasurable ℓ (cylinderMeasure d T)) (hμt : Measurable μt) :
    AEStronglyMeasurable (hcAm D ℓ gυ μt)
      ((cylinderMeasure d T).prod (volume : Measure (ℝ × E d))) := by
  have hsp := quasiMeasurePreserving_shiftPt_prod (d := d) T
  have hfst : QuasiMeasurePreserving (fun w : Q d × (ℝ × E d) => w.1)
      ((cylinderMeasure d T).prod volume) (cylinderMeasure d T) :=
    Measure.quasiMeasurePreserving_fst
  -- the extended functions
  have hext : AEStronglyMeasurable (gradExtV D gυ) (volume.prod (torusMeasure d)) :=
    aesm_euclid fun i => aesm_gradExt D hT hg i
  have hHm : AEStronglyMeasurable (fun z' => D.H z' (gυ z' + ℓ z')
      (Real.toNNReal (μt z'))) (cylinderMeasure d T) :=
    aesm_H_comp D (hg.add hℓ)
      (continuous_real_toNNReal.comp_aestronglyMeasurable hμt.aestronglyMeasurable)
  have hHext : AEStronglyMeasurable (HextFun D ℓ gυ μt) (volume.prod (torusMeasure d)) :=
    aestronglyMeasurable_extendTerminal hT hHm
      (measurable_const : Measurable (fun _ : UnitAddTorus (Fin d) => (0 : ℝ)))
  have hspm : Measurable (fun w : Q d × (ℝ × E d) => (shiftPt d w.1 w.2).2) :=
    (torusQuotient_continuous d).measurable.comp
      (((torusSection_measurable d).comp (measurable_snd.comp measurable_fst)).add
        (measurable_snd.comp measurable_snd))
  have hA : AEStronglyMeasurable (fun w : Q d × (ℝ × E d) =>
      D.H w.1 (gradExtV D gυ (shiftPt d w.1 w.2) + duTV D w.1.2 - duTV D (shiftPt d w.1 w.2).2)
        (Real.toNNReal (μt w.1))) ((cylinderMeasure d T).prod volume) := by
    refine aesm_H_comp_of_qmp D hfst ?_ ?_
    · have h1 : AEStronglyMeasurable (fun w : Q d × (ℝ × E d) => gradExtV D gυ (shiftPt d w.1 w.2))
          ((cylinderMeasure d T).prod volume) := hext.comp_quasiMeasurePreserving hsp
      have h2 : Measurable (fun w : Q d × (ℝ × E d) => duTV D w.1.2) :=
        (measurable_duTV D).comp (measurable_snd.comp measurable_fst)
      have h3 : Measurable (fun w : Q d × (ℝ × E d) => duTV D (shiftPt d w.1 w.2).2) :=
        (measurable_duTV D).comp hspm
      exact (h1.add h2.aestronglyMeasurable).sub h3.aestronglyMeasurable
    · exact continuous_real_toNNReal.comp_aestronglyMeasurable
        (hμt.comp measurable_fst).aestronglyMeasurable
  have hB : AEStronglyMeasurable (fun w : Q d × (ℝ × E d) =>
      HextFun D ℓ gυ μt (shiftPt d w.1 w.2)) ((cylinderMeasure d T).prod volume) :=
    hHext.comp_quasiMeasurePreserving hsp
  have hS : MeasurableSet {w : Q d × (ℝ × E d) | w.1.1 + w.2.1 < T} :=
    measurableSet_lt ((measurable_fst.comp measurable_fst).add
      (measurable_fst.comp measurable_snd)) measurable_const
  have e : hcAm D ℓ gυ μt = {w : Q d × (ℝ × E d) | w.1.1 + w.2.1 < T}.indicator (fun w =>
      D.H w.1 (gradExtV D gυ (shiftPt d w.1 w.2) + duTV D w.1.2 - duTV D (shiftPt d w.1 w.2).2)
        (Real.toNNReal (μt w.1)) - HextFun D ℓ gυ μt (shiftPt d w.1 w.2)) := by
    funext w
    by_cases h : w.1.1 + w.2.1 < T
    · simp [hcAm, indicator, h, shiftPt]
    · simp [hcAm, indicator, h, shiftPt]
  rw [e]
  exact (hA.sub hB).indicator hS

end Meas

end

end Papers.GomesUcer2026
