/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.CrossShift
import Papers.GomesUcer2026.CrossPointwise
import Papers.GomesUcer2026.BasicSlices

/-!
# The shifted basic equality of `cross-estimate`

The first half of the proof of `cross-estimate` (`main.tex` 1912–1938): the Hamilton–Jacobi
inequality of `(m_ε, u_ε)` at the shifted point, times `m_δ`
(`hjb-times-m.epsi-delta.shifted`), is integrated over `(0,T-s) × 𝕋^d` and combined with the
transport equation of `(m_δ, u_δ)` tested with `φ = u_ε^{[s,y]} - u_T^{[y]}`
(`transport-against-u.epsi-delta-shifted`, the test function of `shifted_terminal_test`), to give
`basic-equality.epsi-delta-shifted`: the theorem `basic_equality_shifted`.

All integrals over `(0,T-s) × 𝕋^d` are over `cylinderMeasure d (T - s)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderTranslation
open AnalysisBase.Sobolev.CylinderGluing

namespace Papers.GomesUcer2026

noncomputable section

section Cross

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- The Hamilton–Jacobi residual is integrable on the cylinder (the variation `η = 1`). -/
theorem integrable_hj {ε : ℝ} {m : CylinderLp d T b} {u : SobolevGraph d T g}
    (h : Regularized D ε m u) : Integrable (hj D m u) (cylinderMeasure d T) := by
  have hfin : ∀ A : Set (Q d), cylinderMeasure d T A ≠ ∞ := fun A => measure_ne_top _ A
  have hone : (indicatorConstLp b (MeasurableSet.univ : MeasurableSet (univ : Set (Q d)))
      (hfin univ) (1 : ℝ) : CylinderLp d T b) =ᵐ[cylinderMeasure d T] fun _ => 1 := by
    filter_upwards [indicatorConstLp_coeFn (p := b) (μ := cylinderMeasure d T)
      (s := (univ : Set (Q d))) (hs := MeasurableSet.univ) (hμs := hfin univ) (c := (1 : ℝ))]
      with z hz
    rw [hz]
    simp
  refine ((h.2.2.1 (indicatorConstLp b MeasurableSet.univ (hfin univ) (1 : ℝ)) 0).1).congr ?_
  filter_upwards [hone] with z hz
  rw [hz, mul_one]

/-- Hölder: `L^β` times `L^γ` is integrable (`γ ≥ β′`). -/
theorem integrable_mul_gamma {μ : Measure (Q d)} [IsFiniteMeasure μ] {f h : Q d → ℝ}
    (hf : MemLp f (ENNReal.ofReal β) μ) (hh : MemLp h (ENNReal.ofReal (gamma α β)) μ) :
    Integrable (fun z => f z * h z) μ := by
  have hg : ENNReal.ofReal (bp β) ≤ ENNReal.ofReal (gamma α β) :=
    ENNReal.ofReal_le_ofReal (gamma_gt D.hα D.hβ).le
  have := holder_bp D.hβ
  exact hf.integrable_mul (hh.mono_exponent hg)

/-- Hölder: `L^β` times `L^β′` is integrable. -/
theorem integrable_mul_bp {μ : Measure (Q d)} [IsFiniteMeasure μ] {f h : Q d → ℝ}
    (hf : MemLp f (ENNReal.ofReal β) μ) (hh : MemLp h (ENNReal.ofReal (bp β)) μ) :
    Integrable (fun z => f z * h z) μ := by
  have := holder_bp D.hβ
  exact hf.integrable_mul hh

/-- The Hamiltonian at the shifted point `(t + s, x + y)`, for `(m_ε, u_ε)`. -/
def Hshift (mε : CylinderLp d T b) (uε : SobolevGraph d T g) (s : ℝ) (y : UnitAddTorus (Fin d))
    (z : Q d) : ℝ :=
  D.H (z.1 + s, z.2 + y) (dx uε (z.1 + s, z.2 + y)) (Real.toNNReal (mε (z.1 + s, z.2 + y)))

/-- `Du_ε^{[s,y]} - Du_T^{[y]}`. -/
def dxDiff (uε : SobolevGraph d T g) (s : ℝ) (y : UnitAddTorus (Fin d)) (z : Q d) : E d :=
  dx uε (z.1 + s, z.2 + y) - WithLp.toLp 2 (fun i => D.uT.spaceDeriv i (z.1, z.2 + y))

/-- The `G`-term of `basic-equality.epsi-delta-shifted`:
`m_δ D_pH(t,x,Du_δ,m_δ) · (Du_ε^{[s,y]} - Du_T^{[y]})`. -/
def crossTransport (mδ : CylinderLp d T b) (uδ uε : SobolevGraph d T g) (s : ℝ)
    (y : UnitAddTorus (Fin d)) (z : Q d) : ℝ :=
  mδ z * inner ℝ (D.G z (dx uδ z) (Real.toNNReal (mδ z))) (dxDiff D uε s y z)

/-- The `ε′`-integrand of `basic-equality.epsi-delta-shifted`. -/
def crossReg (uδ uε : SobolevGraph d T g) (s : ℝ) (y : UnitAddTorus (Fin d)) (z : Q d) : ℝ :=
  inner ℝ (‖dx uδ z‖ ^ (gamma α β - 2) • dx uδ z) (dxDiff D uε s y z) +
    |dt uδ z| ^ (gamma α β - 2) * dt uδ z * dt uε (z.1 + s, z.2 + y)

theorem integrable_bdd_m₀ {M₀ : ℝ} (hM₀ : ∀ x, |D.m₀ x| ≤ M₀) {a : UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (torusMeasure d)) : Integrable (fun x => D.m₀ x * a x) (torusMeasure d) :=
  ha.bdd_mul D.m₀_continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using hM₀ x)

theorem integrable_m₀_terminal (y : UnitAddTorus (Fin d)) :
    Integrable (fun x => D.m₀ x * terminalValue D (x + y)) (torusMeasure d) := by
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_m₀ D
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_bound_uT D
  have hm : Measurable (fun x : UnitAddTorus (Fin d) => terminalValue D (x + y)) :=
    (D.uT.contDiff.continuous.measurable.comp
      (measurable_const.prodMk (torusSection_measurable d))).comp (measurable_add_const y)
  refine (integrable_const (M₀ * K₀)).mono'
    (D.m₀_continuous.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM₀ x) (hK₀ (x + y)) (abs_nonneg _) ((abs_nonneg _).trans (hM₀ x))

/-- **`basic-equality.epsi-delta-shifted`** (`main.tex` 1927–1938), with the integrability of
all the integrals involved. The terms are
`∫ m_δ H(t+s,x+y,Du_ε^{[s,y]},m_ε^{[s,y]})` on the left; on the right the `G`-term, the
`ε′`-term, and `∫ m₀ (u_ε^{[s,y]})^-(0,x) + ∫ m₀ u_T^{[y]}`. -/
theorem basic_equality_shifted {δ ε : ℝ} {mδ mε : CylinderLp d T b} {uδ uε : SobolevGraph d T g}
    (hδ : Regularized D δ mδ uδ) (hε : Regularized D ε mε uε) {s : ℝ} (hs : s ∈ Icc 0 T)
    (y : UnitAddTorus (Fin d)) :
    Integrable (fun z => mδ z * Hshift D mε uε s y z) (cylinderMeasure d (T - s)) ∧
    Integrable (crossTransport D mδ uδ uε s y) (cylinderMeasure d (T - s)) ∧
    Integrable (crossReg D uδ uε s y) (cylinderMeasure d (T - s)) ∧
    (∫ z, mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) / D.C -
        (∫ z, mδ z * Fmaj D mε (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s)) ≤
      ∫ z, mδ z * Hshift D mε uε s y z ∂cylinderMeasure d (T - s) ∧
    (∫ z, mδ z * Hshift D mε uε s y z ∂cylinderMeasure d (T - s)) ≤
      (∫ z, crossTransport D mδ uδ uε s y z ∂cylinderMeasure d (T - s)) +
      δ * (∫ z, crossReg D uδ uε s y z ∂cylinderMeasure d (T - s)) +
      (∫ x, D.m₀ x * max (-(sliceTrace D.hT g hs uε (x + y))) 0 ∂torusMeasure d) +
      ∫ x, D.m₀ x * terminalValue D (x + y) ∂torusMeasure d := by
  have hs0 := hs.1
  obtain ⟨w, hw0, -, hwd, hwz, hwi⟩ := shifted_terminal_test D uε hε.2.1 s hs y
  have htr := regularized_transport D hδ w hw0
  have hint := hδ.2.2.1 0 w
  -- the test vanishes after the seam, so the time integrals stop at `T - s`
  have hz_tr : ∀ᵐ z ∂cylinderMeasure d T, T - s ≤ z.1 → transport D mδ uδ w z = 0 := by
    filter_upwards [hwz] with z hz hz1
    obtain ⟨h1, h2⟩ := hz hz1
    simp [transport, h1, h2]
  have hz_rg : ∀ᵐ z ∂cylinderMeasure d T, T - s ≤ z.1 →
      regularizer (gamma α β) uδ w z = 0 := by
    filter_upwards [hwz] with z hz hz1
    obtain ⟨h1, h2⟩ := hz hz1
    simp [regularizer, h1, h2]
  rw [integral_eq_sub_of_ae_zero hs0 hint.2.1 hz_tr,
    integral_eq_sub_of_ae_zero hs0 hint.2.2.1 hz_rg] at htr
  -- integrability of the pieces
  have hMS : MemLp (fun z => mδ z) (ENNReal.ofReal β) (cylinderMeasure d (T - s)) :=
    (memLp_m D mδ).mono_measure (cylinderMeasure_sub_le hs0)
  have hτS : MemLp (fun z : Q d => dt uε (z.1 + s, z.2 + y)) (ENNReal.ofReal (gamma α β))
      (cylinderMeasure d (T - s)) := memLp_shifted hs0 y (memLp_dt D uε)
  have hMτ : Integrable (fun z => mδ z * dt uε (z.1 + s, z.2 + y)) (cylinderMeasure d (T - s)) :=
    integrable_mul_gamma D hMS hτS
  have hTS : Integrable (transport D mδ uδ w) (cylinderMeasure d (T - s)) :=
    integrable_sub hs0 hint.2.1
  have hRS : Integrable (regularizer (gamma α β) uδ w) (cylinderMeasure d (T - s)) :=
    integrable_sub hs0 hint.2.2.1
  have hT_eq : ∀ᵐ z ∂cylinderMeasure d (T - s), transport D mδ uδ w z =
      crossTransport D mδ uδ uε s y z - mδ z * dt uε (z.1 + s, z.2 + y) := by
    filter_upwards [hwd] with z hz
    simp only [transport, crossTransport, hz.1, hz.2, dxDiff]
    ring
  have hR_eq : ∀ᵐ z ∂cylinderMeasure d (T - s), regularizer (gamma α β) uδ w z =
      crossReg D uδ uε s y z := by
    filter_upwards [hwd] with z hz
    simp only [regularizer, crossReg, hz.1, hz.2, dxDiff]
  have hCT : Integrable (crossTransport D mδ uδ uε s y) (cylinderMeasure d (T - s)) := by
    refine (hTS.add hMτ).congr ?_
    filter_upwards [hT_eq] with z hz
    simp only [Pi.add_apply, hz]
    ring
  have hCR : Integrable (crossReg D uδ uε s y) (cylinderMeasure d (T - s)) :=
    hRS.congr hR_eq
  have hE1 : (∫ z, crossTransport D mδ uδ uε s y z ∂cylinderMeasure d (T - s)) -
      (∫ z, mδ z * dt uε (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s)) +
      δ * (∫ z, crossReg D uδ uε s y z ∂cylinderMeasure d (T - s)) = boundary D w := by
    rw [← htr, integral_congr_ae hT_eq, integral_sub hCT hMτ,
      integral_congr_ae hR_eq]
  -- the boundary term
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_m₀ D
  have ha' : Integrable (fun x => sliceTrace D.hT g hs uε (x + y)) (torusMeasure d) :=
    (measurePreserving_add_right (torusMeasure d) y).integrable_comp_of_integrable
      (integrable_sliceTrace D hs uε)
  have hI1 := integrable_bdd_m₀ D hM₀ ha'
  have hI2 := integrable_bdd_m₀ D hM₀ ha'.neg_part
  have hI3 := integrable_m₀_terminal D y
  have hbd : boundary D w = (∫ x, D.m₀ x * sliceTrace D.hT g hs uε (x + y) ∂torusMeasure d) -
      ∫ x, D.m₀ x * terminalValue D (x + y) ∂torusMeasure d := by
    unfold boundary
    rw [← integral_sub hI1 hI3]
    refine integral_congr_ae ?_
    filter_upwards [hwi] with x hx
    rw [hx, mul_sub]
  have hneg : -(∫ x, D.m₀ x * sliceTrace D.hT g hs uε (x + y) ∂torusMeasure d) ≤
      ∫ x, D.m₀ x * max (-(sliceTrace D.hT g hs uε (x + y))) 0 ∂torusMeasure d := by
    rw [← integral_neg]
    refine integral_mono hI1.neg hI2 fun x => ?_
    have h1 : -(sliceTrace D.hT g hs uε (x + y)) ≤ max (-(sliceTrace D.hT g hs uε (x + y))) 0 :=
      le_max_left _ _
    have h0 : 0 ≤ D.m₀ x := D.m₀_nonnegative x
    nlinarith
  -- the Hamilton–Jacobi inequality times `m_δ`
  have hM0 : ∀ᵐ z ∂cylinderMeasure d (T - s), 0 ≤ mδ z :=
    ae_cylinderMeasure_sub hs0 ((Lp.coeFn_nonneg mδ).2 hδ.1)
  have hN0 : ∀ᵐ z ∂cylinderMeasure d (T - s), 0 ≤ mε (z.1 + s, z.2 + y) :=
    ae_shifted D hs0 y ((Lp.coeFn_nonneg mε).2 hε.1)
  have hj0 : ∀ᵐ z ∂cylinderMeasure d (T - s), 0 ≤ hj D mε uε (z.1 + s, z.2 + y) :=
    ae_shifted D hs0 y ((hj_complementarity D hε).mono fun z hz => hz.1)
  have hgr : ∀ᵐ z ∂cylinderMeasure d (T - s),
      ‖dx uε (z.1 + s, z.2 + y)‖ ^ α / D.C - Fmaj D mε (z.1 + s, z.2 + y) ≤
        Hshift D mε uε s y z := by
    filter_upwards [ae_shifted D hs0 y D.growth, hN0] with z hz hn
    have h1 := (hz (dx uε (z.1 + s, z.2 + y)) (Real.toNNReal (mε (z.1 + s, z.2 + y)))).2.2
    rw [Real.coe_toNNReal _ hn] at h1
    unfold Hshift Fmaj
    exact h1
  have hHle : ∀ᵐ z ∂cylinderMeasure d (T - s),
      mδ z * Hshift D mε uε s y z ≤ mδ z * dt uε (z.1 + s, z.2 + y) := by
    filter_upwards [hM0, hj0] with z hz hz0
    refine mul_le_mul_of_nonneg_left ?_ hz
    unfold hj at hz0
    unfold Hshift
    linarith
  have hHge : ∀ᵐ z ∂cylinderMeasure d (T - s),
      mδ z * (‖dx uε (z.1 + s, z.2 + y)‖ ^ α / D.C - Fmaj D mε (z.1 + s, z.2 + y)) ≤
        mδ z * Hshift D mε uε s y z := by
    filter_upwards [hM0, hgr] with z hz hz0
    exact mul_le_mul_of_nonneg_left hz0 hz
  -- integrability of `m_δ H`
  have hP : Integrable (fun z => mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α)
      (cylinderMeasure d (T - s)) :=
    integrable_mul_bp D hMS (memLp_shifted hs0 y (memLp_norm_dx_pow D uε))
  have hF : Integrable (fun z => mδ z * Fmaj D mε (z.1 + s, z.2 + y))
      (cylinderMeasure d (T - s)) :=
    integrable_mul_bp D hMS (memLp_shifted hs0 y (Fmaj_memLp D hε.1))
  have hL : Integrable (fun z => mδ z * (‖dx uε (z.1 + s, z.2 + y)‖ ^ α / D.C -
      Fmaj D mε (z.1 + s, z.2 + y))) (cylinderMeasure d (T - s)) := by
    refine ((hP.div_const D.C).sub hF).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    ring
  have hHeq : (fun z : Q d => Hshift D mε uε s y z) =
      fun z => dt uε (z.1 + s, z.2 + y) - hj D mε uε (z.1 + s, z.2 + y) := by
    funext z; simp [Hshift, hj]
  have hHmeas : AEStronglyMeasurable (fun z => mδ z * Hshift D mε uε s y z)
      (cylinderMeasure d (T - s)) := by
    have hm2 : AEStronglyMeasurable (fun z : Q d => mδ z * (dt uε (z.1 + s, z.2 + y) -
        hj D mε uε (z.1 + s, z.2 + y))) (cylinderMeasure d (T - s)) :=
      ((Lp.aestronglyMeasurable mδ).mono_measure (cylinderMeasure_sub_le hs0)).mul
        (hτS.aestronglyMeasurable.sub
          (aestronglyMeasurable_shifted hs0 y (integrable_hj D hε).aestronglyMeasurable))
    refine hm2.congr (Eventually.of_forall fun z => ?_)
    simp [Hshift, hj]
  have key : ∀ a e c : ℝ, a ≤ e → e ≤ c → |e| ≤ |a| + |c| := by
    intro a e c h1 h2
    rw [abs_le]
    constructor <;> linarith [abs_nonneg a, abs_nonneg c, le_abs_self c, neg_abs_le a]
  have hHint : Integrable (fun z => mδ z * Hshift D mε uε s y z) (cylinderMeasure d (T - s)) := by
    refine (hL.norm.add hMτ.norm).mono' hHmeas ?_
    filter_upwards [hHle, hHge] with z h1 h2
    simpa only [Real.norm_eq_abs, Pi.add_apply] using key _ _ _ h2 h1
  have hmono := integral_mono_ae hHint hMτ hHle
  have hlow := integral_mono_ae hL hHint hHge
  have hLint : (∫ z, mδ z * (‖dx uε (z.1 + s, z.2 + y)‖ ^ α / D.C -
      Fmaj D mε (z.1 + s, z.2 + y)) ∂cylinderMeasure d (T - s)) =
      (∫ z, mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) / D.C -
        ∫ z, mδ z * Fmaj D mε (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s) := by
    rw [← integral_div, ← integral_sub (hP.div_const D.C) hF]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    ring
  rw [hLint] at hlow
  refine ⟨hHint, hCT, hCR, hlow, ?_⟩
  rw [hbd] at hE1
  linarith [hE1, hmono, hneg]

end Cross

end

end Papers.GomesUcer2026
