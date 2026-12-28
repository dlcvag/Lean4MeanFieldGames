/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceSheet
import AnalysisBase.BoundedVariation.DeformationTraceLocal

/-! # Green's formula for the strain in a Lipschitz chart, from the directional formulas

Temam and Strang, *Functions of bounded deformation* (1980), Theorem 1.1, step (3): the generalized
Green formula (1.6) follows from repeated applications of (1.12) with `α` ranging over transversal
directions. Here `U` is a field with symmetric gradient `ε` on the region `chartRegion c` above the
graph of a Lipschitz chart `c`, vanishing off a ball.

* `HasBDDerivative.directional_expand`: for any smooth `Φ` with compact support,
  `∫ ⟨α, U⟩ ∂_αΦ + ∫ Φ d(αᵀεα) = ∑ᵢⱼ αᵢ αⱼ Bᵢⱼ(Φ)`, with
  `Bᵢⱼ(Φ) = ∫ ½ (Uᵢ ∂ⱼΦ + Uⱼ ∂ᵢΦ) + ∫ Φ dεᵢⱼ`.
* `HasBDDerivative.green_ambient`: (1.12) in the graph variable and ambient coordinates.
* `chartNormal c y`: the unnormalized normal `chartVec c (1, -∇a(y))`, with
  `⟨chartNormal c y, chartVec c α⟩ = α₀ - Da(y) α'` (`inner_chartNormal`).
* `IsChartTrace`: `γ` is the vector trace: the trace of `⟨α, U⟩` along every transversal `α` is
  `⟨α, γ⟩`.
* `HasBDDerivative.green_chart`: given a vector trace, (1.6) holds for every pair `i, j`, by
  polarization at four transversal directions.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

noncomputable section

/-! ### Expansion of the directional formula -/

section Expand

variable {d : ℕ}

/-- **The directional expression as a quadratic form.** For `Φ` smooth with compact support (not
necessarily inside `Ω`),
`∫_Ω ⟨α, u⟩ ∂_αΦ + ∫ Φ d(αᵀεα) = ∑ᵢⱼ αᵢ αⱼ Bᵢⱼ(Φ)`. -/
theorem HasBDDerivative.directional_expand {Ω : Set (E d)} {u : E d → E d}
    {ε : Fin d → Fin d → SignedMeasure (E d)} (hε : HasBDDerivative Ω u ε) (α : E d)
    {Φ : E d → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    (∫ x in Ω, ⟪α, u x⟫ * fderiv ℝ Φ x α) + jordanIntegral (directionalMeasure ε α) Φ =
      ∑ i, ∑ j, α i * α j * ((∫ x in Ω, (u x i * coordDeriv Φ j x + u x j * coordDeriv Φ i x) / 2) +
        ∫ᵛ x, Φ x ∂• ε i j) := by
  obtain ⟨hu, -, -, -, -⟩ := hε
  obtain ⟨B, hB⟩ := hΦ.continuous.norm.bounded_above_of_compact_support hc.norm
  have hint : ∀ i j, (ε i j).Integrable Φ := fun i j =>
    integrable_signed_of_bounded (ε i j) hΦ.continuous.measurable
      (B := B) (fun x => by simpa using hB x)
  have hint' : (directionalMeasure ε α).Integrable Φ :=
    VectorMeasure.Integrable.finsetSum_vectorMeasure fun i _ =>
      VectorMeasure.Integrable.finsetSum_vectorMeasure fun j _ =>
        (hint i j).smul_vectorMeasure _
  have E2 : jordanIntegral (directionalMeasure ε α) Φ = ∑ i, ∑ j, α i * α j * ∫ᵛ x,
      Φ x ∂• ε i j := by
    rw [← integral_eq_jordanIntegral _ hint']
    unfold directionalMeasure
    rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun i _ =>
      VectorMeasure.Integrable.finsetSum_vectorMeasure fun j _ =>
        (hint i j).smul_vectorMeasure _)]
    simp_rw [VectorMeasure.integral_finsetSum_vectorMeasure
      (fun j _ => (hint _ j).smul_vectorMeasure _), VectorMeasure.integral_smul_vectorMeasure,
      smul_eq_mul]
  have hDc : ∀ j, Continuous fun x => coordDeriv Φ j x := fun j =>
    (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDb : ∀ j, ∃ B, ∀ x, ‖coordDeriv Φ j x‖ ≤ B := fun j => by
    obtain ⟨B, hB⟩ := (hDc j).norm.bounded_above_of_compact_support
      (hc.fderiv_apply ℝ (EuclideanSpace.single j (1 : ℝ))).norm
    exact ⟨B, fun x => by simpa using hB x⟩
  have hui : ∀ i, Integrable (fun x => (u x).ofLp i) (volume.restrict Ω) := fun i =>
    (EuclideanSpace.proj i : E d →L[ℝ] ℝ).integrable_comp hu
  have hI : ∀ i j, Integrable (fun x => ((u x).ofLp i * coordDeriv Φ j x +
      (u x).ofLp j * coordDeriv Φ i x) / 2) (volume.restrict Ω) := fun i j => by
    obtain ⟨Bi, hBi⟩ := hDb i
    obtain ⟨Bj, hBj⟩ := hDb j
    exact (((hui i).mul_bdd (hDc j).aestronglyMeasurable (c := Bj)
      (ae_of_all _ hBj)).add ((hui j).mul_bdd (hDc i).aestronglyMeasurable (c := Bi)
      (ae_of_all _ hBi))).div_const 2
  have E1 : ∫ x in Ω, ⟪α, u x⟫ * fderiv ℝ Φ x α = ∑ i, ∑ j, α i * α j *
      ∫ x in Ω, (u x i * coordDeriv Φ j x + u x j * coordDeriv Φ i x) / 2 := by
    simp_rw [← integral_const_mul]
    have e : ∀ i : Fin d, ∑ j : Fin d, ∫ x in Ω, α.ofLp i * α.ofLp j * (((u x).ofLp i *
        coordDeriv Φ j x + (u x).ofLp j * coordDeriv Φ i x) / 2) =
        ∫ x in Ω, ∑ j : Fin d, α.ofLp i * α.ofLp j * (((u x).ofLp i * coordDeriv Φ j x +
          (u x).ofLp j * coordDeriv Φ i x) / 2) := fun i =>
      (integral_finsetSum _ fun j _ => (hI i j).const_mul _).symm
    simp_rw [e]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      (hI i j).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have h1 : ⟪α, u x⟫ = ∑ i, α.ofLp i * (u x).ofLp i := by
      simp [PiLp.inner_apply, mul_comm]
    have h2 : fderiv ℝ Φ x α = ∑ j, α.ofLp j * coordDeriv Φ j x :=
      clm_apply_eq_sum_coord (fderiv ℝ Φ x) α
    rw [h1, h2, sum_mul_sum_symm]
  rw [E1, E2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Polarization at four directions -/

/-- The quadratic form `w ↦ ∑ᵢⱼ wᵢ wⱼ Bᵢⱼ`. -/
def quadForm {d : ℕ} (B : Fin d → Fin d → ℝ) (w : E d) : ℝ := ∑ i, ∑ j, w i * w j * B i j

/-- **Polarization from four points.** For a symmetric array `B` and vectors `x`, `y`,
`8 t² ∑ₖₗ xₖ yₗ Bₖₗ = Q(w₀ + t(x + y)) + Q(w₀ - t(x + y)) - Q(w₀ + t(x - y)) - Q(w₀ - t(x - y))`. -/
theorem polarization {d : ℕ} (B : Fin d → Fin d → ℝ) (hB : ∀ i j, B i j = B j i)
    (w₀ x y : E d) (t : ℝ) :
    8 * t ^ 2 * ∑ k, ∑ l, x k * y l * B k l =
      quadForm B (w₀ + t • (x + y)) + quadForm B (w₀ - t • (x + y)) -
        quadForm B (w₀ + t • (x - y)) - quadForm B (w₀ - t • (x - y)) := by
  unfold quadForm
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have h1 : ∀ k l : Fin d, (w₀ + t • (x + y)) k * (w₀ + t • (x + y)) l * B k l +
      (w₀ - t • (x + y)) k * (w₀ - t • (x + y)) l * B k l -
      (w₀ + t • (x - y)) k * (w₀ + t • (x - y)) l * B k l -
      (w₀ - t • (x - y)) k * (w₀ - t • (x - y)) l * B k l =
      4 * t ^ 2 * (x k * y l) * B k l + 4 * t ^ 2 * (y k * x l) * B k l := by
    intro k l
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => h1 k l]
  simp only [Finset.sum_add_distrib]
  have hsw : ∑ k, ∑ l, 4 * t ^ 2 * (y k * x l) * B k l =
      ∑ k, ∑ l, 4 * t ^ 2 * (x k * y l) * B k l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hB l k]
    ring
  rw [hsw, ← two_mul]
  have hk : ∀ k, ∑ l, 4 * t ^ 2 * (x k * y l) * B k l = 4 * t ^ 2 * ∑ l, x k * y l * B k l :=
    fun k => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hk]
  rw [← Finset.mul_sum]
  ring

/-- `∑ₖₗ (eᵢ)ₖ (eⱼ)ₗ Bₖₗ = Bᵢⱼ`. -/
theorem sum_single_single {d : ℕ} (B : Fin d → Fin d → ℝ) (i j : Fin d) :
    ∑ k, ∑ l, (EuclideanSpace.single i (1 : ℝ) : E d) k *
        (EuclideanSpace.single j (1 : ℝ) : E d) l *
      B k l = B i j := by
  simp [PiLp.single_apply]

end Expand

/-! ### The directional formula in the graph variable and ambient coordinates -/

section Chart

variable {n : ℕ}

/-- **Green's formula (1.12) in the graph variable, in ambient coordinates.** Let `U` have symmetric
gradient `ε` on the region above the graph of the chart `c` and vanish off a ball, `α` be a
transversal chart direction and `g` the trace of `⟨α, U⟩` along `α`. Then for every `Φ` smooth with
compact support,
`∫ ⟨α, U⟩ ∂_αΦ + ∫ Φ d(αᵀεα) = - ∫ ĝ(y) Φ(a y, y) (α₀ - Da(y) α') dy`. -/
theorem HasBDDerivative.green_ambient (c : LipschitzChart n) {U : E (n + 1) → E (n + 1)}
    {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))}
    (hε : HasBDDerivative (chartRegion c) U ε) (hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0)
    {α : ℝ × E n} (hα : 0 < α.1) (htrans : c.lip * ‖dirSlope α‖₊ < 1) {g : E n → ℝ}
    (hg : IsDirTrace (hε.traceDataDir c (isOpen_chartRegion c)
      (chartEquiv_preimage_chartRegion c) hU0 hα htrans) g)
    {Φ : E (n + 1) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) :
    (∫ x in chartRegion c, ⟪chartVec c α, U x⟫ * fderiv ℝ Φ x (chartVec c α)) +
        jordanIntegral (directionalMeasure ε (chartVec c α)) Φ =
      - ∫ y, graphTrace c.graph α g y * Φ (chartEquiv c (c.graph y, y)) *
        graphWeight c.graph α y := by
  set h := hε.traceDataDir c (isOpen_chartRegion c) (chartEquiv_preimage_chartRegion c) hU0 hα
    htrans with hh
  set e := chartEquiv c with he
  set w := chartVec c α with hw
  set R := aboveGraph c.graph with hR
  have hmp : MeasurePreserving e (volume : Measure (ℝ × E n)) volume :=
    measurePreserving_chartEquiv c
  have hφs : ContDiff ℝ ∞ (fun q => Φ (e q)) := hΦ.comp (contDiff_chartEquiv c)
  have hφc : HasCompactSupport (fun q => Φ (e q)) := hΦc.comp_homeomorph (chartHomeo c)
  have key := h.green_graph hg hφs hφc
  obtain ⟨B, hB⟩ := hΦ.continuous.norm.bounded_above_of_compact_support hΦc.norm
  have hΦb : ∀ x, |Φ x| ≤ B := fun x => by simpa using hB x
  have hmemR : ∀ p, e p ∈ chartRegion c ↔ p ∈ R := fun p => by
    simp [chartRegion, hR, he]
  have hder : ∀ p, fderiv ℝ (fun q => Φ (e q)) p α = fderiv ℝ Φ (e p) w := fun p =>
    fderiv_chartEquiv_comp c hΦ p α
  have hint : ∫ p, (R.indicator fun p => ⟪w, U (e p)⟫) p * fderiv ℝ (fun q => Φ (e q)) p α =
      ∫ x in chartRegion c, ⟪w, U x⟫ * fderiv ℝ Φ x w := by
    rw [← integral_indicator (isOpen_chartRegion c).measurableSet]
    have := hmp.integral_comp' (fun x => (chartRegion c).indicator
      (fun x => ⟪w, U x⟫ * fderiv ℝ Φ x w) x)
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ R
    · rw [indicator_of_mem hp, indicator_of_mem ((hmemR p).2 hp), hder p]
    · rw [indicator_of_notMem hp, indicator_of_notMem (fun h' => hp ((hmemR p).1 h'))]
      simp
  have hjor : jordanIntegral ((directionalMeasure ε w).map e.symm) (fun q => Φ (e q)) =
      jordanIntegral (directionalMeasure ε w) Φ := by
    rw [jordanIntegral_map_equiv' (directionalMeasure ε w) e.symm
      (hφs.continuous.measurable) (B := B) (fun q => hΦb _)]
    refine congrArg (jordanIntegral (directionalMeasure ε w)) (funext fun x => ?_)
    simp
  rw [hint, hjor] at key
  exact key

/-- The unnormalized normal `(1, -∇a(y))` of the graph of the chart, in ambient coordinates; the
outward normal of the region above the graph is `- chartNormal c y / √(1 + |∇a|²)`. -/
def chartNormal (c : LipschitzChart n) (y : E n) : E (n + 1) :=
  chartVec c (1, -(gradient c.graph y))

theorem inner_chartNormal (c : LipschitzChart n) (y : E n) (α : ℝ × E n) :
    ⟪chartNormal c y, chartVec c α⟫ = graphWeight c.graph α y := by
  unfold chartNormal chartVec graphWeight
  rw [LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply]
  simp [inner_neg_left, InnerProductSpace.toDual_symm_apply, gradient]
  ring

theorem chartVec_add (c : LipschitzChart n) (α β : ℝ × E n) :
    chartVec c (α + β) = chartVec c α + chartVec c β := by
  unfold chartVec
  rw [WithLp.toLp_add, map_add]

theorem chartVec_smul (c : LipschitzChart n) (t : ℝ) (α : ℝ × E n) :
    chartVec c (t • α) = t • chartVec c α := by
  unfold chartVec
  rw [WithLp.toLp_smul, map_smul]

theorem chartVec_neg (c : LipschitzChart n) (α : ℝ × E n) :
    chartVec c (-α) = -chartVec c α := by
  unfold chartVec
  rw [WithLp.toLp_neg, map_neg]

/-- The chart direction of an ambient vector. -/
def chartVecSymm (c : LipschitzChart n) (w : E (n + 1)) : ℝ × E n :=
  WithLp.ofLp (c.motion.symm.linearIsometryEquiv.symm w)

theorem chartVec_chartVecSymm (c : LipschitzChart n) (w : E (n + 1)) :
    chartVec c (chartVecSymm c w) = w := by
  unfold chartVec chartVecSymm
  simp

theorem norm_chartVecSymm_le (c : LipschitzChart n) (w : E (n + 1)) :
    ‖chartVecSymm c w‖ ≤ ‖w‖ := by
  unfold chartVecSymm
  refine (norm_le_norm_toLp _).trans ?_
  simp

/-- **A vector trace.** `γ` is the vector trace of `U` in the chart `c` when, for every transversal
chart direction `α`, the trace of `⟨α, U⟩` along `α`, read in the graph variable, is `⟨α, γ⟩`
almost everywhere. Existence of the trace along each `α` is `TraceDataDir.exists_trace`; this
asserts that the traces along the different directions are those of one vector `γ`. -/
def IsChartTrace (c : LipschitzChart n) {U : E (n + 1) → E (n + 1)}
    {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))}
    (hε : HasBDDerivative (chartRegion c) U ε) (hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0)
    (γ : E n → E (n + 1)) : Prop :=
  ∀ (α : ℝ × E n) (hα : 0 < α.1) (htrans : c.lip * ‖dirSlope α‖₊ < 1) (g : E n → ℝ),
    IsDirTrace (hε.traceDataDir c (isOpen_chartRegion c) (chartEquiv_preimage_chartRegion c) hU0
      hα htrans) g →
      graphTrace c.graph α g =ᵐ[volume] fun y => ⟪chartVec c α, γ y⟫

theorem measurable_chartNormal (c : LipschitzChart n) : Measurable (chartNormal c) := by
  unfold chartNormal chartVec
  exact c.motion.symm.linearIsometryEquiv.continuous.measurable.comp
    ((MeasurableEquiv.toLp 2 (ℝ × E n)).measurable.comp
      (measurable_const.prodMk (measurable_gradient c.graph).neg))

theorem norm_chartNormal_le (c : LipschitzChart n) (y : E n) :
    ‖chartNormal c y‖ ≤ 1 + c.lip := by
  unfold chartNormal chartVec
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
  have hg : ‖gradient c.graph y‖ ≤ c.lip := by
    rw [norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ c.lipschitz
  change √(‖(1 : ℝ)‖ ^ 2 + ‖-gradient c.graph y‖ ^ 2) ≤ 1 + c.lip
  simp only [norm_neg, norm_one]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg (gradient c.graph y)]

theorem transversal_of_norm_lt {C : ℝ≥0} {α : ℝ × E n} (hα : 0 < α.1)
    (h : (C : ℝ) * ‖α.2‖ < α.1) : C * ‖dirSlope α‖₊ < 1 := by
  have h2 : ‖dirSlope α‖ = α.1⁻¹ * ‖α.2‖ := by
    rw [dirSlope, norm_smul, norm_inv, Real.norm_of_nonneg hα.le]
  have : (C : ℝ) * ‖dirSlope α‖ < 1 := by
    rw [h2]
    calc (C : ℝ) * (α.1⁻¹ * ‖α.2‖) = α.1⁻¹ * ((C : ℝ) * ‖α.2‖) := by ring
      _ < α.1⁻¹ * α.1 := mul_lt_mul_of_pos_left h (inv_pos.2 hα)
      _ = 1 := inv_mul_cancel₀ hα.ne'
  exact_mod_cast this

/-- Directions close to the normal `(1, 0)` are transversal. -/
theorem transversal_near_normal (C : ℝ≥0) {t s : ℝ} (ht : 0 < t) (hCt : 4 * (C + 1) * t ≤ 1)
    (hs : |s| ≤ t) {z : ℝ × E n} (hz : ‖z‖ ≤ 2) :
    0 < ((1 : ℝ) + s * z.1) ∧ (C : ℝ) * ‖s • z.2‖ < (1 : ℝ) + s * z.1 := by
  have hz1 : |z.1| ≤ 2 := by
    have := (norm_fst_le z).trans hz
    rwa [Real.norm_eq_abs] at this
  have hz2 : ‖z.2‖ ≤ 2 := (norm_snd_le z).trans hz
  have hsz : |s * z.1| ≤ 2 * t := by
    rw [abs_mul]
    nlinarith [abs_nonneg s, abs_nonneg z.1]
  have hCt' : (C : ℝ) * t < 1 / 4 := by
    have : (C : ℝ) * t + t ≤ 1 / 4 := by nlinarith
    linarith
  have hC0 : (0 : ℝ) ≤ C := C.2
  have h1 : (1 : ℝ) / 2 ≤ 1 + s * z.1 := by
    have := (abs_le.1 hsz).1
    nlinarith
  refine ⟨by linarith, ?_⟩
  rw [norm_smul, Real.norm_eq_abs]
  have : (C : ℝ) * (|s| * ‖z.2‖) ≤ (C : ℝ) * (t * 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hs hz2 (norm_nonneg _) ht.le) hC0
  nlinarith

/-- **The generalized Green formula (1.6) in a Lipschitz chart.** Let `U` have symmetric gradient
`ε` on the region above the graph of the chart `c`, vanish off a ball, and have the vector trace
`γ` (`IsChartTrace`). Then for every `Φ` smooth with compact support and all components `i, j`,
`∫ ½ (Uᵢ ∂ⱼΦ + Uⱼ ∂ᵢΦ) + ∫ Φ dεᵢⱼ = - ∫ Φ(a y, y) ½ (γᵢ nⱼ + γⱼ nᵢ) dy`, where
`n = chartNormal c y`, so `n dy` is minus the outward normal times the surface measure. -/
theorem HasBDDerivative.green_chart (c : LipschitzChart n) {U : E (n + 1) → E (n + 1)}
    {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))}
    (hε : HasBDDerivative (chartRegion c) U ε) (hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0)
    {γ : E n → E (n + 1)} (hγi : Integrable γ) (hγ : IsChartTrace c hε hU0 γ)
    {Φ : E (n + 1) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) (i j : Fin (n + 1)) :
    (∫ x in chartRegion c, (U x i * coordDeriv Φ j x + U x j * coordDeriv Φ i x) / 2) +
        ∫ᵛ x, Φ x ∂• ε i j =
      - ∫ y, Φ (chartEquiv c (c.graph y, y)) *
        ((γ y i * chartNormal c y j + γ y j * chartNormal c y i) / 2) := by
  set Bm : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
    (∫ x in chartRegion c, (U x i * coordDeriv Φ j x + U x j * coordDeriv Φ i x) / 2) +
      ∫ᵛ x, Φ x ∂• ε i j with hBm
  set Bb : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
    - ∫ y, Φ (chartEquiv c (c.graph y, y)) *
      ((γ y i * chartNormal c y j + γ y j * chartNormal c y i) / 2) with hBb
  change Bm i j = Bb i j
  have hsm : ∀ i j, Bm i j = Bm j i := by
    intro i j
    simp only [hBm]
    rw [hε.2.1 i j]
    have : (fun x => (U x i * coordDeriv Φ j x + U x j * coordDeriv Φ i x) / 2) =
        fun x => (U x j * coordDeriv Φ i x + U x i * coordDeriv Φ j x) / 2 := by
      funext x; ring
    rw [this]
  have hsb : ∀ i j, Bb i j = Bb j i := by
    intro i j
    simp only [hBb]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    ring
  -- integrability of the boundary integrands
  obtain ⟨B, hB⟩ := hΦ.continuous.norm.bounded_above_of_compact_support hΦc.norm
  have hΦΓ : Continuous fun y => Φ (chartEquiv c (c.graph y, y)) :=
    hΦ.continuous.comp ((contDiff_chartEquiv c (k := 0)).continuous.comp
      (c.lipschitz.continuous.prodMk continuous_id))
  have hint : ∀ i j, Integrable fun y => Φ (chartEquiv c (c.graph y, y)) *
      ((γ y i * chartNormal c y j + γ y j * chartNormal c y i) / 2) := by
    intro i j
    have hγ' : ∀ k, Integrable fun y => γ y k := fun k =>
      (EuclideanSpace.proj k : E (n + 1) →L[ℝ] ℝ).integrable_comp hγi
    have hν : ∀ k, Measurable fun y => chartNormal c y k := fun k =>
      (EuclideanSpace.proj k : E (n + 1) →L[ℝ] ℝ).continuous.measurable.comp
        (measurable_chartNormal c)
    have hνb : ∀ k y, ‖chartNormal c y k‖ ≤ 1 + c.lip := fun k y =>
      (PiLp.norm_apply_le _ k).trans (norm_chartNormal_le c y)
    have h1 := (hγ' i).mul_bdd (hν j).aestronglyMeasurable (c := 1 + c.lip)
      (Eventually.of_forall (hνb j))
    have h2 := (hγ' j).mul_bdd (hν i).aestronglyMeasurable (c := 1 + c.lip)
      (Eventually.of_forall (hνb i))
    exact ((h1.add h2).div_const 2).bdd_mul hΦΓ.aestronglyMeasurable (c := B)
      (Eventually.of_forall fun y => by simpa using hB _)
  have hq : ∀ α : ℝ × E n, 0 < α.1 → c.lip * ‖dirSlope α‖₊ < 1 →
      quadForm Bm (chartVec c α) = quadForm Bb (chartVec c α) := by
    intro α hα htrans
    obtain ⟨g, hg⟩ := (hε.traceDataDir c (isOpen_chartRegion c)
      (chartEquiv_preimage_chartRegion c) hU0 hα htrans).exists_trace
    have h1 := hε.directional_expand (chartVec c α) hΦ hΦc
    have h2 := HasBDDerivative.green_ambient c hε hU0 hα htrans hg hΦ hΦc
    have hae := hγ α hα htrans g hg
    have e1 : quadForm Bm (chartVec c α) = - ∫ y, graphTrace c.graph α g y *
        Φ (chartEquiv c (c.graph y, y)) * graphWeight c.graph α y := by
      exact h1.symm.trans h2
    have e2 : quadForm Bb (chartVec c α) =
        - ∫ y, Φ (chartEquiv c (c.graph y, y)) *
          (⟪chartVec c α, γ y⟫ * ⟪chartNormal c y, chartVec c α⟫) := by
      have hsum : ∑ i, ∑ j, ∫ y, (chartVec c α) i * (chartVec c α) j *
          (Φ (chartEquiv c (c.graph y, y)) *
            ((γ y i * chartNormal c y j + γ y j * chartNormal c y i) / 2)) =
          ∫ y, Φ (chartEquiv c (c.graph y, y)) *
            (⟪chartVec c α, γ y⟫ * ⟪chartNormal c y, chartVec c α⟫) := by
        have e : ∀ i, ∑ j, ∫ y, (chartVec c α) i * (chartVec c α) j *
            (Φ (chartEquiv c (c.graph y, y)) *
              ((γ y i * chartNormal c y j + γ y j * chartNormal c y i) / 2)) =
            ∫ y, ∑ j, (chartVec c α) i * (chartVec c α) j *
            (Φ (chartEquiv c (c.graph y, y)) *
              ((γ y i * chartNormal c y j + γ y j * chartNormal c y i) / 2)) := fun i =>
          (integral_finsetSum _ fun j _ => (hint i j).const_mul _).symm
        simp_rw [e]
        rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
          (hint i j).const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        have h1 : ⟪chartVec c α, γ y⟫ = ∑ i, (chartVec c α) i * γ y i := by
          simp [PiLp.inner_apply, mul_comm]
        have h2 : ⟪chartNormal c y, chartVec c α⟫ = ∑ j, (chartVec c α) j * chartNormal c y j := by
          simp [PiLp.inner_apply]
        rw [h1, h2, sum_mul_sum_symm (fun i => (chartVec c α) i) (fun i => γ y i)
          (fun j => chartNormal c y j), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [← hsum]
      unfold quadForm
      simp only [hBb, mul_neg, Finset.sum_neg_distrib, integral_const_mul]
    rw [e1, e2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [inner_chartNormal, ← hy]
    ring
  -- polarization at four transversal directions
  set t : ℝ := 1 / (4 * ((c.lip : ℝ) + 1)) with ht
  have hC0 : (0 : ℝ) ≤ c.lip := c.lip.2
  have ht0 : 0 < t := by rw [ht]; positivity
  have hCt : 4 * ((c.lip : ℝ) + 1) * t ≤ 1 := by
    rw [ht]; field_simp; exact le_rfl
  set w₀ : E (n + 1) := chartVec c (1, 0) with hw₀
  have hdir : ∀ (X : E (n + 1)) (σ : ℝ), ‖X‖ ≤ 2 → |σ| ≤ t →
      quadForm Bm (w₀ + σ • X) = quadForm Bb (w₀ + σ • X) := by
    intro X σ hX hσ
    set z : ℝ × E n := chartVecSymm c X with hz
    have hzn : ‖z‖ ≤ 2 := (norm_chartVecSymm_le c X).trans hX
    have hα : (1, 0) + σ • z = ((1 + σ * z.1, σ • z.2) : ℝ × E n) := by
      ext <;> simp
    have hdirα : chartVec c ((1, 0) + σ • z) = w₀ + σ • X := by
      rw [chartVec_add, chartVec_smul, hz, chartVec_chartVecSymm]
    obtain ⟨h1, h2⟩ := transversal_near_normal c.lip ht0 hCt hσ hzn
    have h1' : 0 < ((1, 0) + σ • z : ℝ × E n).1 := by rw [hα]; exact h1
    have h2' : (c.lip : ℝ) * ‖((1, 0) + σ • z : ℝ × E n).2‖ < ((1, 0) + σ • z : ℝ × E n).1 := by
      rw [hα]; exact h2
    rw [← hdirα]
    exact hq _ h1' (transversal_of_norm_lt h1' h2')
  have hxn : ‖(EuclideanSpace.single i (1 : ℝ) : E (n + 1))‖ = 1 := by simp
  have hyn : ‖(EuclideanSpace.single j (1 : ℝ) : E (n + 1))‖ = 1 := by simp
  have hpn : ‖(EuclideanSpace.single i (1 : ℝ) : E (n + 1)) + EuclideanSpace.single j 1‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [hxn, hyn]; norm_num)
  have hmn : ‖(EuclideanSpace.single i (1 : ℝ) : E (n + 1)) - EuclideanSpace.single j 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [hxn, hyn]; norm_num)
  have hneg : |(-t)| ≤ t := by rw [abs_neg, abs_of_pos ht0]
  have hpos : |t| ≤ t := by rw [abs_of_pos ht0]
  have hsub : ∀ X : E (n + 1), w₀ - t • X = w₀ + (-t) • X := fun X => by
    rw [neg_smul, sub_eq_add_neg]
  have P1 := polarization Bm hsm w₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) t
  have P2 := polarization Bb hsb w₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) t
  rw [sum_single_single] at P1 P2
  rw [hsub, hsub, hdir _ _ hpn hpos, hdir _ _ hpn hneg, hdir _ _ hmn hpos,
    hdir _ _ hmn hneg] at P1
  rw [hsub, hsub] at P2
  have h8 : 8 * t ^ 2 * Bm i j = 8 * t ^ 2 * Bb i j := by rw [P1, P2]
  exact mul_left_cancel₀ (by positivity) h8

/-! ### The boundary side with the surface measure and the outward normal -/

/-- The unnormalized normal is minus the area element times the outward unit normal of the chart. -/
theorem areaFactor_smul_outwardNormal (c : LipschitzChart n) (y : E n) :
    areaFactor c.graph y • c.outwardNormal (chartEquiv c (c.graph y, y)) = - chartNormal c y := by
  have hpos : 0 < areaFactor c.graph y := lt_of_lt_of_le zero_lt_one (one_le_areaFactor _ _)
  have hm : c.motion (chartEquiv c (c.graph y, y)) = WithLp.toLp 2 (c.graph y, y) := by
    rw [chartEquiv_apply]; exact c.motion.apply_symm_apply _
  have hs : (c.motion (chartEquiv c (c.graph y, y))).snd = y := by rw [hm]; rfl
  have hsymm : ∀ v, c.motion.symm.linearIsometryEquiv v = c.motion.linearIsometryEquiv.symm v :=
    fun v => rfl
  unfold LipschitzChart.outwardNormal
  rw [hs]
  unfold graphNormal chartNormal chartVec
  rw [← areaFactor_eq_sqrt_gradient, map_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul,
    ← hsymm, ← map_neg]
  congr 1
  rw [← WithLp.toLp_neg]
  congr 1
  ext <;> simp

/-- **The generalized Green formula (1.6) in a Lipschitz chart, with the surface measure.** Under
the hypotheses of `green_chart`, let `c` fit `Ω` at `x₀`, let `Φ` be supported in the chart ball,
and let `Γ` be a measurable field on the ambient space whose values on the graph are the vector
trace `γ`. Then
`∫ ½ (Uᵢ ∂ⱼΦ + Uⱼ ∂ᵢΦ) + ∫ Φ dεᵢⱼ = ∫_{∂Ω} Φ ½ (Γᵢ νⱼ + Γⱼ νᵢ) dS`,
with `ν` the outward normal of the chart and `dS` the surface measure of `∂Ω`. -/
theorem HasBDDerivative.green_chart_boundary (c : LipschitzChart n) {Ω : Set (E (n + 1))}
    {x₀ : E (n + 1)} (hfit : c.Fits Ω x₀) {U : E (n + 1) → E (n + 1)}
    {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))}
    (hε : HasBDDerivative (chartRegion c) U ε) (hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0)
    {γ : E n → E (n + 1)} (hγi : Integrable γ) (hγ : IsChartTrace c hε hU0 γ)
    {Γ : E (n + 1) → E (n + 1)} (hΓm : Measurable Γ)
    (hΓ : ∀ y, Γ (chartEquiv c (c.graph y, y)) = γ y)
    {Φ : E (n + 1) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hΦB : tsupport Φ ⊆ ball x₀ c.radius) (i j : Fin (n + 1)) :
    (∫ x in chartRegion c, (U x i * coordDeriv Φ j x + U x j * coordDeriv Φ i x) / 2) +
        ∫ᵛ x, Φ x ∂• ε i j =
      ∫ x, Φ x * ((Γ x i * c.outwardNormal x j + Γ x j * c.outwardNormal x i) / 2)
        ∂Sobolev.boundaryMeasure Ω := by
  rw [HasBDDerivative.green_chart c hε hU0 hγi hγ hΦ hΦc i j]
  have hmeas : Measurable fun x => Φ x * ((Γ x i * c.outwardNormal x j +
      Γ x j * c.outwardNormal x i) / 2) := by
    have hN : ∀ k, Measurable fun x => c.outwardNormal x k := fun k =>
      (EuclideanSpace.proj k : E (n + 1) →L[ℝ] ℝ).continuous.measurable.comp
        c.measurable_outwardNormal
    have hG : ∀ k, Measurable fun x => Γ x k := fun k =>
      (EuclideanSpace.proj k : E (n + 1) →L[ℝ] ℝ).continuous.measurable.comp hΓm
    exact hΦ.continuous.measurable.mul ((((hG i).mul (hN j)).add ((hG j).mul (hN i))).div_const 2)
  rw [integral_boundaryMeasure_of_fits hfit hmeas (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hΦB h))])]
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have key := fun k => congrArg (fun v : E (n + 1) => v k)
    (areaFactor_smul_outwardNormal c y)
  have hk : ∀ k, areaFactor c.graph y * c.outwardNormal (chartEquiv c (c.graph y, y)) k =
      - chartNormal c y k := fun k => by simpa using key k
  have hc : c.motion.symm (graphPoint c.graph y) = chartEquiv c (c.graph y, y) := rfl
  rw [hc, hΓ y]
  have e : areaFactor c.graph y * (Φ (chartEquiv c (c.graph y, y)) *
      ((γ y i * c.outwardNormal (chartEquiv c (c.graph y, y)) j +
        γ y j * c.outwardNormal (chartEquiv c (c.graph y, y)) i) / 2)) =
      Φ (chartEquiv c (c.graph y, y)) * ((γ y i * (areaFactor c.graph y *
        c.outwardNormal (chartEquiv c (c.graph y, y)) j) + γ y j * (areaFactor c.graph y *
        c.outwardNormal (chartEquiv c (c.graph y, y)) i)) / 2) := by ring
  rw [e, hk, hk]
  ring

end Chart

end

end AnalysisBase.BoundedVariation
