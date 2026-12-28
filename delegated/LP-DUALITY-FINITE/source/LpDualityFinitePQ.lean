import LpSpaces.LpDualityRN
import LpSpaces.LpDualityRNConstruction

/-!
# Lp Duality on Finite-Measure Sets: Unified Riesz for `1 < p < ∞`

This module ties together the three preceding duality modules into a
single unconditional Riesz representation theorem for
`Lp(Ω) →L[ℝ] ℝ` on finite-measure `Ω ⊆ ℝ^d`, `1 < p < ∞`.

## Strategy

* Part A (`LpDualityFinite.lean`) covers `1 < p ≤ 2` unconditionally
  via the L²-restriction shortcut.
* Part B (`LpDualityRN.lean`) handles `2 ≤ p < ∞` **conditional on**
  an L¹ representer `g` already satisfying `φ h = ∫ h · g` for every
  `h ∈ L^p(Ω)`.
* The construction (`LpDualityRNConstruction.lean`) builds an L¹
  representer of `φ` *on indicators* via signed measures and
  Radon–Nikodym, and the `phi_simpleFunc_eq_integral` lemma extends
  the identity to all `Lp.simpleFunc` elements.

The remaining gap closed here:

1. **Bounded-Lp extension** (`phi_eq_integral_of_bounded_simple_hyp`).
   Given the simple-function identity, the identity extends to any
   bounded `h ∈ L^p(Ω)` via `approxOn` (range-bounded simple
   approximation) plus DCT (dominator `‖h‖_∞ · |g|`, integrable since
   `g ∈ L¹`).

2. **Unconditional Part B** (`exists_representer_norm_eq_of_two_le_p`).
   Combines the bounded-Lp extension applied to the truncated
   saturator (Part B's only use of `hrepr`) with the existing
   conditional Part B theorem and the L¹ construction.

3. **Unified Riesz** (`exists_representer_norm_eq`). Dispatches on
   `p ≤ 2` (Part A) vs `p ≥ 2` (Part B).
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace LpSpaces

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace LpDualityFinitePQ

/-! ## Step 1 — Bounded-Lp extension

Given the simple-function identity, the integral identity extends
to any `h ∈ L^p(Ω)` that is bounded a.e. The argument:

* A measurable representative `h_meas` of `h` is bounded by `M` a.e.
* `MeasureTheory.SimpleFunc.approxOn` with target set `closedBall 0 M`
  produces simple functions `sn` with range in `closedBall 0 M`
  (hence bounded by `M`) that converge a.e. to `h_meas` (where `h_meas ∈
  closedBall 0 M`, i.e. a.e.) and in `L^p` (by
  `tendsto_approxOn_Lp_eLpNorm`).
* `φ (toLp sn) = ∫ sn · g` from the simple-fn hypothesis.
* `φ (toLp sn) → φ h` by Lp continuity.
* `∫ sn · g → ∫ h · g` by DCT (dominator `M · |g|`, integrable
  since `g ∈ L¹`).
-/

/-- **Bounded-Lp extension of the simple-function identity.**
If `φ s = ∫ s · g` for every `s : Lp.simpleFunc`, then the identity
extends to every bounded `h ∈ L^p(Ω)`. -/
theorem phi_eq_integral_of_bounded_simple_hyp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (g : E → ℝ)
    (hg_int : Integrable g (volume.restrict Ω))
    (hsimple : ∀ s : Lp.simpleFunc ℝ p (volume.restrict Ω),
      φ (s : LpOn (d := d) p Ω) =
        ∫ x, (s : LpOn (d := d) p Ω) x * g x ∂(volume.restrict Ω))
    (h : LpOn (d := d) p Ω) (M : ℝ) (hM_nn : 0 ≤ M)
    (hM_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖h x‖ ≤ M) :
    φ h = ∫ x, h x * g x ∂(volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  set μ : Measure E := volume.restrict Ω with hμ_def
  -- Measurable representative of `h`.
  set h_meas : E → ℝ := (Lp.aestronglyMeasurable h).mk h with hhm_def
  have hh_meas_meas : StronglyMeasurable h_meas := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk
  have hh_meas_ae : (h : E → ℝ) =ᵐ[μ] h_meas := (Lp.aestronglyMeasurable h).ae_eq_mk
  have hh_meas_memLp : MemLp h_meas p μ := (Lp.memLp h).ae_eq hh_meas_ae
  have hh_meas_bd : ∀ᵐ x ∂μ, ‖h_meas x‖ ≤ M := by
    filter_upwards [hM_bd, hh_meas_ae] with x hx hae
    rw [← hae]; exact hx
  -- Target set: `closedBall 0 M`. `0 ∈ s` since `0 ≤ M`.
  set s : Set ℝ := Metric.closedBall 0 M
  have h0_mem : (0 : ℝ) ∈ s := by
    show ‖(0 : ℝ) - 0‖ ≤ M
    simp [hM_nn]
  -- Simple-function approximation `sn` with range in `s`.
  set sn : ℕ → MeasureTheory.SimpleFunc E ℝ := fun n =>
    SimpleFunc.approxOn h_meas hh_meas_meas.measurable s 0 h0_mem n
  -- Each `sn n x ∈ s`, hence `‖sn n x‖ ≤ M`.
  have hsn_bd : ∀ n x, ‖sn n x‖ ≤ M := by
    intro n x
    have hin : sn n x ∈ s := SimpleFunc.approxOn_mem hh_meas_meas.measurable h0_mem n x
    have hin' : sn n x ∈ Metric.closedBall (0 : ℝ) M := hin
    rw [Metric.mem_closedBall, dist_zero_right] at hin'
    exact hin'
  -- `MemLp` of each `sn`.
  have h0_memLp : MemLp (fun _ : E => (0 : ℝ)) p μ := memLp_const _
  have hsn_memLp : ∀ n, MemLp (⇑(sn n)) p μ := fun n =>
    SimpleFunc.memLp_approxOn hh_meas_meas.measurable hh_meas_memLp h0_mem h0_memLp n
  -- Lp.simpleFunc lifts.
  set sn_Lp : ℕ → Lp.simpleFunc ℝ p μ := fun n =>
    Lp.simpleFunc.toLp (sn n) (hsn_memLp n)
  -- a.e.-convergence: `h_meas x ∈ closure s = s` a.e. by `hh_meas_bd`.
  have h_closure : closure s = s := isClosed_closedBall.closure_eq
  have hh_meas_in_s : ∀ᵐ x ∂μ, h_meas x ∈ s := by
    filter_upwards [hh_meas_bd] with x hx
    show h_meas x ∈ Metric.closedBall 0 M
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx
  have hsn_ae_conv : ∀ᵐ x ∂μ,
      Tendsto (fun n => sn n x) atTop (𝓝 (h_meas x)) := by
    filter_upwards [hh_meas_in_s] with x hx
    apply SimpleFunc.tendsto_approxOn hh_meas_meas.measurable h0_mem
    rw [h_closure]; exact hx
  -- Lp convergence: `sn → h_meas` in Lp via Mathlib's lemma.
  have hh_meas_in_closure : ∀ᵐ x ∂μ, h_meas x ∈ closure s := by
    filter_upwards [hh_meas_in_s] with x hx; rw [h_closure]; exact hx
  have h_eLp_sub : eLpNorm (fun x => h_meas x - (0 : ℝ)) p μ < ∞ := by
    simp only [sub_zero]; exact hh_meas_memLp.2
  have hsn_Lp_conv : Tendsto
      (fun n => eLpNorm (⇑(sn n) - h_meas) p μ) atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_Lp_eLpNorm hh_meas_meas.measurable h0_mem hp_ne_top
      hh_meas_in_closure h_eLp_sub
  -- Lp convergence of sn_Lp to h.
  have h_Lp : Tendsto (fun n => (sn_Lp n : LpOn (d := d) p Ω)) atTop (𝓝 h) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    apply Filter.Tendsto.congr
      (f₁ := fun n => eLpNorm (⇑(sn n) - h_meas) p μ) ?_ hsn_Lp_conv
    intro n
    apply eLpNorm_congr_ae
    have h_coe : ((sn_Lp n : Lp.simpleFunc ℝ p μ) : LpOn (d := d) p Ω) =
        (hsn_memLp n).toLp (⇑(sn n)) :=
      Lp.simpleFunc.toLp_eq_toLp _ _
    have h1 : ⇑((sn_Lp n : Lp.simpleFunc ℝ p μ) : LpOn (d := d) p Ω) =ᵐ[μ] ⇑(sn n) := by
      rw [h_coe]; exact MemLp.coeFn_toLp _
    have h2 := Lp.coeFn_sub ((sn_Lp n : Lp.simpleFunc ℝ p μ) : LpOn (d := d) p Ω) h
    filter_upwards [h1, h2, hh_meas_ae] with x hx1 hx2 hx3
    simp only [Pi.sub_apply] at hx2 ⊢
    rw [hx1, hx3]
  -- φ continuous: φ (sn_Lp n) → φ h.
  have h_phi_lim : Tendsto (fun n => φ (sn_Lp n : LpOn (d := d) p Ω))
      atTop (𝓝 (φ h)) :=
    (φ.continuous.tendsto h).comp h_Lp
  -- ∫ sn · g → ∫ h · g via DCT.
  have h_dct : Tendsto (fun n => ∫ x, sn n x * g x ∂μ)
      atTop (𝓝 (∫ x, h x * g x ∂μ)) := by
    set bound : E → ℝ := fun x => M * |g x|
    have hbound_int : Integrable bound μ := hg_int.abs.const_mul M
    have h_pointwise_ae : ∀ᵐ x ∂μ,
        Tendsto (fun n => sn n x * g x) atTop (𝓝 (h x * g x)) := by
      filter_upwards [hsn_ae_conv, hh_meas_ae] with x hx hxh_meas
      have : Tendsto (fun n => sn n x * g x) atTop (𝓝 (h_meas x * g x)) :=
        hx.mul_const (g x)
      simpa [hxh_meas] using this
    have h_aesm : ∀ n, AEStronglyMeasurable (fun x => sn n x * g x) μ := fun n =>
      ((sn n).aestronglyMeasurable).mul hg_int.aestronglyMeasurable
    have h_bd_ae : ∀ n, ∀ᵐ x ∂μ, ‖sn n x * g x‖ ≤ bound x := by
      intro n
      filter_upwards with x
      show ‖sn n x * g x‖ ≤ M * |g x|
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hsn_bd n x) (abs_nonneg _)
    exact MeasureTheory.tendsto_integral_of_dominated_convergence bound h_aesm
      hbound_int h_bd_ae h_pointwise_ae
  -- Combine: φ sn_Lp = ∫ sn · g, take limits.
  have h_eq_each : ∀ n, φ (sn_Lp n : LpOn (d := d) p Ω) =
      ∫ x, sn n x * g x ∂μ := by
    intro n
    rw [hsimple (sn_Lp n)]
    apply integral_congr_ae
    have h_coe : ((sn_Lp n : Lp.simpleFunc ℝ p μ) : LpOn (d := d) p Ω) =
        (hsn_memLp n).toLp (sn n) :=
      Lp.simpleFunc.toLp_eq_toLp _ _
    have h1 : ⇑((sn_Lp n : Lp.simpleFunc ℝ p μ) : LpOn (d := d) p Ω) =ᵐ[μ] sn n := by
      rw [h_coe]; exact MemLp.coeFn_toLp _
    filter_upwards [h1] with x hx
    rw [hx]
  -- Take limits on both sides.
  have h_rhs : Tendsto (fun n => φ (sn_Lp n : LpOn (d := d) p Ω))
      atTop (𝓝 (∫ x, h x * g x ∂μ)) := by
    apply h_dct.congr'
    filter_upwards with n
    exact (h_eq_each n).symm
  exact tendsto_nhds_unique h_phi_lim h_rhs

/-! ## Step 2 — Unconditional Part B (`2 ≤ p < ∞`)

Combining the L¹ construction (`exists_L1_representer_indicator`),
the simple-function identity (`phi_simpleFunc_eq_integral`), the
bounded-Lp extension (Step 1), and the saturator argument
(`representer_memLq_and_norm_le`), we deliver an unconditional
finite-measure Riesz theorem for `2 ≤ p < ∞`.

Once the saturator argument lifts the L¹ representer to `g ∈ L^q`,
the map `f ↦ ∫ g·f` is continuous on `L^p` (by Hölder), so
`Lp.induction` extends the simple-function identity to all of `L^p`.
-/

/-- **Unconditional finite-measure Riesz, `2 ≤ p < ∞`.** -/
theorem exists_representer_norm_eq_of_two_le_p
    {Ω : Set E} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_gt_one : 1 < p) (hp_ge_two : 2 ≤ p) (hp_ne_top : p ≠ ∞)
    (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ) :
    ∃ g_Lq : LpOn (d := d) q Ω,
      (∀ f : LpOn (d := d) p Ω,
        φ f = ∫ x, g_Lq x * f x ∂(volume.restrict Ω))
      ∧ ‖g_Lq‖ = ‖φ‖ := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  set μ : Measure E := volume.restrict Ω with hμ_def
  -- L¹ representer (specifically `phiRepresenter`).
  set g : E → ℝ := LpDualityRNConstruction.phiRepresenter (d := d) hp_ne_top hΩ φ
  have hg_aesm : AEStronglyMeasurable g μ :=
    LpDualityRNConstruction.aestronglyMeasurable_phiRepresenter (d := d) hp_ne_top hΩ φ
  have hg_int : Integrable g μ :=
    LpDualityRNConstruction.integrable_phiRepresenter (d := d) hp_ne_top hΩ φ
  -- Simple-function identity.
  have hrepr_simple : ∀ s : Lp.simpleFunc ℝ p μ,
      φ (s : LpOn (d := d) p Ω) =
        ∫ x, (s : LpOn (d := d) p Ω) x * g x ∂μ :=
    LpDualityRNConstruction.phi_simpleFunc_eq_integral hp_ne_top hΩ φ
  -- Bounded extension (Lemma A) → bounded-fn integral identity.
  have hrepr_bdd : ∀ (h : LpOn (d := d) p Ω) (M : ℝ),
      (∀ᵐ x ∂μ, ‖h x‖ ≤ M) → φ h = ∫ x, h x * g x ∂μ := by
    intro h M hM_bd
    have hM_abs_nn : 0 ≤ |M| := abs_nonneg M
    have hM_abs_bd : ∀ᵐ x ∂μ, ‖h x‖ ≤ |M| := by
      filter_upwards [hM_bd] with x hx; exact hx.trans (le_abs_self M)
    exact phi_eq_integral_of_bounded_simple_hyp
      hp_ne_top hΩ φ g hg_int hrepr_simple h |M| hM_abs_nn hM_abs_bd
  -- Run the saturator argument to get `g_Lq ∈ L^q`.
  set g_Lq := LpDualityRN.lqRepresenterRN (d := d) p q hp_gt_one hp_ge_two
    hp_ne_top hΩ φ g hg_aesm hrepr_bdd with hg_Lq_def
  have hg_Lq_ae : (⇑g_Lq : E → ℝ) =ᵐ[μ] g :=
    LpDualityRN.lqRepresenterRN_coeFn p q hp_gt_one hp_ge_two hp_ne_top hΩ
      φ g hg_aesm hrepr_bdd
  -- The CLM `ψ := LpOn.toDual p q Ω g_Lq : f ↦ ∫ g_Lq · f`. By Hölder,
  -- continuous on L^p. We show `φ = ψ` by `Lp.induction`.
  have h_eq_clm : φ = LpOn.toDual p q Ω g_Lq := by
    apply ContinuousLinearMap.ext
    intro f
    revert f
    apply Lp.induction hp_ne_top (motive := fun f' => φ f' = LpOn.toDual p q Ω g_Lq f')
    · -- Indicator: `Lp.simpleFunc.indicatorConst p hA hμA.ne c`.
      intro c A hA hμA
      have h_lhs := hrepr_simple (Lp.simpleFunc.indicatorConst p hA hμA.ne c)
      rw [h_lhs, LpOn.toDual_apply_apply]
      apply integral_congr_ae
      filter_upwards [hg_Lq_ae] with x hx
      rw [hx]; ring
    · -- Add.
      intro a b _ _ _ ha_eq hb_eq
      rw [map_add, map_add]; linarith
    · -- Closed: φ continuous; toDual g_Lq continuous (Hölder).
      exact isClosed_eq φ.continuous (LpOn.toDual p q Ω g_Lq).continuous
  refine ⟨g_Lq, ?_, ?_⟩
  · -- Integral identity for all `f`.
    intro f
    rw [show φ f = LpOn.toDual p q Ω g_Lq f from
      congrArg (fun (ψ : LpOn (d := d) p Ω →L[ℝ] ℝ) => ψ f) h_eq_clm]
    exact LpOn.toDual_apply_apply Ω g_Lq f
  · -- Norm equality.
    apply le_antisymm
    · exact LpDualityRN.norm_lqRepresenterRN_le p q hp_gt_one hp_ge_two
        hp_ne_top hΩ φ g hg_aesm hrepr_bdd
    · rw [h_eq_clm]
      exact LpOn.norm_toDual_le Ω g_Lq

/-! ## Step 3 — Unified Riesz `1 < p < ∞`

Dispatches on `p ≤ 2` (Part A in `LpDualityFinite.lean`) vs
`2 ≤ p` (unconditional Part B above). The two halves overlap at
`p = 2`; we use `p ≤ 2` for that boundary value.
-/

/-- **Finite-measure Riesz representation theorem for `Lp(Ω)`, `1 < p < ∞`.**

For every continuous linear functional `φ : Lp(Ω) →L[ℝ] ℝ` on a
finite-measure `Ω ⊆ ℝ^d`, there is a function `g ∈ L^q(Ω)`
(conjugate exponent) representing `φ` as
`φ(f) = ∫ g·f` with `‖g‖_q = ‖φ‖`. -/
theorem exists_representer_norm_eq
    {Ω : Set E} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_gt_one : 1 < p) (hp_ne_top : p ≠ ∞)
    (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ) :
    ∃ g_Lq : LpOn (d := d) q Ω,
      (∀ f : LpOn (d := d) p Ω,
        φ f = ∫ x, g_Lq x * f x ∂(volume.restrict Ω))
      ∧ ‖g_Lq‖ = ‖φ‖ := by
  by_cases hp2 : p ≤ 2
  · exact LpDualityFinite.exists_representer_norm_eq_of_p_le_two
      p q hp_gt_one hp2 hΩ φ
  · push_neg at hp2
    exact exists_representer_norm_eq_of_two_le_p p q hp_gt_one hp2.le
      hp_ne_top hΩ φ

end LpDualityFinitePQ

end LpSpaces
