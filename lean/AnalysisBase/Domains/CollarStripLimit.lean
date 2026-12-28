/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.CollarRamp

/-!
# The strip limit `L φ = lim ε⁻¹ ∫_{S_ε} φ`

For a bounded `C²` domain `Ω` with collar `C2Collar Ω δ U`, `stripAvg Ω μ φ ε = ε⁻¹ ∫_{S_ε} φ dμ`
and `stripLimit Ω μ φ` is its limit as `ε → 0⁺` (a junk value if it does not exist).

* `tendsto_stripAvg_of_contDiff`: the limit exists for `φ` of class `C¹` on `E`, by the ramp
  identity applied to the `C¹` field `(χ φ) ∇d`, with `χ` a smooth cutoff equal to `1` on
  `{|d| ≤ δ/2}` and supported in `U`.
* `exists_stripAvg_one_bound`: `ε⁻¹ μ(S_ε)` is eventually bounded.
* `tendsto_stripAvg`: the limit exists for every continuous `φ` (uniform approximation of `φ`
  on `closure Ω` by smooth functions).
* `stripLimit` is linear and monotone, bounded by `M * stripLimit 1` if `|φ| ≤ M` on a strip, and
  vanishes when `φ` vanishes on `frontier Ω`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

namespace AnalysisBase.Domains

set_option linter.unusedSectionVars false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {Ω : Set E}

/-- The strip average `ε⁻¹ ∫_{S_ε} φ dμ`. -/
def stripAvg (Ω : Set E) (μ : Measure E) (φ : E → ℝ) (ε : ℝ) : ℝ :=
  ε⁻¹ * ∫ x in innerStrip Ω ε, φ x ∂μ

/-- The strip limit `L φ = lim_{ε → 0⁺} ε⁻¹ ∫_{S_ε} φ dμ` (junk if the limit does not exist). -/
def stripLimit (Ω : Set E) (μ : Measure E) (φ : E → ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (stripAvg Ω μ φ)

section Collar

variable [Nontrivial E] {δ : ℝ} {U : Set E} [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

theorem innerStrip_subset (h : C2Collar Ω δ U) (ε : ℝ) : innerStrip Ω ε ⊆ Ω := fun _ hx =>
  (signedDist_pos_iff h.isOpen_domain h.frontier_nonempty).1 hx.1

theorem measure_innerStrip_lt_top (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) (ε : ℝ) :
    μ (innerStrip Ω ε) < ⊤ :=
  ((hbdd.subset (innerStrip_subset h ε)).measure_lt_top)

theorem integrableOn_innerStrip (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {φ : E → ℝ}
    (hφ : Continuous φ) (ε : ℝ) : IntegrableOn φ (innerStrip Ω ε) μ :=
  (hφ.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set
    ((innerStrip_subset h ε).trans subset_closure)

/-- A `C¹` function times a `C¹` cutoff supported in `U`, times `∇d`, is a global `C¹` field. -/
theorem contDiff_smul_gradient (h : C2Collar Ω δ U) {θ : E → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hs : tsupport θ ⊆ U) : ContDiff ℝ 1 (fun x => θ x • gradient (signedDist Ω) x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hθ.contDiffAt.smul
      ((contDiffOn_gradient h.isOpen h.contDiffOn).contDiffAt (h.isOpen.mem_nhds hx))
  · have hx' : x ∉ tsupport θ := fun hh => hx (hs hh)
    have hev : (fun y => θ y • gradient (signedDist Ω) y) =ᶠ[𝓝 x] fun _ => (0 : E) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- **The strip limit exists for `C¹` functions.** -/
theorem tendsto_stripAvg_of_contDiff (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∃ l, Tendsto (stripAvg Ω μ φ) (𝓝[>] 0) (𝓝 l) := by
  have hcont : Continuous (signedDist Ω) := (signedDist_lipschitz Ω).continuous
  have hK : IsCompact {x | |signedDist Ω x| ≤ δ / 2} :=
    h.isCompact_collar.of_isClosed_subset (isClosed_le hcont.abs continuous_const)
      fun x (hx : |signedDist Ω x| ≤ δ / 2) => show |signedDist Ω x| ≤ δ from
        hx.trans (by linarith [h.delta_pos])
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := exists_cutoff_one hK h.isOpen
    (fun x (hx : |signedDist Ω x| ≤ δ / 2) => h.collar_subset
      (show |signedDist Ω x| ≤ δ from hx.trans (by linarith [h.delta_pos])))
  have hχ' : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have hF : ContDiff ℝ 1 (fun x => (χ x * φ x) • gradient (signedDist Ω) x) :=
    contDiff_smul_gradient h (hχ'.mul hφ) (tsupport_mul_subset_left.trans hχs)
  refine ⟨-∫ x in Ω, divergence (fun x => (χ x * φ x) • gradient (signedDist Ω) x) x ∂μ, ?_⟩
  refine (tendsto_strip_integral_div (μ := μ) h hbdd hF).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (half_pos h.delta_pos)] with ε hε
  unfold stripAvg
  congr 1
  refine setIntegral_congr_fun (isOpen_innerStrip Ω ε).measurableSet fun x hx => ?_
  have hd : |signedDist Ω x| ≤ δ / 2 := by
    rw [abs_of_pos hx.1]; linarith [hx.2, hε.2]
  have hxU : x ∈ U := h.collar_subset (hd.trans (by linarith [h.delta_pos]))
  simp only [inner_smul_right, real_inner_self_eq_norm_sq, h.norm_gradient_eq_one hxU,
    hχ1 x hd]
  ring

/-- `ε⁻¹ μ(S_ε)` is eventually bounded as `ε → 0⁺`. -/
theorem exists_stripAvg_one_bound (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) :
    ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), stripAvg Ω μ (fun _ => 1) ε ≤ B := by
  obtain ⟨l, hl⟩ := tendsto_stripAvg_of_contDiff (μ := μ) h hbdd
    (contDiff_const (c := (1 : ℝ)))
  exact ⟨l + 1, (hl.eventually (Iio_mem_nhds (lt_add_one l))).mono fun ε hε => hε.le⟩

theorem stripAvg_one_nonneg {ε : ℝ} (hε : 0 < ε) : 0 ≤ stripAvg Ω μ (fun _ => 1) ε := by
  unfold stripAvg
  exact mul_nonneg (inv_nonneg.2 hε.le) (integral_nonneg fun _ => zero_le_one)

theorem stripAvg_add (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {φ ψ : E → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (ε : ℝ) :
    stripAvg Ω μ (fun x => φ x + ψ x) ε = stripAvg Ω μ φ ε + stripAvg Ω μ ψ ε := by
  unfold stripAvg
  rw [integral_add (integrableOn_innerStrip h hbdd hφ ε) (integrableOn_innerStrip h hbdd hψ ε),
    mul_add]

theorem stripAvg_sub (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {φ ψ : E → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (ε : ℝ) :
    stripAvg Ω μ (fun x => φ x - ψ x) ε = stripAvg Ω μ φ ε - stripAvg Ω μ ψ ε := by
  unfold stripAvg
  rw [integral_sub (integrableOn_innerStrip h hbdd hφ ε) (integrableOn_innerStrip h hbdd hψ ε),
    mul_sub]

theorem stripAvg_smul (c : ℝ) (φ : E → ℝ) (ε : ℝ) :
    stripAvg Ω μ (fun x => c * φ x) ε = c * stripAvg Ω μ φ ε := by
  unfold stripAvg
  rw [integral_const_mul]; ring

/-- If `|φ| ≤ M` on the strip `S_ε` then `|ε⁻¹ ∫_{S_ε} φ| ≤ M * ε⁻¹ μ(S_ε)`. -/
theorem abs_stripAvg_le (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {φ : E → ℝ} {M ε : ℝ}
    (hε : 0 < ε) (hM : ∀ x ∈ innerStrip Ω ε, |φ x| ≤ M) :
    |stripAvg Ω μ φ ε| ≤ M * stripAvg Ω μ (fun _ => 1) ε := by
  unfold stripAvg
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := μ) (measure_innerStrip_lt_top h hbdd ε)
    (f := φ) (fun x hx => by simpa [Real.norm_eq_abs] using hM x hx)
  rw [abs_mul, abs_of_pos (inv_pos.2 hε)]
  have : ∫ x in innerStrip Ω ε, (1 : ℝ) ∂μ = μ.real (innerStrip Ω ε) := by simp
  rw [this]
  calc ε⁻¹ * |∫ x in innerStrip Ω ε, φ x ∂μ| ≤ ε⁻¹ * (M * μ.real (innerStrip Ω ε)) := by
        gcongr; simpa [Real.norm_eq_abs] using h1
    _ = _ := by ring

/-- A general approximation principle on a filter. -/
theorem exists_tendsto_of_approx {l : Filter ℝ} [l.NeBot] {a : ℝ → ℝ}
    (H : ∀ η > 0, ∃ (g : ℝ → ℝ) (L : ℝ), Tendsto g l (𝓝 L) ∧ ∀ᶠ ε in l, |a ε - g ε| ≤ η) :
    ∃ L, Tendsto a l (𝓝 L) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨g, L, hg, hev⟩ := H (ε / 4) (by positivity)
  have h2 : ∀ᶠ x in l, dist (a x) L < ε / 2 := by
    filter_upwards [hev, Metric.tendsto_nhds.1 hg (ε / 4) (by positivity)] with x h1 h2
    rw [Real.dist_eq] at h2 ⊢
    rw [abs_sub_lt_iff] at h2
    rw [abs_sub_lt_iff]
    have := abs_le.1 h1
    constructor <;> linarith [this.1, this.2, h2.1, h2.2]
  refine ⟨{y | dist y L < ε / 2}, h2, fun x hx y hy => ?_⟩
  have hx' : dist x L < ε / 2 := hx
  have hy' : dist y L < ε / 2 := hy
  calc dist x y ≤ dist x L + dist y L := dist_triangle_right _ _ _
    _ < ε := by linarith

/-- Extension of a continuous function to a compactly supported one, equal to it on the compact
set `closure Ω`. -/
theorem exists_hasCompactSupport_eqOn (hbdd : Bornology.IsBounded Ω) {φ : E → ℝ}
    (hφ : Continuous φ) :
    ∃ φ' : E → ℝ, Continuous φ' ∧ HasCompactSupport φ' ∧ ∀ x ∈ closure Ω, φ' x = φ x := by
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_cutoff_one hbdd.isCompact_closure isOpen_univ
    (subset_univ _)
  refine ⟨fun x => χ x * φ x, (hχ.continuous).mul hφ, hχc.mul_right, fun x hx => ?_⟩
  simp [hχ1 x hx]

/-- **The strip limit exists for continuous functions.** -/
theorem tendsto_stripAvg (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {φ : E → ℝ}
    (hφ : Continuous φ) : ∃ l, Tendsto (stripAvg Ω μ φ) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨B, hB⟩ := exists_stripAvg_one_bound (μ := μ) h hbdd
  obtain ⟨φ', hφ'c, hφ'k, hφ'eq⟩ := exists_hasCompactSupport_eqOn hbdd hφ
  have hunif : UniformContinuous φ' := hφ'k.uniformContinuous_of_continuous hφ'c
  have : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
  refine exists_tendsto_of_approx fun η hη => ?_
  have hη' : 0 < η / (|B| + 1) := by positivity
  obtain ⟨g, hg, hgd⟩ := hunif.exists_contDiff_dist_le hη'
  obtain ⟨L, hL⟩ := tendsto_stripAvg_of_contDiff (μ := μ) h hbdd
    (hg.of_le (by exact_mod_cast le_top))
  refine ⟨stripAvg Ω μ g, L, hL, ?_⟩
  filter_upwards [hB, self_mem_nhdsWithin] with ε hεB (hε : 0 < ε)
  have hsub := stripAvg_sub (μ := μ) h hbdd hφ hg.continuous ε
  rw [← hsub]
  have h1 := abs_stripAvg_le (μ := μ) h hbdd (φ := fun x => φ x - g x) (M := η / (|B| + 1)) hε
    (fun x hx => by
      have := hgd x
      rw [Real.dist_eq] at this
      have e : φ x = φ' x := (hφ'eq x (subset_closure (innerStrip_subset h ε hx))).symm
      show |φ x - g x| ≤ _
      rw [e, abs_sub_comm]; exact this.le)
  refine h1.trans ?_
  have hnn := stripAvg_one_nonneg (Ω := Ω) (μ := μ) hε
  calc η / (|B| + 1) * stripAvg Ω μ (fun _ => 1) ε
      ≤ η / (|B| + 1) * (|B| + 1) := by
        gcongr
        linarith [le_abs_self B]
    _ = η := by field_simp

theorem tendsto_stripLimit (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {φ : E → ℝ}
    (hφ : Continuous φ) : Tendsto (stripAvg Ω μ φ) (𝓝[>] 0) (𝓝 (stripLimit Ω μ φ)) :=
  tendsto_nhds_limUnder (tendsto_stripAvg h hbdd hφ)

theorem stripLimit_add (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {φ ψ : E → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    stripLimit Ω μ (fun x => φ x + ψ x) = stripLimit Ω μ φ + stripLimit Ω μ ψ := by
  refine tendsto_nhds_unique (tendsto_stripLimit h hbdd (hφ.add hψ)) ?_
  have := (tendsto_stripLimit (μ := μ) h hbdd hφ).add (tendsto_stripLimit (μ := μ) h hbdd hψ)
  refine this.congr' ?_
  filter_upwards with ε
  exact (stripAvg_add h hbdd hφ hψ ε).symm

theorem stripLimit_smul (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) (c : ℝ) {φ : E → ℝ}
    (hφ : Continuous φ) : stripLimit Ω μ (fun x => c * φ x) = c * stripLimit Ω μ φ := by
  refine tendsto_nhds_unique (tendsto_stripLimit h hbdd (continuous_const.mul hφ)) ?_
  have := (tendsto_stripLimit (μ := μ) h hbdd hφ).const_mul c
  exact this.congr' (Eventually.of_forall fun ε => (stripAvg_smul c φ ε).symm)

theorem stripLimit_nonneg (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {φ : E → ℝ}
    (hφ : Continuous φ) (hnn : ∀ x, 0 ≤ φ x) : 0 ≤ stripLimit Ω μ φ := by
  refine ge_of_tendsto (tendsto_stripLimit h hbdd hφ) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact mul_nonneg (inv_nonneg.2 hε.le) (setIntegral_nonneg (isOpen_innerStrip Ω ε).measurableSet
    fun x _ => hnn x)

/-- **Strip bound.**  If `|φ| ≤ M` on a strip `S_r` then `|L φ| ≤ M * L 1`. -/
theorem abs_stripLimit_le (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {φ : E → ℝ}
    (hφ : Continuous φ) {M r : ℝ} (hr : 0 < r) (hM : ∀ x ∈ innerStrip Ω r, |φ x| ≤ M) :
    |stripLimit Ω μ φ| ≤ M * stripLimit Ω μ (fun _ => 1) := by
  have h1 := (tendsto_stripLimit (μ := μ) h hbdd hφ).abs
  have h2 := (tendsto_stripLimit (μ := μ) h hbdd (continuous_const (y := (1 : ℝ)))).const_mul M
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with ε hε
  refine abs_stripAvg_le h hbdd hε.1 fun x hx => hM x ⟨hx.1, hx.2.trans_le hε.2⟩

/-- **`L φ` depends only on `φ` along the boundary:** it vanishes if `φ = 0` on `frontier Ω`. -/
theorem stripLimit_eq_zero_of_eqOn_frontier (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    {φ : E → ℝ} (hφ : Continuous φ) (h0 : ∀ x ∈ frontier Ω, φ x = 0) :
    stripLimit Ω μ φ = 0 := by
  have hneg : ∀ η > 0, |stripLimit Ω μ φ| ≤ η * stripLimit Ω μ (fun _ => 1) := by
    intro η hη
    have hW : IsOpen {x | |φ x| < η} := isOpen_lt hφ.abs continuous_const
    obtain ⟨r, hr, hsub⟩ := h.isCompact_frontier.exists_cthickening_subset_open hW
      (fun x hx => by
        show |φ x| < η
        rw [h0 x hx, abs_zero]; exact hη)
    refine abs_stripLimit_le h hbdd hφ hr fun x hx => ?_
    have : x ∈ cthickening r (frontier Ω) := by
      obtain ⟨y, hy, hxy⟩ := h.isCompact_frontier.exists_infDist_eq_dist h.frontier_nonempty x
      refine mem_cthickening_of_dist_le x y r _ hy ?_
      rw [← hxy, ← abs_signedDist, abs_of_pos hx.1]; exact hx.2.le
    exact (hsub this : x ∈ {x | |φ x| < η}).le
  have hL1 : 0 ≤ stripLimit Ω μ (fun _ => (1 : ℝ)) :=
    stripLimit_nonneg h hbdd continuous_const fun _ => zero_le_one
  by_contra hne
  have hpos : 0 < |stripLimit Ω μ φ| := abs_pos.2 hne
  have := hneg (|stripLimit Ω μ φ| / (2 * (stripLimit Ω μ (fun _ => (1 : ℝ)) + 1)))
    (by positivity)
  set A := |stripLimit Ω μ φ|
  set L1 := stripLimit Ω μ (fun _ => (1 : ℝ))
  have h3 : A / (2 * (L1 + 1)) * L1 ≤ A / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

end Collar

end

end AnalysisBase.Domains
