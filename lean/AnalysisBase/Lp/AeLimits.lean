/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.DualityL1

/-!
# Almost-everywhere and `L¹` limits of bounded sequences in `Lᵖ`

This file proves four convergence results for sequences in `Lᵖ(μ)` (Brezis,
Exercises 4.16 and 4.17, and the Brezis–Lieb lemma):

* `AnalysisBase.Lp.memLp_and_weakly_tendsto_of_ae_tendsto`: for `1 < p ≤ ∞`, a sequence bounded in
  `Lᵖ` that converges almost everywhere has its limit in `Lᵖ` and converges to it against `L^q`.
* `AnalysisBase.Lp.memLp_and_weakly_tendsto_of_tendsto_L1`: for `1 < p ≤ ∞`, a sequence bounded in
  `Lᵖ` that converges in `L¹` to a measurable function has its limit in `Lᵖ` and converges to it
  against `L^q`.
* `AnalysisBase.Lp.brezisLieb`: the Brezis–Lieb lemma for `1 < p < ∞`.
* `AnalysisBase.Lp.tendsto_eLpNorm_sub_of_ae_tendsto_of_eLpNorm_tendsto`: almost-everywhere
  convergence together with convergence of `Lᵖ` norms implies strong convergence in `Lᵖ`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

/-! ### Uniform integrability and weak convergence via dense simple functions -/

/-- A sequence uniformly bounded in `Lᵖ(μ)` for `1 < p ≤ ∞` is uniformly integrable in `L¹(μ)`. -/
private lemma unifIntegrable_one_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 < p) {f : ℕ → α → ℝ} (hf : ∀ n, MemLp (f n) p μ)
    {C : ℝ} (hC : ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal C) :
    UnifIntegrable f 1 μ := by
  have hr_pos : 0 < 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp
    · have hp_real : 1 < p.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
      simp only [ENNReal.toReal_one, div_one, sub_pos]
      exact (div_lt_one (zero_lt_one.trans hp_real)).mpr hp_real
  let r : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal
  rw [UnifIntegrable]
  have h_upper : Tendsto (fun ε : ℝ≥0∞ => ENNReal.ofReal C * ε ^ r) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ≥0∞ => ε ^ r) (𝓝 0) (𝓝 0) := by
      have h := Tendsto.ennrpow_const r (tendsto_id : Tendsto id (𝓝 (0 : ℝ≥0∞)) (𝓝 0))
      rwa [ENNReal.zero_rpow_of_pos hr_pos] at h
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
    (fun _ => bot_le) (fun ε => ?_)
  refine iSup_le fun n => iSup_le fun s => iSup_le fun hs => ?_
  calc
    eLpNorm (f n) 1 (μ.restrict s)
      ≤ eLpNorm (f n) p (μ.restrict s) * (μ.restrict s Set.univ) ^ r :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le (hf n).aestronglyMeasurable.restrict
    _ ≤ ENNReal.ofReal C * ε ^ r := by
      refine mul_le_mul ((eLpNorm_mono_measure (f n) Measure.restrict_le_self).trans (hC n))
        (ENNReal.rpow_le_rpow ?_ hr_pos.le) bot_le bot_le
      simpa [Measure.restrict_apply_univ] using hs

/-- Equicontinuous pointwise convergence to `0`: if bounded linear functionals `Δ n` have uniformly
bounded operator norms, then the set of elements where `Δ n` converges to `0` is closed. -/
private lemma isClosed_setOf_tendsto_zero_of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (Δ : ℕ → E →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M) (hΔ : ∀ n, ‖Δ n‖ ≤ M) :
    IsClosed {x : E | Tendsto (fun n => Δ n x) atTop (𝓝 0)} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [Metric.mem_closure_iff] at hx
  rw [Set.mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := M + 1
  have hK_pos : 0 < K := by linarith
  obtain ⟨y, hy_mem, hy_dist⟩ := hx (ε / (2 * K)) (div_pos hε (mul_pos zero_lt_two hK_pos))
  rw [Set.mem_ofPred_eq, Metric.tendsto_atTop] at hy_mem
  obtain ⟨N, hN⟩ := hy_mem (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h_decomp : Δ n x = Δ n (x - y) + Δ n y := by
    rw [map_sub, sub_add_cancel]
  rw [dist_zero_right, Real.norm_eq_abs, h_decomp]
  have h_sub_norm : ‖x - y‖ < ε / (2 * K) := by simpa [dist_eq_norm] using hy_dist
  have h1 : |Δ n (x - y)| ≤ ε / 2 := by
    calc
      |Δ n (x - y)| = ‖Δ n (x - y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Δ n‖ * ‖x - y‖ := (Δ n).le_opNorm (x - y)
      _ ≤ K * (ε / (2 * K)) := by
        refine mul_le_mul ((hΔ n).trans (by linarith)) h_sub_norm.le (norm_nonneg _) hK_pos.le
      _ = ε / 2 := by
        have : K ≠ 0 := hK_pos.ne'
        field_simp
  have h2 : |Δ n y| < ε / 2 := by simpa [dist_zero_right, Real.norm_eq_abs] using hN n hn
  calc
    |Δ n (x - y) + Δ n y| ≤ |Δ n (x - y)| + |Δ n y| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
    _ = ε := add_halves ε

/-- If `f n` is bounded in `Lᵖ(μ)` (`1 < p < ∞`), `f₀ ∈ Lᵖ(μ)`, and `f n → f₀` in
`L¹(μ.restrict s)` on every measurable set `s` of finite measure, then `∫ f n * g → ∫ f₀ * g`
for every `g ∈ L^q(μ)`. -/
private lemma weakly_tendsto_of_tendsto_L1_on_finite {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : 1 < p)
    {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf : ∀ n, MemLp (f n) p μ) (hf₀ : MemLp f₀ p μ)
    {C : ℝ} (hC : ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal C)
    (hL1_set : ∀ s : Set α, MeasurableSet s → μ s < ∞ →
      Tendsto (fun n => eLpNorm (f n - f₀) 1 (μ.restrict s)) atTop (𝓝 0)) :
    ∀ g : α → ℝ, MemLp g q μ →
      Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ)) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have : ENNReal.HolderConjugate q p := ENNReal.HolderConjugate.symm
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  let Δ : ℕ → Lp ℝ q μ →L[ℝ] ℝ := fun n =>
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (((hf n).sub hf₀).toLp (f n - f₀))
  let M : ℝ := max C 0 + ‖hf₀.toLp f₀‖
  have hM_nonneg : 0 ≤ M := add_nonneg (le_max_right C 0) (norm_nonneg _)
  have hΔ_norm : ∀ n, ‖Δ n‖ ≤ M := by
    intro n
    have hfn_norm : ‖(hf n).toLp (f n)‖ ≤ max C 0 := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal (le_max_right C 0)
        ((hC n).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0)))
    calc
      ‖Δ n‖ ≤ ‖((hf n).sub hf₀).toLp (f n - f₀)‖ := norm_lpPairing_le _
      _ = ‖(hf n).toLp (f n) - hf₀.toLp f₀‖ := by rw [MemLp.toLp_sub]
      _ ≤ ‖(hf n).toLp (f n)‖ + ‖hf₀.toLp f₀‖ := norm_sub_le _ _
      _ ≤ max C 0 + ‖hf₀.toLp f₀‖ := add_le_add_left hfn_norm _
  have h_all : ∀ G : Lp ℝ q μ, Tendsto (fun n => Δ n G) atTop (𝓝 0) := by
    intro G
    refine Lp.induction hq_top (motive := fun G => Tendsto (fun n => Δ n G) atTop (𝓝 0))
      (fun c s hs hμs => ?_) (fun f₁ f₂ hf₁ hf₂ _ h₁ h₂ => ?_)
      (isClosed_setOf_tendsto_zero_of_norm_le Δ hM_nonneg hΔ_norm) G
    · have h_ind_eq : ∀ n, Δ n (indicatorConstLp q hs hμs.ne c) =
          ∫ x in s, (f n x - f₀ x) * c ∂μ := by
        intro n
        dsimp [Δ]
        rw [(ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral, ← integral_indicator hs]
        refine integral_congr_ae ?_
        filter_upwards [((hf n).sub hf₀).coeFn_toLp,
          indicatorConstLp_coeFn (μ := μ) (p := q) (hs := hs) (hμs := hμs.ne) (c := c)]
          with x hfx hgx
        change (((hf n).sub hf₀).toLp (f n - f₀)) x * (indicatorConstLp q hs hμs.ne c) x =
          s.indicator (fun y => (f n y - f₀ y) * c) x
        rw [hfx, hgx, Pi.sub_apply]
        by_cases hxs : x ∈ s <;> simp [hxs]
      have h_norm_le : ∀ n, ‖Δ n (indicatorConstLp q hs hμs.ne c)‖ ≤
          (eLpNorm (f n - f₀) 1 (μ.restrict s)).toReal * ‖c‖ := by
        intro n
        have : Fact (μ s < ∞) := ⟨hμs⟩
        have h_mem1 : MemLp (f n - f₀) 1 (μ.restrict s) :=
          (((hf n).sub hf₀).restrict s).mono_exponent hp.le
        have h_eLp : (eLpNorm (f n - f₀) 1 (μ.restrict s)).toReal =
            ∫ x in s, ‖(f n - f₀) x‖ ∂μ := by
          rw [h_mem1.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
          simp only [ENNReal.toReal_one, inv_one, Real.rpow_one]
          exact ENNReal.toReal_ofReal (integral_nonneg fun x => norm_nonneg _)
        rw [h_ind_eq n, h_eLp, ← integral_mul_const]
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change ‖(f n x - f₀ x) * c‖ = ‖(f n - f₀) x‖ * ‖c‖
        rw [norm_mul, Pi.sub_apply]
      have h_tendsto_toReal :
          Tendsto (fun n => (eLpNorm (f n - f₀) 1 (μ.restrict s)).toReal * ‖c‖) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n => (eLpNorm (f n - f₀) 1 (μ.restrict s)).toReal) atTop (𝓝 0) := by
          have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hL1_set s hs hμs)
          simpa [Function.comp_def] using h
        simpa using h0.mul_const ‖c‖
      exact squeeze_zero_norm h_norm_le h_tendsto_toReal
    · simpa [MemLp.toLp_add, map_add] using h₁.add h₂
  intro g hg
  let G : Lp ℝ q μ := hg.toLp g
  have h_eq : ∀ n, ∫ x, f n x * g x ∂μ = (∫ x, f₀ x * g x ∂μ) + Δ n G := by
    intro n
    have h1 : (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q ((hf n).toLp (f n)) G =
        ∫ x, f n x * g x ∂μ := by
      rw [(ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
      change ((hf n).toLp (f n)) x * G x = f n x * g x
      rw [hfx, hgx]
    have h2 : (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hf₀.toLp f₀) G =
        ∫ x, f₀ x * g x ∂μ := by
      rw [(ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hf₀.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
      change (hf₀.toLp f₀) x * G x = f₀ x * g x
      rw [hfx, hgx]
    have hΔG : Δ n G = (∫ x, f n x * g x ∂μ) - (∫ x, f₀ x * g x ∂μ) := by
      dsimp [Δ]
      rw [MemLp.toLp_sub (hf n) hf₀, map_sub, sub_apply, h1, h2]
    linarith
  simp_rw [h_eq]
  simpa using tendsto_const_nhds.add (h_all G)

/-- **Bounded and almost everywhere convergent implies weakly convergent.** For `1 < p ≤ ∞`, a
sequence bounded in `Lᵖ` that converges almost everywhere has its limit in `Lᵖ`, and converges
to it against `L^q`. -/
theorem memLp_and_weakly_tendsto_of_ae_tendsto {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : 1 < p)
    {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf : ∀ n, MemLp (f n) p μ)
    (hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    MemLp f₀ p μ ∧ ∀ g : α → ℝ, MemLp g q μ →
      Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ)) := by
  obtain ⟨C, hC⟩ := hbdd
  have hf₀_meas : AEStronglyMeasurable f₀ μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) hae
  have hf₀_le : eLpNorm f₀ p μ ≤ ENNReal.ofReal C :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hC)
      (fun n => (hf n).aestronglyMeasurable) hf₀_meas hae
  have hf₀ : MemLp f₀ p μ := hf₀_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf₀, weakly_tendsto_of_tendsto_L1_on_finite hp hf hf₀ hC ?_⟩
  have hui : UnifIntegrable f 1 μ := unifIntegrable_one_of_eLpNorm_le hp hf hC
  intro s _ hμs
  have : Fact (μ s < ∞) := ⟨hμs⟩
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hf n).aestronglyMeasurable.restrict)
    ((hf₀.restrict s).mono_exponent hp.le) (hui.restrict s) (ae_restrict_of_ae hae)

/-- **Bounded and `L¹`-convergent implies weakly convergent.** For `1 < p ≤ ∞`, a sequence bounded
in `Lᵖ` that converges in `L¹` to a measurable function has its limit in `Lᵖ`, and converges to
it against `L^q`. -/
theorem memLp_and_weakly_tendsto_of_tendsto_L1 {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : 1 < p)
    {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf : ∀ n, MemLp (f n) p μ)
    (hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal C)
    (hf₀ : AEStronglyMeasurable f₀ μ)
    (hL1 : Tendsto (fun n => eLpNorm (f n - f₀) 1 μ) atTop (𝓝 0)) :
    MemLp f₀ p μ ∧ ∀ g : α → ℝ, MemLp g q μ →
      Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ)) := by
  obtain ⟨C, hC⟩ := hbdd
  have _ := hf₀
  have h_in_meas : TendstoInMeasure μ f atTop f₀ :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero ENNReal.one_ne_top hL1
  have hf₀_le : eLpNorm f₀ p μ ≤ ENNReal.ofReal C :=
    eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hC) h_in_meas
      (fun n => (hf n).aestronglyMeasurable)
  have hf₀_mem : MemLp f₀ p μ := hf₀_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf₀_mem, weakly_tendsto_of_tendsto_L1_on_finite hp hf hf₀_mem hC ?_⟩
  intro s _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
    (fun _ => bot_le) (fun n => eLpNorm_mono_measure (f n - f₀) Measure.restrict_le_self)

/-! ### The Brezis–Lieb lemma and strong convergence from norm convergence -/

/-- Auxiliary convexity inequality for `(x + y) ^ p` on `[0, ∞)` with parameter `δ > 0`. -/
private lemma add_rpow_le_of_pos {p : ℝ} (hp : 1 < p) {δ : ℝ} (hδ : 0 < δ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤
      ((1 + δ)⁻¹ * (1 + δ) ^ p) * x ^ p + ((δ / (1 + δ)) * ((1 + δ) / δ) ^ p) * y ^ p := by
  have h1δ : 0 < 1 + δ := by linarith
  let α : ℝ := (1 + δ)⁻¹
  let β : ℝ := δ / (1 + δ)
  let u : ℝ := (1 + δ) * x
  let v : ℝ := ((1 + δ) / δ) * y
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hu : u ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have hv : v ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have hαβ : α + β = 1 := by
    dsimp [α, β]
    field_simp
  have hcomb : α • u + β • v = x + y := by
    change α * u + β * v = x + y
    dsimp [α, β, u, v]
    field_simp
  have hconv := (convexOn_rpow hp.le).2 hu hv hα hβ hαβ
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have hu_pow : u ^ p = (1 + δ) ^ p * x ^ p := Real.mul_rpow h1δ.le hx
  have hv_pow : v ^ p = ((1 + δ) / δ) ^ p * y ^ p := Real.mul_rpow (by positivity) hy
  calc
    (x + y) ^ p ≤ α * u ^ p + β * v ^ p := hconv
    _ = ((1 + δ)⁻¹ * (1 + δ) ^ p) * x ^ p + ((δ / (1 + δ)) * ((1 + δ) / δ) ^ p) * y ^ p := by
      rw [hu_pow, hv_pow]
      dsimp [α, β]
      ring

/-- Scalar inequality for the Brezis–Lieb lemma: for `1 < p` and every `ε > 0`, there exists
`C ≥ 0` such that `|(|a + b| ^ p - |a| ^ p)| ≤ ε * |a| ^ p + C * |b| ^ p` for all `a, b : ℝ`. -/
private lemma exists_abs_rpow_add_sub_le {p : ℝ} (hp : 1 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ,
      |(|a + b| ^ p - |a| ^ p)| ≤ ε * |a| ^ p + C * |b| ^ p := by
  let r : ℝ → ℝ := fun δ => (1 + δ)⁻¹ * (1 + δ) ^ p - 1
  let K : ℝ → ℝ := fun δ => (δ / (1 + δ)) * ((1 + δ) / δ) ^ p
  have hr_nonneg : ∀ {δ : ℝ}, 0 < δ → 0 ≤ r δ := by
    intro δ hδ
    dsimp [r]
    have h1δ : 1 ≤ 1 + δ := by linarith
    have hpow : (1 + δ) ^ (1 : ℝ) ≤ (1 + δ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le h1δ hp.le
    rw [Real.rpow_one] at hpow
    have hmul : 1 ≤ (1 + δ)⁻¹ * (1 + δ) ^ p :=
      (le_inv_mul_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hK_nonneg : ∀ {δ : ℝ}, 0 < δ → 0 ≤ K δ := by
    intro δ hδ
    dsimp [K]
    positivity
  have h_cont : ContinuousAt (fun δ : ℝ => r δ * (1 + r 1)) 0 := by
    have h1 : ContinuousAt (fun δ : ℝ => 1 + δ) 0 := continuousAt_const.add continuousAt_id
    have h2 : (1 + (0 : ℝ)) ≠ 0 := by norm_num
    exact (((h1.inv₀ h2).mul (h1.rpow_const (Or.inl h2))).sub continuousAt_const).mul
      continuousAt_const
  have h_zero : r 0 * (1 + r 1) = 0 := by
    dsimp [r]
    simp
  rw [Metric.continuousAt_iff] at h_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := h_cont ε hε
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_dist : dist δ 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact half_lt_self hδ₀_pos
  have hr_lt : r δ * (1 + r 1) ≤ ε := by
    have h := hδ₀ hδ_dist
    rw [h_zero, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  refine ⟨r δ * K 1 + K δ, ?_, fun a b => ?_⟩
  · have := hr_nonneg hδ_pos
    have := hK_nonneg zero_lt_one
    have := hK_nonneg hδ_pos
    positivity
  · have hrδ := hr_nonneg hδ_pos
    have hr1 := hr_nonneg zero_lt_one
    have hKδ := hK_nonneg hδ_pos
    have hK1 := hK_nonneg zero_lt_one
    have ha_nonneg : 0 ≤ |a| ^ p := by positivity
    have hb_nonneg : 0 ≤ |b| ^ p := by positivity
    have hab_le : |a + b| ^ p ≤ (1 + r δ) * |a| ^ p + K δ * |b| ^ p := by
      calc
        |a + b| ^ p ≤ (|a| + |b|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by positivity)
        _ ≤ (1 + r δ) * |a| ^ p + K δ * |b| ^ p := by
          have := add_rpow_le_of_pos hp hδ_pos (abs_nonneg a) (abs_nonneg b)
          simpa [r, K] using this
    have hab_le1 : |a + b| ^ p ≤ (1 + r 1) * |a| ^ p + K 1 * |b| ^ p := by
      calc
        |a + b| ^ p ≤ (|a| + |b|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by positivity)
        _ ≤ (1 + r 1) * |a| ^ p + K 1 * |b| ^ p := by
          have := add_rpow_le_of_pos hp zero_lt_one (abs_nonneg a) (abs_nonneg b)
          simpa [r, K] using this
    have ha_le : |a| ^ p ≤ (1 + r δ) * |a + b| ^ p + K δ * |b| ^ p := by
      have h_tri : |a| ≤ |a + b| + |b| := by
        simpa [add_sub_cancel_right] using abs_add_le (a + b) (-b)
      calc
        |a| ^ p ≤ (|a + b| + |b|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) h_tri (by positivity)
        _ ≤ (1 + r δ) * |a + b| ^ p + K δ * |b| ^ p := by
          have := add_rpow_le_of_pos hp hδ_pos (abs_nonneg (a + b)) (abs_nonneg b)
          simpa [r, K] using this
    rw [abs_sub_le_iff]
    constructor
    · calc
        |a + b| ^ p - |a| ^ p ≤ r δ * |a| ^ p + K δ * |b| ^ p := by linarith
        _ ≤ (r δ * (1 + r 1)) * |a| ^ p + (r δ * K 1 + K δ) * |b| ^ p := by
          have : 0 ≤ r δ * r 1 * |a| ^ p := by positivity
          have : 0 ≤ r δ * K 1 * |b| ^ p := by positivity
          linarith
        _ ≤ ε * |a| ^ p + (r δ * K 1 + K δ) * |b| ^ p := by
          gcongr
    · calc
        |a| ^ p - |a + b| ^ p ≤ r δ * |a + b| ^ p + K δ * |b| ^ p := by linarith
        _ ≤ r δ * ((1 + r 1) * |a| ^ p + K 1 * |b| ^ p) + K δ * |b| ^ p := by
          gcongr
        _ = (r δ * (1 + r 1)) * |a| ^ p + (r δ * K 1 + K δ) * |b| ^ p := by ring
        _ ≤ ε * |a| ^ p + (r δ * K 1 + K δ) * |b| ^ p := by
          gcongr

/-- **The Brezis–Lieb lemma.** For `1 < p < ∞`, if `f n` is bounded in `Lᵖ` and converges almost
everywhere to `f₀`, then `f₀ ∈ Lᵖ` and `∫ (|f n|ᵖ - |f n - f₀|ᵖ) → ∫ |f₀|ᵖ`. -/
theorem brezisLieb {α : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ} (hp : 1 < p)
    {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ)
    (hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    MemLp f₀ (ENNReal.ofReal p) μ ∧
      Tendsto (fun n => ∫ x, (|f n x| ^ p - |f n x - f₀ x| ^ p) ∂μ) atTop
        (𝓝 (∫ x, |f₀ x| ^ p ∂μ)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hp_one_le : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨C, hC⟩ := hbdd
  have hf₀_meas : AEStronglyMeasurable f₀ μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) hae
  have hf₀_le : eLpNorm f₀ (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hC)
      (fun n => (hf n).aestronglyMeasurable) hf₀_meas hae
  have hf₀ : MemLp f₀ (ENNReal.ofReal p) μ := hf₀_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf₀, ?_⟩
  have hint_fn : ∀ n, Integrable (fun x => |f n x| ^ p) μ := by
    intro n
    simpa [Real.norm_eq_abs, hp_toReal] using (hf n).integrable_norm_rpow hp_ne_zero hp_ne_top
  have hint_sub : ∀ n, Integrable (fun x => |f n x - f₀ x| ^ p) μ := by
    intro n
    simpa [Real.norm_eq_abs, hp_toReal] using
      ((hf n).sub hf₀).integrable_norm_rpow hp_ne_zero hp_ne_top
  have hint_f₀ : Integrable (fun x => |f₀ x| ^ p) μ := by
    simpa [Real.norm_eq_abs, hp_toReal] using hf₀.integrable_norm_rpow hp_ne_zero hp_ne_top
  let B : ℝ := (2 * max C 0) ^ p
  have hB_nonneg : 0 ≤ B := by positivity
  have h_sub_int_le : ∀ n, ∫ x, |f n x - f₀ x| ^ p ∂μ ≤ B := by
    intro n
    have h_eLp_sub : eLpNorm (f n - f₀) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2 * max C 0) := by
      calc
        eLpNorm (f n - f₀) (ENNReal.ofReal p) μ
          ≤ eLpNorm (f n) (ENNReal.ofReal p) μ + eLpNorm f₀ (ENNReal.ofReal p) μ :=
            eLpNorm_sub_le hp_one_le
        _ ≤ ENNReal.ofReal (max C 0) + ENNReal.ofReal (max C 0) := by
          refine add_le_add
            ((hC n).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0)))
            (hf₀_le.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0)))
        _ = ENNReal.ofReal (2 * max C 0) := by
          rw [← ENNReal.ofReal_add (le_max_right C 0) (le_max_right C 0), two_mul]
    rw [((hf n).sub hf₀).eLpNorm_eq_integral_rpow_norm hp_ne_zero hp_ne_top] at h_eLp_sub
    simp only [Real.norm_eq_abs, hp_toReal, Pi.sub_apply] at h_eLp_sub
    have h_int_nonneg : 0 ≤ ∫ x, |f n x - f₀ x| ^ p ∂μ :=
      integral_nonneg fun x => by positivity
    have h_rpow_le : (∫ x, |f n x - f₀ x| ^ p ∂μ) ^ p⁻¹ ≤ 2 * max C 0 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_eLp_sub
    calc
      ∫ x, |f n x - f₀ x| ^ p ∂μ
        = ((∫ x, |f n x - f₀ x| ^ p ∂μ) ^ p⁻¹) ^ p := by
          rw [← Real.rpow_mul h_int_nonneg, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
      _ ≤ (2 * max C 0) ^ p :=
        Real.rpow_le_rpow (by positivity) h_rpow_le hp_pos.le
  let D : ℕ → α → ℝ := fun n x => |(|f n x| ^ p - |f n x - f₀ x| ^ p - |f₀ x| ^ p)|
  have hint_D : ∀ n, Integrable (D n) μ := fun n =>
    (((hint_fn n).sub (hint_sub n)).sub hint_f₀).norm
  have h_tendsto_D : Tendsto (fun n => ∫ x, D n x ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let ε : ℝ := η / (2 * (B + 1))
    have hε_pos : 0 < ε := div_pos hη (by positivity)
    obtain ⟨K, hK_nonneg, hK⟩ := exists_abs_rpow_add_sub_le hp hε_pos
    let W : ℕ → α → ℝ := fun n x => max (D n x - ε * |f n x - f₀ x| ^ p) 0
    have hW_meas : ∀ n, AEStronglyMeasurable (W n) μ := fun n =>
      ((hint_D n).aestronglyMeasurable.sub
        ((hint_sub n).aestronglyMeasurable.const_mul ε)).sup aestronglyMeasurable_const
    have hW_nonneg : ∀ n x, 0 ≤ W n x := fun n x => le_max_right _ _
    have hW_le : ∀ n x, ‖W n x‖ ≤ (K + 1) * |f₀ x| ^ p := by
      intro n x
      rw [Real.norm_of_nonneg (hW_nonneg n x)]
      refine max_le ?_ (by positivity)
      have h_ineq := hK (f n x - f₀ x) (f₀ x)
      rw [sub_add_cancel] at h_ineq
      have h_tri : D n x ≤ |(|f n x| ^ p - |f n x - f₀ x| ^ p)| + |f₀ x| ^ p := by
        dsimp [D]
        have h := abs_sub_le (|f n x| ^ p - |f n x - f₀ x| ^ p) 0 (|f₀ x| ^ p)
        have h_abs_f₀ : |(|f₀ x| ^ p)| = |f₀ x| ^ p := abs_of_nonneg (by positivity)
        simpa [h_abs_f₀] using h
      linarith
    have hW_ae : ∀ᵐ x ∂μ, Tendsto (fun n => W n x) atTop (𝓝 0) := by
      filter_upwards [hae] with x hx
      have h_fn : Tendsto (fun n => |f n x| ^ p) atTop (𝓝 (|f₀ x| ^ p)) :=
        hx.abs.rpow_const (Or.inr hp_pos.le)
      have h_sub : Tendsto (fun n => |f n x - f₀ x| ^ p) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n => |f n x - f₀ x|) atTop (𝓝 0) := by
          simpa using (hx.sub_const (f₀ x)).abs
        simpa [Real.zero_rpow hp_pos.ne'] using h0.rpow_const (Or.inr hp_pos.le)
      have h_D : Tendsto (fun n => D n x) atTop (𝓝 0) := by
        dsimp [D]
        simpa using ((h_fn.sub h_sub).sub_const (|f₀ x| ^ p)).abs
      have h_W := (h_D.sub (h_sub.const_mul ε)).max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa [W] using h_W
    have hW_int_tendsto : Tendsto (fun n => ∫ x, W n x ∂μ) atTop (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun x => (K + 1) * |f₀ x| ^ p)
        hW_meas (hint_f₀.const_mul (K + 1)) (fun n => Eventually.of_forall (hW_le n)) hW_ae
    rw [integral_zero, Metric.tendsto_atTop] at hW_int_tendsto
    obtain ⟨N, hN⟩ := hW_int_tendsto (η / 2) (half_pos hη)
    refine ⟨N, fun n hn => ?_⟩
    have hD_nonneg : 0 ≤ ∫ x, D n x ∂μ := integral_nonneg fun x => abs_nonneg _
    rw [dist_zero_right, Real.norm_of_nonneg hD_nonneg]
    have hW_int : Integrable (W n) μ :=
      Integrable.mono' (hint_f₀.const_mul (K + 1)) (hW_meas n) (Eventually.of_forall (hW_le n))
    have hD_le_W : ∫ x, D n x ∂μ ≤ (∫ x, W n x ∂μ) + ε * ∫ x, |f n x - f₀ x| ^ p ∂μ := by
      rw [← integral_const_mul, ← integral_add hW_int ((hint_sub n).const_mul ε)]
      refine integral_mono (hint_D n) (hW_int.add ((hint_sub n).const_mul ε)) fun x => ?_
      dsimp [W]
      have : D n x - ε * |f n x - f₀ x| ^ p ≤ max (D n x - ε * |f n x - f₀ x| ^ p) 0 :=
        le_max_left _ _
      linarith
    have hW_lt : ∫ x, W n x ∂μ < η / 2 := by
      have h := hN n hn
      rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg (hW_nonneg n))] at h
      exact h
    have hεB_lt : ε * ∫ x, |f n x - f₀ x| ^ p ∂μ ≤ η / 2 := by
      calc
        ε * ∫ x, |f n x - f₀ x| ^ p ∂μ ≤ ε * B :=
          mul_le_mul_of_nonneg_left (h_sub_int_le n) hε_pos.le
        _ ≤ ε * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        _ = η / 2 := by
          dsimp [ε]
          have : B + 1 ≠ 0 := by positivity
          field_simp
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ h_tendsto_D
  intro n
  have h_sub_eq :
      (∫ x, (|f n x| ^ p - |f n x - f₀ x| ^ p) ∂μ) - (∫ x, |f₀ x| ^ p ∂μ) =
        ∫ x, (|f n x| ^ p - |f n x - f₀ x| ^ p - |f₀ x| ^ p) ∂μ :=
    (integral_sub ((hint_fn n).sub (hint_sub n)) hint_f₀).symm
  rw [h_sub_eq]
  exact norm_integral_le_integral_norm _

/-- **Almost-everywhere convergence and convergence of norms give convergence in `Lᵖ`.** For
`1 < p < ∞`, if `f n → f₀` almost everywhere in `Lᵖ` and `‖f n‖ₚ → ‖f₀‖ₚ`, then
`‖f n - f₀‖ₚ → 0`. -/
theorem tendsto_eLpNorm_sub_of_ae_tendsto_of_eLpNorm_tendsto {α : Type*}
    {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ} (hp : 1 < p) {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (hf₀ : MemLp f₀ (ENNReal.ofReal p) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    (hnorm : Tendsto (fun n => eLpNorm (f n) (ENNReal.ofReal p) μ) atTop
      (𝓝 (eLpNorm f₀ (ENNReal.ofReal p) μ))) :
    Tendsto (fun n => eLpNorm (f n - f₀) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hnorm_toReal :
      Tendsto (fun n => (eLpNorm (f n) (ENNReal.ofReal p) μ).toReal) atTop
        (𝓝 (eLpNorm f₀ (ENNReal.ofReal p) μ).toReal) :=
    (ENNReal.tendsto_toReal hf₀.eLpNorm_ne_top).comp hnorm
  have hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C := by
    obtain ⟨C, hC⟩ :=
      (Metric.isBounded_range_of_tendsto _ hnorm_toReal).exists_norm_le
    refine ⟨C, fun n => ?_⟩
    rw [← ENNReal.ofReal_toReal (hf n).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC _ (Set.mem_range_self n)))
  have hBL := (brezisLieb hp hf hbdd hae).2
  have h_rpow_eq : ∀ {g : α → ℝ}, MemLp g (ENNReal.ofReal p) μ →
      ∫ x, |g x| ^ p ∂μ = (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ p := by
    intro g hg
    have h_int_nonneg : 0 ≤ ∫ x, |g x| ^ p ∂μ := integral_nonneg fun x => by positivity
    have h_eq := hg.eLpNorm_eq_integral_rpow_norm hp_ne_zero hp_ne_top
    simp only [Real.norm_eq_abs, hp_toReal] at h_eq
    have h_toReal : (eLpNorm g (ENNReal.ofReal p) μ).toReal = (∫ x, |g x| ^ p ∂μ) ^ p⁻¹ := by
      rw [h_eq, ENNReal.toReal_ofReal (by positivity)]
    rw [h_toReal, ← Real.rpow_mul h_int_nonneg, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  have h_int_fn_tendsto :
      Tendsto (fun n => ∫ x, |f n x| ^ p ∂μ) atTop (𝓝 (∫ x, |f₀ x| ^ p ∂μ)) := by
    simp_rw [h_rpow_eq (hf _), h_rpow_eq hf₀]
    exact hnorm_toReal.rpow_const (Or.inr hp_pos.le)
  have h_int_sub_tendsto :
      Tendsto (fun n => ∫ x, |f n x - f₀ x| ^ p ∂μ) atTop (𝓝 0) := by
    have h_diff := h_int_fn_tendsto.sub hBL
    rw [sub_self] at h_diff
    refine h_diff.congr fun n => ?_
    have hint_fn : Integrable (fun x => |f n x| ^ p) μ := by
      simpa [Real.norm_eq_abs, hp_toReal] using (hf n).integrable_norm_rpow hp_ne_zero hp_ne_top
    have hint_sub : Integrable (fun x => |f n x - f₀ x| ^ p) μ := by
      simpa [Real.norm_eq_abs, hp_toReal] using
        ((hf n).sub hf₀).integrable_norm_rpow hp_ne_zero hp_ne_top
    rw [integral_sub hint_fn hint_sub]
    ring
  have h_eLp_sub_eq : ∀ n, eLpNorm (f n - f₀) (ENNReal.ofReal p) μ =
      ENNReal.ofReal ((∫ x, |f n x - f₀ x| ^ p ∂μ) ^ p⁻¹) := by
    intro n
    simpa [Real.norm_eq_abs, hp_toReal] using
      ((hf n).sub hf₀).eLpNorm_eq_integral_rpow_norm hp_ne_zero hp_ne_top
  simp_rw [h_eLp_sub_eq]
  have h_rpow_zero :
      Tendsto (fun n => (∫ x, |f n x - f₀ x| ^ p ∂μ) ^ p⁻¹) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (inv_pos.mpr hp_pos).ne'] using
      h_int_sub_tendsto.rpow_const (Or.inr (inv_nonneg.mpr hp_pos.le))
  simpa using ENNReal.tendsto_ofReal h_rpow_zero

end AnalysisBase.Lp
