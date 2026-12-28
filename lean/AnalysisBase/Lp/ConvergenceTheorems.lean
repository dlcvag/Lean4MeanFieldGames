/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Convergence theorems in `Lᵖ` (Brezis, Chapter 4)

This file proves the three fundamental convergence theorems of Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations*, Chapter 4, Sections 4.1–4.2 (printed pp. 90–94):

* `AnalysisBase.Lp.lebesgue_dominated_convergence`: Theorem 4.2 (Lebesgue dominated convergence
  theorem in `L¹`).
* `AnalysisBase.Lp.beppo_levi_monotone_convergence`: Theorem 4.1 (Beppo Levi monotone convergence
  theorem in `L¹`).
* `AnalysisBase.Lp.lp_limit_dominated_ae_subsequence`: Theorem 4.9 (existence of an almost
  everywhere convergent and `Lᵖ`-dominated subsequence for an `Lᵖ`-convergent sequence, `1 ≤ p`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Lebesgue dominated convergence theorem in `L¹`.** A sequence of integrable real-valued
functions converging almost everywhere and dominated in absolute value by an integrable function
has an integrable limit and converges to it in `L¹`. -/
theorem lebesgue_dominated_convergence {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {f : ℕ → α → ℝ} {f₀ g : α → ℝ} (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    (hdom : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ g x) :
    Integrable f₀ μ ∧ Tendsto (fun n => eLpNorm (f n - f₀) 1 μ) atTop (𝓝 0) := by
  have hdom_norm : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ g x := by
    intro n
    filter_upwards [hdom n] with x hx
    rwa [Real.norm_eq_abs]
  have hf₀_meas : AEStronglyMeasurable f₀ μ :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hf n).1) hae
  have hf₀_int : Integrable f₀ μ :=
    ⟨hf₀_meas, hasFiniteIntegral_of_dominated_convergence hg.hasFiniteIntegral hdom_norm hae⟩
  refine ⟨hf₀_int, ?_⟩
  have h_lint :=
    tendsto_lintegral_norm_of_dominated_convergence (fun n => (hf n).1) hg.hasFiniteIntegral
      hdom_norm hae
  refine h_lint.congr fun n => ?_
  change ∫⁻ a, ENNReal.ofReal ‖f n a - f₀ a‖ ∂μ = eLpNorm (f n - f₀) 1 μ
  rw [eLpNorm_one_eq_lintegral_enorm ((hf n).1.sub hf₀_meas)]
  refine lintegral_congr fun x => ?_
  exact ofReal_norm (f n x - f₀ x)

/-- **Monotone convergence theorem (Beppo Levi).** An almost-everywhere monotone increasing
sequence of integrable real-valued functions whose integrals are bounded above converges almost
everywhere and in `L¹` to an integrable function. -/
theorem beppo_levi_monotone_convergence {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {f : ℕ → α → ℝ} (hf : ∀ n, Integrable (f n) μ) (hmono : ∀ᵐ x ∂μ, Monotone fun n => f n x)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ x, f n x ∂μ ≤ C) :
    ∃ f₀ : α → ℝ, Integrable f₀ μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) ∧
      Tendsto (fun n => eLpNorm (f n - f₀) 1 μ) atTop (𝓝 0) := by
  rcases hbdd with ⟨C, hC⟩
  let g : ℕ → α → ℝ≥0∞ := fun n x => ENNReal.ofReal (f n x - f 0 x)
  let G : α → ℝ≥0∞ := fun x => ⨆ n, g n x
  have hg_meas : ∀ n, AEMeasurable (g n) μ := fun n =>
    ((hf n).sub (hf 0)).aemeasurable.ennreal_ofReal
  have hG_meas : AEMeasurable G μ := AEMeasurable.iSup hg_meas
  have hg_mono : ∀ᵐ x ∂μ, Monotone fun n => g n x := by
    filter_upwards [hmono] with x hx i j hij
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hx hij) (f 0 x))
  have hG_lint : ∫⁻ x, G x ∂μ ≤ ENNReal.ofReal (C - ∫ x, f 0 x ∂μ) := by
    rw [lintegral_iSup' hg_meas hg_mono]
    refine iSup_le fun n => ?_
    have hnonneg : 0 ≤ᵐ[μ] fun x => (f n - f 0) x := by
      filter_upwards [hmono] with x hx
      exact sub_nonneg.mpr (hx (Nat.zero_le n))
    change ∫⁻ x, ENNReal.ofReal ((f n - f 0) x) ∂μ ≤ ENNReal.ofReal (C - ∫ x, f 0 x ∂μ)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hf n).sub (hf 0)) hnonneg,
      integral_sub' (hf n) (hf 0)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC n) _)
  have hG_ne_top : ∫⁻ x, G x ∂μ ≠ ∞ :=
    (hG_lint.trans_lt ENNReal.ofReal_lt_top).ne
  have hG_ae_lt_top : ∀ᵐ x ∂μ, G x < ∞ := ae_lt_top' hG_meas hG_ne_top
  let f₀ : α → ℝ := fun x => f 0 x + (G x).toReal
  have hf₀_int : Integrable f₀ μ :=
    (hf 0).add (integrable_toReal_of_lintegral_ne_top hG_meas hG_ne_top)
  have hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)) := by
    filter_upwards [hmono, hg_mono, hG_ae_lt_top] with x hx hx_g hx_lt
    have h_tendsto_g : Tendsto (fun n => g n x) atTop (𝓝 (G x)) := tendsto_atTop_iSup hx_g
    have h_tendsto_toReal : Tendsto (fun n => (g n x).toReal) atTop (𝓝 (G x).toReal) :=
      (ENNReal.continuousAt_toReal hx_lt.ne).tendsto.comp h_tendsto_g
    have h_add : Tendsto (fun n => f 0 x + (g n x).toReal) atTop (𝓝 (f₀ x)) :=
      tendsto_const_nhds.add h_tendsto_toReal
    refine h_add.congr fun n => ?_
    have hle : f 0 x ≤ f n x := hx (Nat.zero_le n)
    simp [g, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  have hdom : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ |f 0 x| + |f₀ x| := by
    intro n
    filter_upwards [hmono, hG_ae_lt_top] with x hx hx_lt
    have hle0 : f 0 x ≤ f n x := hx (Nat.zero_le n)
    have hleG : g n x ≤ G x := le_iSup (fun k => g k x) n
    have hle_toReal : f n x - f 0 x ≤ (G x).toReal := by
      rw [← ENNReal.toReal_ofReal (sub_nonneg.mpr hle0)]
      exact ENNReal.toReal_mono hx_lt.ne hleG
    have hle_f₀ : f n x ≤ f₀ x := by
      dsimp [f₀]
      linarith
    rcases le_total 0 (f n x) with hpos | hneg
    · calc |f n x| = f n x := abs_of_nonneg hpos
        _ ≤ f₀ x := hle_f₀
        _ ≤ |f₀ x| := le_abs_self _
        _ ≤ |f 0 x| + |f₀ x| := le_add_of_nonneg_left (abs_nonneg _)
    · calc |f n x| = -f n x := abs_of_nonpos hneg
        _ ≤ -f 0 x := neg_le_neg hle0
        _ ≤ |f 0 x| := neg_le_abs _
        _ ≤ |f 0 x| + |f₀ x| := le_add_of_nonneg_right (abs_nonneg _)
  have hL1 := (lebesgue_dominated_convergence hf ((hf 0).abs.add hf₀_int.abs) hae hdom).2
  exact ⟨f₀, hf₀_int, hae, hL1⟩

/-- Extract a strictly increasing subsequence along which an `ℝ≥0∞`-valued sequence tending to `0`
is bounded by `(1 / 2) ^ k`. -/
private lemma exists_strictMono_le_half_pow {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
  have h_ev : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, u n ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ k :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k
    exact eventually_atTop.mp (hu.eventually (eventually_le_nhds hpos))
  choose N hN using h_ev
  let φ : ℕ → ℕ := fun k => Nat.recOn k (N 0) (fun j prev => max (prev + 1) (N (j + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    dsimp [φ]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_bound : ∀ k, u (φ k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    cases k with
    | zero => exact hN 0 (N 0) le_rfl
    | succ j => exact hN (j + 1) (φ (j + 1)) (le_max_right _ _)
  exact ⟨φ, hφ_mono, hφ_bound⟩

/-- **A partial converse of dominated convergence.** A sequence converging in `Lᵖ`, `1 ≤ p`, has a
subsequence converging almost everywhere and dominated by a single function in `Lᵖ`. -/
theorem lp_limit_dominated_ae_subsequence {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf : ∀ n, MemLp (f n) p μ)
    (hf₀ : MemLp f₀ p μ) (hlim : Tendsto (fun n => eLpNorm (f n - f₀) p μ) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (h : α → ℝ), StrictMono φ ∧ MemLp h p μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun k => f (φ k) x) atTop (𝓝 (f₀ x))) ∧
      ∀ k, ∀ᵐ x ∂μ, |f (φ k) x| ≤ h x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨φ, hφ_mono, hφ_bound⟩ := exists_strictMono_le_half_pow hlim
  let d : ℕ → α → ℝ := fun k x => ‖(f (φ k) - f₀) x‖
  have hd_memLp : ∀ k, MemLp (d k) p μ := fun k => ((hf (φ k)).sub hf₀).norm
  let g : ℕ → Lp ℝ p μ := fun k => (hd_memLp k).toLp (d k)
  have hg_enorm : ∀ k, ‖g k‖ₑ ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    rw [Lp.enorm_def, eLpNorm_congr_ae (hd_memLp k).coeFn_toLp]
    dsimp only [d]
    rw [eLpNorm_norm]
    · exact hφ_bound k
    · exact ((hf (φ k)).sub hf₀).aestronglyMeasurable
  have hg_tsum_ne_top : ∑' k, ‖g k‖ₑ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hg_enorm)
    rw [ENNReal.tsum_geometric]
    norm_num
  let G : Lp ℝ p μ := ∑' k, g k
  have hG_hasSum : ∀ᵐ x ∂μ, HasSum (fun k => g k x) (G x) := Lp.hasSum_coeFn_tsum hg_tsum_ne_top
  have hg_coe : ∀ᵐ x ∂μ, ∀ k, g k x = d k x :=
    ae_all_iff.mpr fun k => (hd_memLp k).coeFn_toLp
  let h : α → ℝ := fun x => |f₀ x| + |G x|
  have hh_memLp : MemLp h p μ := hf₀.abs.add (Lp.memLp G).abs
  have hae_tendsto : ∀ᵐ x ∂μ, Tendsto (fun k => f (φ k) x) atTop (𝓝 (f₀ x)) := by
    filter_upwards [hG_hasSum, hg_coe] with x hx_sum hx_coe
    have hd_sum : HasSum (fun k => d k x) (G x) := funext hx_coe ▸ hx_sum
    have hd_zero : Tendsto (fun k => d k x) atTop (𝓝 0) := hd_sum.summable.tendsto_atTop_zero
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hd_zero
  have hdom : ∀ k, ∀ᵐ x ∂μ, |f (φ k) x| ≤ h x := by
    intro k
    filter_upwards [hG_hasSum, hg_coe] with x hx_sum hx_coe
    have hd_sum : HasSum (fun j => d j x) (G x) := funext hx_coe ▸ hx_sum
    have hd_le_G : d k x ≤ G x :=
      le_hasSum hd_sum k (fun j _ => norm_nonneg _)
    calc |f (φ k) x| = |f₀ x + (f (φ k) x - f₀ x)| := by ring_nf
      _ ≤ |f₀ x| + |f (φ k) x - f₀ x| := abs_add_le _ _
      _ = |f₀ x| + d k x := by simp [d, Real.norm_eq_abs]
      _ ≤ |f₀ x| + G x := add_le_add_right hd_le_G _
      _ ≤ |f₀ x| + |G x| := add_le_add_right (le_abs_self _) _
  exact ⟨φ, h, hφ_mono, hh_memLp, hae_tendsto, hdom⟩

end AnalysisBase.Lp
