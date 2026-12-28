/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral
import AnalysisBase.Lp.DualitySigmaFinite

/-!
# Sequential Dunford–Pettis compactness and strong convergence in `L¹`

Uniform integrability and tightness give uniform approximation in `L¹` by bounded
`L²` truncations supported on sets of finite measure. Weak sequential compactness of `L²`,
a diagonal extraction, and completeness of `L¹` then give a weakly convergent subsequence.

For weak convergence combined with almost-everywhere convergence, Baire's theorem on the
weak-star dual unit ball gives a neighborhood of uniformly small evaluations. Patching bounded
tests with the signs of the sequence detects its `L¹` norm; dominated convergence keeps those
tests in the neighborhood eventually.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

private lemma eLpNorm_one_eq_ofReal_integral_abs {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ x, |f x| ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hf]
  simp only [Real.norm_eq_abs]

private lemma exists_l2_approx {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ x, |f n x| ∂μ ≤ C) (hui : UnifIntegrable f 1 μ)
    (htight : ∀ ε : ℝ, 0 < ε →
      ∃ s, MeasurableSet s ∧ μ s < ∞ ∧ ∀ n, ∫ x in sᶜ, |f n x| ∂μ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ) (u : ℕ → Lp ℝ 2 μ),
      Bornology.IsBounded (Set.range u) ∧
        ∀ n, ‖(hf n).toL1 (f n) - T (u n)‖ ≤ ε := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  have hB0 : 0 ≤ B := (integral_nonneg fun x => abs_nonneg (f 0 x)).trans (hB 0)
  have hUI : UniformIntegrable f 1 μ := ⟨hui, ⟨⟨B, hB0⟩, fun n => by
    rw [eLpNorm_one_eq_ofReal_integral_abs (hf n)]
    exact ENNReal.ofReal_le_coe.mpr (hB n)⟩⟩
  obtain ⟨C, hC⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨s, hs, hμs, htail⟩ := htight (ε / 2) (half_pos hε)
  let t : ℕ → Set α := fun n => {x | C ≤ ‖f n x‖₊}
  have ht (n : ℕ) : NullMeasurableSet (t n) μ :=
    nullMeasurableSet_le aemeasurable_const (hf n).aestronglyMeasurable.nnnorm.aemeasurable
  let v : ℕ → α → ℝ := fun n => s.indicator ((t n)ᶜ.indicator (f n))
  have hvmeas (n : ℕ) : AEStronglyMeasurable (v n) μ :=
    ((hf n).aestronglyMeasurable.indicator₀ (ht n).compl).indicator hs
  have hvbound (n : ℕ) (x : α) : ‖v n x‖ ≤ ‖s.indicator (fun _ => (C : ℝ)) x‖ := by
    by_cases hxs : x ∈ s
    · by_cases hxt : x ∈ t n
      · simp [v, hxs, hxt]
      · simp only [v, Set.indicator_of_mem hxs, Set.indicator_of_mem
          (Set.mem_compl hxt), Real.norm_eq_abs, abs_of_nonneg C.coe_nonneg]
        exact le_of_lt (by exact_mod_cast (lt_of_not_ge hxt))
    · simp [v, hxs]
  have hconst : MemLp (s.indicator (fun _ => (C : ℝ))) 2 μ :=
    memLp_indicator_const 2 hs.nullMeasurableSet _ (Or.inr hμs.ne)
  have hv (n : ℕ) : MemLp (v n) 2 μ :=
    hconst.mono (hvmeas n) (Eventually.of_forall (hvbound n))
  let u : ℕ → Lp ℝ 2 μ := fun n => (hv n).toLp (v n)
  let a : Lp ℝ 2 μ := indicatorConstLp 2 hs hμs.ne (1 : ℝ)
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1 a
  have hT (n : ℕ) : (T (u n) : α → ℝ) =ᵐ[μ] v n := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) a (u n),
      indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : ℝ)),
      (hv n).coeFn_toLp] with x h₁ h₂ h₃
    rw [show T (u n) x = a x * u n x from h₁, h₂, h₃]
    by_cases hx : x ∈ s <;> simp [v, hx]
  refine ⟨T, u, ?_, ?_⟩
  · apply (isBounded_iff_forall_norm_le).mpr
    refine ⟨‖hconst.toLp _‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hv n).coeFn_toLp, hconst.coeFn_toLp] with x hx hy
    simpa [u, hx, hy] using hvbound n x
  · intro n
    have hdecomp : f n - v n = sᶜ.indicator (f n) + s.indicator ((t n).indicator (f n)) := by
      ext x
      by_cases hsx : x ∈ s <;> by_cases htx : x ∈ t n <;> simp [v, hsx, htx]
    have he : eLpNorm (f n - v n) 1 μ ≤ ENNReal.ofReal ε := by
      rw [hdecomp]
      calc
        _ ≤ eLpNorm (sᶜ.indicator (f n)) 1 μ +
            eLpNorm (s.indicator ((t n).indicator (f n))) 1 μ := eLpNorm_add_le le_rfl
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          apply add_le_add
          · rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.compl.nullMeasurableSet,
              eLpNorm_one_eq_ofReal_integral_abs (hf n).integrableOn]
            exact ENNReal.ofReal_le_ofReal (htail n)
          · exact (eLpNorm_indicator_le _ hs.nullMeasurableSet).trans (hC n)
        _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
          congr 1
          ring
    have hcoe : ⇑((hf n).toL1 (f n) - T (u n)) =ᵐ[μ] f n - v n :=
      (Lp.coeFn_sub _ _).trans ((hf n).coeFn_toL1.sub (hT n))
    rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hε.le)
/-- **The Dunford–Pettis theorem, sequential form.** On a σ-finite measure space, a sequence that
is bounded in `L¹`, uniformly integrable, and tight has a subsequence converging weakly in `L¹`. -/
theorem exists_subseq_weakL1_tendsto {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    [SigmaFinite μ] {f : ℕ → α → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ x, |f n x| ∂μ ≤ C) (hui : UnifIntegrable f 1 μ)
    (htight : ∀ ε : ℝ, 0 < ε →
      ∃ s, MeasurableSet s ∧ μ s < ∞ ∧ ∀ n, ∫ x in sᶜ, |f n x| ∂μ ≤ ε) :
    ∃ (φ : ℕ → ℕ) (g : α → ℝ), StrictMono φ ∧ Integrable g μ ∧
      ∀ h : α → ℝ, MemLp h ∞ μ →
        Tendsto (fun k => ∫ x, f (φ k) x * h x ∂μ) atTop (𝓝 (∫ x, g x * h x ∂μ)) := by
  let δ : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  have hδpos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  choose T u hu herr using fun k => exists_l2_approx hf hbdd hui htight (hδpos k)
  obtain ⟨g, φ, hφ, hg⟩ := FunctionalAnalysis.exists_weak_subsequence_of_approximations
    (fun n => (hf n).toL1 (f n)) (fun k n => T k (u k n)) δ
    (fun k => (hδpos k).le) tendsto_one_div_add_atTop_nhds_zero_nat herr (by
      intro k σ hσ
      have hb : Bornology.IsBounded (Set.range (u k ∘ σ)) :=
        (hu k).subset (Set.range_comp_subset_range _ _)
      obtain ⟨y, τ, hτ, hy⟩ :=
        AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive
          AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace hb
      exact ⟨T k y, τ, hτ, fun F => hy (F.comp (T k))⟩)
  refine ⟨φ, g, hφ, memLp_one_iff_integrable.mp (Lp.memLp g), ?_⟩
  intro h hh
  let H : StrongDual ℝ (Lp ℝ 1 μ) :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ∞).flip (hh.toLp h)
  have hH (v : Lp ℝ 1 μ) : H v = ∫ x, v x * h x ∂μ := by
    rw [show H v = (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ∞ v (hh.toLp h) from rfl,
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral]
    exact integral_congr_ae (hh.coeFn_toLp.mono fun x hx => by simp [hx])
  have hHn (n : ℕ) : H ((hf n).toL1 (f n)) = ∫ x, f n x * h x ∂μ := by
    rw [hH]
    exact integral_congr_ae ((hf n).coeFn_toL1.mul ae_eq_rfl)
  simpa only [hHn, hH] using hg H

private lemma exists_open_uniform_bound_of_tendsto
    {X : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    {F : ℕ → X → ℝ} (hF : ∀ n, Continuous (F n))
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (U : Set X), IsOpen U ∧ U.Nonempty ∧
      ∀ n, N ≤ n → ∀ x ∈ U, |F n x| ≤ ε := by
  let S : ℕ → Set X := fun N => {x | ∀ n, N ≤ n → |F n x| ≤ ε}
  have hclosed : ∀ N, IsClosed (S N) := by
    intro N
    have heq : S N = ⋂ n, ⋂ (_ : N ≤ n), {x | |F n x| ≤ ε} := by
      ext x
      simp [S]
    rw [heq]
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_le (hF n).abs continuous_const
  have hcover : ⋃ N, S N = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have he : ∀ᶠ n in atTop, |F n x| < ε := by
      have hn := (hlim x).abs.eventually (gt_mem_nhds (by simpa only [abs_zero] using hε))
      simpa only [abs_zero] using hn
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    exact mem_iUnion.2 ⟨N, fun n hn => (hN n hn).le⟩
  obtain ⟨N, hN⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  exact ⟨N, interior (S N), isOpen_interior, hN,
    fun n hn x hx => interior_subset hx n hn⟩

private lemma exists_open_uniform_bound_dual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → X}
    (hweak : ∀ ψ : StrongDual ℝ X, Tendsto (fun n => ψ (u n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (ψ : WeakDual ℝ X) (U : Set (WeakDual ℝ X)),
      ‖ψ.toStrongDual‖ ≤ 1 ∧ IsOpen U ∧ ψ ∈ U ∧
      ∀ n, N ≤ n → ∀ χ ∈ U, ‖χ.toStrongDual‖ ≤ 1 → |χ (u n)| ≤ ε := by
  let K : Set (WeakDual ℝ X) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hc : IsCompact K := WeakDual.isCompact_closedBall 0 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have hz : (0 : WeakDual ℝ X) ∈ K := by simp [K]
  let : Nonempty K := ⟨⟨0, hz⟩⟩
  obtain ⟨N, V, hV, ⟨ψ, hψ⟩, hbound⟩ :=
    exists_open_uniform_bound_of_tendsto
      (F := fun n (χ : K) => (χ : WeakDual ℝ X) (u n))
      (fun n => (WeakDual.eval_continuous (u n)).comp continuous_subtype_val)
      (fun χ => hweak (χ : WeakDual ℝ X).toStrongDual) hε
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.1 hV
  refine ⟨N, ψ.val, U, ?_, hU, ?_, ?_⟩
  · have hm := ψ.property
    change dist ψ.val.toStrongDual 0 ≤ 1 at hm
    simpa only [dist_zero_right] using hm
  · have : ψ ∈ Subtype.val ⁻¹' U := by rwa [hUV]
    exact this
  · intro n hn χ hχ hnorm
    have hχK : χ ∈ K := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hnorm
    exact hbound n hn ⟨χ, hχK⟩ (by change (⟨χ, hχK⟩ : K) ∈ V; rw [← hUV]; exact hχ)

private lemma exists_integrable_pos {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] :
    ∃ w : α → ℝ, Measurable w ∧ Integrable w μ ∧ (∀ x, 0 < w x) := by
  obtain ⟨v, hvpos, hvm, hvi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ (by simp : (1 : ℝ≥0∞) ≠ 0)
  refine ⟨fun x => (v x : ℝ), hvm.coe_nnreal_real, ?_, fun x => hvpos x⟩
  refine ⟨hvm.coe_nnreal_real.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa using hvi.trans (by simp : (1 : ℝ≥0∞) < ∞)

private lemma lp_top_ae_norm_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (h : Lp ℝ ∞ μ) (hn : ‖h‖ ≤ 1) : ∀ᵐ x ∂μ, |h x| ≤ 1 := by
  have he := ae_le_eLpNormEssSup (f := h) (μ := μ)
  have hb : eLpNormEssSup h μ ≤ ENNReal.ofReal 1 := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable h)]
    exact (ENNReal.toReal_le_toReal (Lp.memLp h).ne ENNReal.ofReal_ne_top).mp (by
      simpa only [ENNReal.toReal_ofReal zero_le_one, Lp.norm_def] using hn)
  filter_upwards [he] with x hx
  have hb' := hx.trans hb
  simpa only [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff zero_le_one] using hb'

/-- The weak-star functional on `L¹` associated to a bounded measurable test. -/
private noncomputable def weakL1Test {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (h : α → ℝ) (hh : MemLp h ∞ μ) : WeakDual ℝ (Lp ℝ 1 μ) :=
  StrongDual.toWeakDual ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (hh.toLp h))

private lemma weakL1Test_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : MemLp h ∞ μ) (v : Lp ℝ 1 μ) :
    weakL1Test h hh v = ∫ x, v x * h x ∂μ := by
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (hh.toLp h) v = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp] with x hx
  change (hh.toLp h) x * v x = v x * h x
  rw [hx, mul_comm]

private lemma weakL1Test_toL1 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h v : α → ℝ} (hh : MemLp h ∞ μ) (hv : Integrable v μ) :
    weakL1Test h hh (hv.toL1 v) = ∫ x, v x * h x ∂μ := by
  rw [weakL1Test_apply]
  exact integral_congr_ae (hv.coeFn_toL1.mul ae_eq_rfl)

private lemma weakL1Test_norm_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : MemLp h ∞ μ) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ 1) :
    ‖(weakL1Test h hh).toStrongDual‖ ≤ 1 := by
  apply (norm_lpPairing_le (hh.toLp h)).trans
  rw [Lp.norm_def, eLpNorm_congr_ae hh.coeFn_toLp]
  apply ENNReal.toReal_le_of_le_ofReal zero_le_one
  rw [eLpNorm_exponent_top hh.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound hb

private lemma weakL1Test_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : ℕ → α → ℝ} {h₀ : α → ℝ} (hh : ∀ n, MemLp (h n) ∞ μ)
    (hh₀ : MemLp h₀ ∞ μ)
    (ht : ∀ v : α → ℝ, Integrable v μ →
      Tendsto (fun n => ∫ x, v x * h n x ∂μ) atTop (𝓝 (∫ x, v x * h₀ x ∂μ))) :
    Tendsto (fun n => weakL1Test (h n) (hh n)) atTop (𝓝 (weakL1Test h₀ hh₀)) := by
  apply tendsto_iff_forall_eval_tendsto_topDualPairing.mpr
  intro v
  change Tendsto (fun n => weakL1Test (h n) (hh n) v) atTop (𝓝 (weakL1Test h₀ hh₀ v))
  simp_rw [weakL1Test_apply]
  exact ht v (memLp_one_iff_integrable.mp (Lp.memLp v))

private lemma weakL1_zero_tendsto_dual {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {u : ℕ → α → ℝ} (hu : ∀ n, Integrable (u n) μ)
    (hweak : ∀ h : α → ℝ, MemLp h ∞ μ →
      Tendsto (fun n => ∫ x, u n x * h x ∂μ) atTop (𝓝 0)) :
    ∀ ψ : StrongDual ℝ (Lp ℝ 1 μ),
      Tendsto (fun n => ψ ((hu n).toL1 (u n))) atTop (𝓝 0) := by
  intro ψ
  obtain ⟨h, -, hrepr, -⟩ := exists_representer_of_sigmaFinite
    (p := 1) (q := ∞) (by simp) ψ
  have heq (n : ℕ) : ψ ((hu n).toL1 (u n)) = ∫ x, u n x * h x ∂μ := by
    rw [hrepr]
    apply integral_congr_ae
    filter_upwards [(hu n).coeFn_toL1] with x hx
    rw [hx, mul_comm]
  simp_rw [heq]
  exact hweak h (Lp.memLp h)

private lemma weakL1Test_representer {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] (ψ : WeakDual ℝ (Lp ℝ 1 μ)) :
    ∃ (h : Lp ℝ ∞ μ), ‖h‖ = ‖ψ.toStrongDual‖ ∧
      weakL1Test h (Lp.memLp h) = ψ := by
  obtain ⟨h, hnorm, hrepr, -⟩ := exists_representer_of_sigmaFinite
    (p := 1) (q := ∞) (by simp) ψ.toStrongDual
  refine ⟨h, hnorm, ?_⟩
  apply DFunLike.ext
  intro v
  rw [weakL1Test_apply]
  change (∫ x, v x * h x ∂μ) = ψ.toStrongDual v
  rw [hrepr]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => mul_comm _ _


private theorem exists_bounded_test_patch
    {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {u : ℕ → α → ℝ} (hu : ∀ n, Integrable (u n) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 0))
    {w : α → ℝ} (hw : Integrable w μ) (hwpos : ∀ x, 0 < w x)
    {h₀ : α → ℝ} (hh₀ : AEStronglyMeasurable h₀ μ)
    (hbound : ∀ᵐ x ∂μ, ‖h₀ x‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℕ → α → ℝ,
      (∀ n, AEStronglyMeasurable (h n) μ) ∧
      (∀ n, ∀ᵐ x ∂μ, ‖h n x‖ ≤ 1) ∧
      (∀ v : α → ℝ, Integrable v μ →
        Tendsto (fun n => ∫ x, v x * h n x ∂μ) atTop (𝓝 (∫ x, v x * h₀ x ∂μ))) ∧
      ∀ n, ∫ x, |u n x| ∂μ ≤ (∫ x, u n x * h n x ∂μ) + 2 * δ * ∫ x, w x ∂μ := by
  classical
  let s : ℕ → Set α := fun n => {x | δ * w x < |u n x|}
  let sign : ℕ → α → ℝ := fun n x => if 0 < u n x then 1 else -1
  let h : ℕ → α → ℝ := fun n => (s n).piecewise (sign n) h₀
  have hs n : NullMeasurableSet (s n) μ :=
    nullMeasurableSet_lt (hw.aestronglyMeasurable.aemeasurable.const_mul δ)
      (hu n).aestronglyMeasurable.aemeasurable.abs
  have hsign n : AEStronglyMeasurable (sign n) μ := by
    exact AEStronglyMeasurable.piecewise
      (nullMeasurableSet_lt aemeasurable_const (hu n).aestronglyMeasurable.aemeasurable)
      aestronglyMeasurable_const aestronglyMeasurable_const
  have hm n : AEStronglyMeasurable (h n) μ :=
    AEStronglyMeasurable.piecewise (hs n) (hsign n).restrict hh₀.restrict
  have hb n : ∀ᵐ x ∂μ, ‖h n x‖ ≤ 1 := by
    filter_upwards [hbound] with x hx
    dsimp [h, Set.piecewise, sign]
    split_ifs <;> simp_all
  refine ⟨h, hm, hb, ?_, ?_⟩
  · intro v hv
    apply tendsto_integral_of_dominated_convergence (fun x => |v x|)
      (fun n => hv.aestronglyMeasurable.mul (hm n)) hv.abs
    · intro n
      filter_upwards [hb n] with x hx
      simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, mul_one] using
        mul_le_mul_of_nonneg_left hx (norm_nonneg (v x))
    · filter_upwards [hae] with x hx
      have he : ∀ᶠ n in atTop, |u n x| < δ * w x :=
        hx.abs.eventually_lt_const (by simpa using mul_pos hδ (hwpos x))
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      simp [h, s, Set.piecewise, not_lt_of_ge hn.le]
  · intro n
    have hi := (hu n).mul_bdd (hm n) (hb n)
    have hle : ∀ᵐ x ∂μ, |u n x| ≤ u n x * h n x + 2 * δ * w x := by
      filter_upwards [hbound] with x hx
      rw [Real.norm_eq_abs] at hx
      by_cases hsx : x ∈ s n
      · have heq : u n x * sign n x = |u n x| := by
          dsimp [sign]
          split_ifs with hp
          · rw [mul_one, abs_of_pos hp]
          · rw [mul_neg_one, abs_of_nonpos (le_of_not_gt hp)]
        rw [show h n x = sign n x from Set.piecewise_eq_of_mem (s n) (sign n) h₀ hsx, heq]
        have : 0 ≤ 2 * δ * w x := le_of_lt (mul_pos (mul_pos (by norm_num) hδ) (hwpos x))
        linarith
      · have hsx' : |u n x| ≤ δ * w x := le_of_not_gt hsx
        rw [show h n x = h₀ x from Set.piecewise_eq_of_notMem (s n) (sign n) h₀ hsx]
        have hl : -|u n x| ≤ u n x * h₀ x := by
          have hab : |u n x * h₀ x| ≤ |u n x| := by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_eq (mul_one _)
          exact (abs_le.mp hab).1
        nlinarith
    have hint := integral_mono_ae (hu n).abs (hi.add (hw.const_mul (2 * δ))) hle
    simpa only [Pi.add_apply, integral_add hi (hw.const_mul (2 * δ)),
      integral_const_mul] using hint

private theorem tendsto_integral_abs_of_weakL1_zero_of_ae
    {α : Type*} {_ : MeasurableSpace α} {μ : Measure α} [SigmaFinite μ]
    {u : ℕ → α → ℝ} (hu : ∀ n, Integrable (u n) μ)
    (hweak : ∀ h : α → ℝ, MemLp h ∞ μ →
      Tendsto (fun n => ∫ x, u n x * h x ∂μ) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |u n x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨w, -, hw, hwpos⟩ := exists_integrable_pos μ
  have hW : 0 ≤ ∫ x, w x ∂μ := integral_nonneg fun x => (hwpos x).le
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, ψ, U, hψ, hU, hψU, hbound⟩ :=
    exists_open_uniform_bound_dual (weakL1_zero_tendsto_dual hu hweak) (half_pos hε)
  obtain ⟨h₀, hnorm, hrepr⟩ := weakL1Test_representer ψ
  have hh₀ : ∀ᵐ x ∂μ, ‖h₀ x‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using lp_top_ae_norm_le_one h₀ (hnorm.trans_le hψ)
  let δ := ε / (4 * ((∫ x, w x ∂μ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδW : 2 * δ * (∫ x, w x ∂μ) < ε / 2 := by
    dsimp [δ]
    have hp : 0 < 4 * ((∫ x, w x ∂μ) + 1) := by positivity
    apply (mul_lt_mul_iff_left₀ hp).mp
    field_simp
    nlinarith
  obtain ⟨h, hm, hb, ht, hnormbound⟩ :=
    exists_bounded_test_patch hu hae hw hwpos (Lp.aestronglyMeasurable h₀) hh₀ hδ
  have hh (n : ℕ) : MemLp (h n) ∞ μ := memLp_top_of_bound (hm n) 1 (hb n)
  have htest : Tendsto (fun n => weakL1Test (h n) (hh n)) atTop (𝓝 ψ) := by
    rw [← hrepr]
    exact weakL1Test_tendsto hh (Lp.memLp h₀) ht
  have hevent := htest.eventually (hU.mem_nhds hψU)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hevent
  refine ⟨max N M, fun n hn => ?_⟩
  have hsmall := hbound n (le_trans (le_max_left N M) hn) (weakL1Test (h n) (hh n))
    (hM n (le_trans (le_max_right N M) hn)) (weakL1Test_norm_le_one (hh n) (hb n))
  rw [weakL1Test_toL1] at hsmall
  have hnonneg : 0 ≤ ∫ x, |u n x| ∂μ := integral_nonneg fun x => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hupper := (le_abs_self (∫ x, u n x * h n x ∂μ)).trans hsmall
  linarith [hnormbound n]

/-- **Weak and almost-everywhere convergence give strong convergence in `L¹`.** On a σ-finite
measure space, if `f n` converges to `g` weakly in `L¹` and almost everywhere, then it converges
to `g` in `L¹`. -/
theorem tendsto_integral_abs_sub_of_weakL1_of_ae {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} [SigmaFinite μ] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hweak : ∀ h : α → ℝ, MemLp h ∞ μ →
      Tendsto (fun n => ∫ x, f n x * h x ∂μ) atTop (𝓝 (∫ x, g x * h x ∂μ)))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  apply tendsto_integral_abs_of_weakL1_zero_of_ae
    (u := fun n x => f n x - g x) (fun n => (hf n).sub hg)
  · intro h hh
    have hi n : Integrable (fun x => f n x * h x) μ := (hf n).mul_of_top_left hh
    have hgi : Integrable (fun x => g x * h x) μ := hg.mul_of_top_left hh
    have ht := (hweak h hh).sub_const (∫ x, g x * h x ∂μ)
    simpa only [sub_self, sub_mul, integral_sub (hi _) hgi] using ht
  · filter_upwards [hae] with x hx
    simpa only [sub_self] using hx.sub_const (g x)

end AnalysisBase.Lp
