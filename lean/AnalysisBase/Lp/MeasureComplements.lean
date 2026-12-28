/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Measure and Integration Complements from Friedman

This module formalizes five measure and integration complements from Avner Friedman, *Foundations of
Modern Analysis* (Dover, 1982):

1. `AnalysisBase.Lp.tendsto_measure_of_liminf_eq_limsup` (Corollary 1.2.3, p. 7): continuity of a
   measure along a convergent sequence of measurable sets whose union has finite measure.
2. `AnalysisBase.Lp.exists_tendstoInMeasure_of_cauchyInMeasure` (Corollary 2.4.4, p. 39):
   completeness of convergence in measure on an arbitrary measure space.
3. `AnalysisBase.Lp.integrable_tfae` and
   `AnalysisBase.Lp.exists_simpleFunc_cauchy_ae_iff_tendstoInMeasure` (Theorem 2.6.1, p. 42):
   equivalence of Friedman's two simple-function definitions of integrability (via Cauchy sequences
   in the mean converging almost everywhere versus converging in measure) and their equivalence with
   Mathlib's `MeasureTheory.Integrable`.
4. `AnalysisBase.Lp.tendsto_setIntegral_zero_of_liminf_eq_limsup_of_measure_zero`
   (Corollary 2.8.5, p. 53): vanishing of $\int_{E_n} f\,d\mu$ when $f$ is integrable and $E_n$
   converges set-theoretically to a null set.
5. `AnalysisBase.Lp.exists_delta_of_absolutelyContinuous` and
   `AnalysisBase.Lp.exists_delta_totalVariation_of_absolutelyContinuous` (Theorem 2.12.2, p. 68):
   the $\varepsilon$-$\delta$ characterization of absolute continuity for measures and signed
   measures.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

/-! ### Corollary 1.2.3: Continuity of a measure on a convergent sequence of sets -/

/-- Pointwise convergence of indicator functions along a convergent sequence of sets. -/
private lemma tendsto_indicator_of_liminf_eq_limsup {α β : Type*} [TopologicalSpace β] [Zero β]
    {E : ℕ → Set α} (hlim : liminf E atTop = limsup E atTop) (c : α → β) (x : α) :
    Tendsto (fun n => (E n).indicator c x) atTop (𝓝 ((limsup E atTop).indicator c x)) := by
  by_cases hx : x ∈ limsup E atTop
  · have hx_inf : x ∈ liminf E atTop := hlim.symm ▸ hx
    have hev : ∀ᶠ n in atTop, x ∈ E n := mem_liminf_iff_eventually_mem.mp hx_inf
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    rw [indicator_of_mem hx, indicator_of_mem hn]
  · have hev : ∀ᶠ n in atTop, x ∉ E n := by
      simpa [mem_limsup_iff_frequently_mem] using hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    rw [indicator_of_notMem hx, indicator_of_notMem hn]

/-- Measurability of the set-theoretic superior limit of a sequence of measurable sets. -/
private lemma measurableSet_limsup_nat {α : Type*} [MeasurableSpace α] {E : ℕ → Set α}
    (hE : ∀ n, MeasurableSet (E n)) : MeasurableSet (limsup E atTop) := by
  rw [limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    hE n

/-- **Continuity of a measure on a convergent sequence of sets** (Friedman, Corollary 1.2.3, p. 7).
If $(E_n)$ is a sequence of measurable sets whose set-theoretic limit exists
($\liminf_n E_n = \limsup_n E_n$, which Friedman denotes by $\lim_n E_n$ on p. 2) and whose union
has finite measure, then $\mu(E_n) \to \mu(\limsup_n E_n)$ as $n \to \infty$.

Stated with `Tendsto` in `ℝ≥0∞` rather than `limUnder` so that existence of the numerical limit is
part of the conclusion rather than a junk value. -/
theorem tendsto_measure_of_liminf_eq_limsup
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : ℕ → Set α} (hE : ∀ n, MeasurableSet (E n))
    (hlim : liminf E atTop = limsup E atTop)
    (hfin : μ (⋃ n, E n) < ∞) :
    Tendsto (fun n => μ (E n)) atTop (𝓝 (μ (limsup E atTop))) := by
  have hmeas_lim : MeasurableSet (limsup E atTop) := measurableSet_limsup_nat hE
  have hmeas_union : MeasurableSet (⋃ n, E n) := MeasurableSet.iUnion hE
  have hconv := tendsto_lintegral_of_dominated_convergence
    (μ := μ) (F := fun n => (E n).indicator (1 : α → ℝ≥0∞))
    (f := (limsup E atTop).indicator (1 : α → ℝ≥0∞))
    ((⋃ n, E n).indicator (1 : α → ℝ≥0∞))
    (fun n => measurable_const.indicator (hE n))
    (fun n => Eventually.of_forall fun x =>
      indicator_le_indicator_of_subset (subset_iUnion E n) (fun _ => zero_le) x)
    (by rwa [lintegral_indicator_one hmeas_union, ← lt_top_iff_ne_top])
    (Eventually.of_forall (tendsto_indicator_of_liminf_eq_limsup hlim (1 : α → ℝ≥0∞)))
  simp_rw [lintegral_indicator_one (hE _), lintegral_indicator_one hmeas_lim] at hconv
  exact hconv

/-! ### Corollary 2.4.4: Completeness of convergence in measure -/

/-- Extraction of a strictly increasing subsequence along a Cauchy-in-measure sequence. -/
private noncomputable def cauchyInMeasureSubseq (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0
  | k + 1 => max (N (k + 1)) (cauchyInMeasureSubseq N k + 1)

private lemma cauchyInMeasureSubseq_strictMono (N : ℕ → ℕ) :
    StrictMono (cauchyInMeasureSubseq N) :=
  strictMono_nat_of_lt_succ fun k =>
    (lt_add_one (cauchyInMeasureSubseq N k)).trans_le (le_max_right _ _)

private lemma le_cauchyInMeasureSubseq (N : ℕ → ℕ) (k : ℕ) :
    N k ≤ cauchyInMeasureSubseq N k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_left _ _

/-- **Completeness with respect to convergence in measure** (Friedman, Corollary 2.4.4, p. 39).
On any measure space $(\alpha, \mu)$, every sequence of measurable real-valued functions that is
Cauchy in measure converges in measure to a measurable real-valued function.

Friedman works with measurable extended real-valued functions that are real-valued $\mu$-almost
everywhere; replacing each $f_n$ by $0$ on the measurable $\mu$-null set
$\{x \mid |f_n(x)| = \infty\}$ produces genuine real-valued measurable functions without altering
any of the sets $\{x \mid |f_n(x) - f_m(x)| \ge \varepsilon\}$ outside a $\mu$-null set, and the
constructed limit is everywhere real-valued (hence a.e. real-valued), so this is the same
mathematics. -/
theorem exists_tendstoInMeasure_of_cauchyInMeasure
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n))
    (hcauchy : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun p : ℕ × ℕ => μ {x | ε ≤ |f p.1 x - f p.2 x|}) atTop (𝓝 0)) :
    ∃ g : α → ℝ, Measurable g ∧ TendstoInMeasure μ f atTop g := by
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      μ {x | (1 : ℝ) / 2 / 2 ^ k ≤ |f n x - f m x|} ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have hε : 0 < (1 : ℝ) / 2 / 2 ^ k := by positivity
    have hδ : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ k :=
      pos_iff_ne_zero.mpr (pow_ne_zero k (by simp))
    have ht := (ENNReal.tendsto_nhds_zero.mp (hcauchy _ hε)) _ hδ
    rw [Filter.eventually_atTop] at ht
    obtain ⟨p₀, hp₀⟩ := ht
    exact ⟨max p₀.1 p₀.2, fun n hn m hm =>
      hp₀ (n, m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩⟩
  choose N hN using hstep
  let ns := cauchyInMeasureSubseq N
  have hns_mono : StrictMono ns := cauchyInMeasureSubseq_strictMono N
  let E : ℕ → Set α := fun k => {x | (1 : ℝ) / 2 / 2 ^ k ≤ |f (ns k) x - f (ns (k + 1)) x|}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k =>
    measurableSet_le measurable_const ((hf (ns k)).sub (hf (ns (k + 1)))).abs
  have hE_mu : ∀ k, μ (E k) ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k =>
    hN k (ns k) (le_cauchyInMeasureSubseq N k) (ns (k + 1))
      ((le_cauchyInMeasureSubseq N k).trans (hns_mono (lt_add_one k)).le)
  let F : ℕ → Set α := fun m => ⋃ k ≥ m, E k
  let S : Set α := limsup E atTop
  have hS_eq : S = ⋂ m, F m := limsup_eq_iInf_iSup_of_nat
  have hS_meas : MeasurableSet S := measurableSet_limsup_nat hE_meas
  let h : ℕ → α → ℝ := fun k => Sᶜ.indicator (f (ns k))
  have hh_meas : ∀ k, Measurable (h k) := fun k => (hf (ns k)).indicator hS_meas.compl
  have hh_conv : ∀ x, ∃ l : ℝ, Tendsto (fun k => h k x) atTop (𝓝 l) := by
    intro x
    by_cases hx : x ∈ S
    · refine ⟨0, ?_⟩
      simp [h, hx]
    · have hx' : ∃ m, ∀ k ≥ m, x ∉ E k := by
        rw [hS_eq, mem_iInter, not_forall] at hx
        obtain ⟨m, hm⟩ := hx
        exact ⟨m, fun k hkm hxk => hm (mem_iUnion₂.mpr ⟨k, hkm, hxk⟩)⟩
      obtain ⟨m, hm⟩ := hx'
      have hcau : CauchySeq (fun j => f (ns (m + j)) x) := by
        refine cauchySeq_of_le_geometric_two (C := 1 / (2 : ℝ) ^ m) fun j => ?_
        have hnot : x ∉ E (m + j) := hm (m + j) (Nat.le_add_right m j)
        have hlt : |f (ns (m + j)) x - f (ns (m + j + 1)) x| < (1 : ℝ) / 2 / 2 ^ (m + j) :=
          not_le.mp hnot
        rw [Real.dist_eq]
        refine hlt.le.trans_eq ?_
        rw [pow_add]
        ring
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcau
      have hl' : Tendsto (fun k => f (ns k) x) atTop (𝓝 l) := by
        rw [← tendsto_add_atTop_iff_nat m]
        simpa [Nat.add_comm] using hl
      refine ⟨l, ?_⟩
      simpa [h, hx] using hl'
  choose g hg using hh_conv
  have hg_meas : Measurable g := measurable_of_tendsto_metrizable hh_meas (tendsto_pi_nhds.mpr hg)
  refine ⟨g, hg_meas, ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hF_bound : ∀ m : ℕ, μ (F m) ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ m := by
    intro m
    calc
      μ (F m) = μ (⋃ j : ℕ, E (m + j)) := by
        congr 1
        ext x
        simp only [F, mem_iUnion, exists_prop]
        exact ⟨fun ⟨k, hkm, hxk⟩ => ⟨k - m, by rwa [Nat.add_sub_of_le hkm]⟩,
          fun ⟨j, hxj⟩ => ⟨m + j, Nat.le_add_right m j, hxj⟩⟩
      _ ≤ ∑' j : ℕ, μ (E (m + j)) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + j) := ENNReal.tsum_le_tsum fun j => hE_mu (m + j)
      _ = (2⁻¹ : ℝ≥0∞) ^ m * ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j := by
        simp_rw [pow_add, ENNReal.tsum_mul_left]
      _ = 2 * (2⁻¹ : ℝ≥0∞) ^ m := by
        rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have hcau_ε : ∀ᶠ p : ℕ × ℕ in atTop,
      μ {x | ε / 2 ≤ |f p.1 x - f p.2 x|} ≤ δ / 2 :=
    (ENNReal.tendsto_nhds_zero.mp (hcauchy (ε / 2) (half_pos hε))) (δ / 2) hδ2
  rw [Filter.eventually_atTop] at hcau_ε ⊢
  obtain ⟨p₀, hp₀⟩ := hcau_ε
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, 2 * (2⁻¹ : ℝ≥0∞) ^ m₁ < δ / 2 := by
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_two_pow_lt hδ2.ne'
    refine ⟨k + 1, ?_⟩
    rwa [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, (1 / 2 : ℝ) ^ m₂ < ε / 2 :=
    exists_pow_lt_of_lt_one (half_pos hε) (by norm_num)
  let m := max (max m₁ m₂) p₀.2
  have hm_m₁ : m₁ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hm_m₂ : m₂ ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hm_p₀ : p₀.2 ≤ ns m := (le_max_right _ _).trans (hns_mono.id_le m)
  have hFm_lt : μ (F m) < δ / 2 := by
    refine (hF_bound m).trans_lt (lt_of_le_of_lt ?_ hm₁)
    rw [← ENNReal.inv_pow, ← ENNReal.inv_pow]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.inv_le_inv.mpr (pow_le_pow_right' one_le_two hm_m₁)) zero_le
  have hsub_tail : {x | ε / 2 ≤ |f (ns m) x - g x|} ⊆ F m := by
    intro x hx
    by_contra hxF
    have hxS : x ∉ S := by
      intro hs
      rw [hS_eq] at hs
      exact hxF (mem_iInter.mp hs m)
    have hlim_shift : Tendsto (fun j => f (ns (m + j)) x) atTop (𝓝 (g x)) := by
      have hgx : Tendsto (fun k => f (ns k) x) atTop (𝓝 (g x)) := by
        simpa [h, hxS] using hg x
      exact (hgx.comp (tendsto_add_atTop_nat m)).congr fun j => by simp [Nat.add_comm]
    have hdist : dist (f (ns m) x) (g x) ≤ 1 / (2 : ℝ) ^ m := by
      refine dist_le_of_le_geometric_two_of_tendsto₀ (C := 1 / (2 : ℝ) ^ m)
        (f := fun j => f (ns (m + j)) x) (fun j => ?_) hlim_shift
      have hnot : x ∉ E (m + j) := fun he => hxF (mem_iUnion₂.mpr ⟨m + j, Nat.le_add_right m j, he⟩)
      rw [Real.dist_eq]
      refine (not_le.mp hnot).le.trans_eq ?_
      rw [pow_add]
      ring
    have hm_pow : (1 : ℝ) / 2 ^ m < ε / 2 := by
      calc
        (1 : ℝ) / 2 ^ m = (1 / 2 : ℝ) ^ m := by rw [one_div_pow]
        _ ≤ (1 / 2 : ℝ) ^ m₂ := pow_le_pow_of_le_one (by positivity) (by norm_num) hm_m₂
        _ < ε / 2 := hm₂
    rw [Real.dist_eq] at hdist
    linarith [mem_ofPred.mp hx]
  refine ⟨p₀.1, fun n hn => ?_⟩
  have htri : {x | ε ≤ ‖f n x - g x‖} ⊆
      {x | ε / 2 ≤ |f n x - f (ns m) x|} ∪ {x | ε / 2 ≤ |f (ns m) x - g x|} := by
    intro x hx
    rw [mem_ofPred, Real.norm_eq_abs] at hx
    by_contra hnot
    rw [mem_union, mem_ofPred, mem_ofPred, not_or, not_le, not_le] at hnot
    have hle : |f n x - g x| ≤ |f n x - f (ns m) x| + |f (ns m) x - g x| := by
      simpa using abs_add_le (f n x - f (ns m) x) (f (ns m) x - g x)
    linarith
  calc
    μ {x | ε ≤ ‖f n x - g x‖}
      ≤ μ ({x | ε / 2 ≤ |f n x - f (ns m) x|} ∪ {x | ε / 2 ≤ |f (ns m) x - g x|}) :=
        measure_mono htri
    _ ≤ μ {x | ε / 2 ≤ |f n x - f (ns m) x|} + μ {x | ε / 2 ≤ |f (ns m) x - g x|} :=
        measure_union_le _ _
    _ ≤ δ / 2 + μ (F m) :=
        add_le_add (hp₀ (n, ns m) ⟨hn, hm_p₀⟩) (measure_mono hsub_tail)
    _ ≤ δ / 2 + δ / 2 := add_le_add le_rfl hFm_lt.le
    _ = δ := ENNReal.add_halves δ

/-! ### Theorem 2.6.1: Equivalence of simple-function definitions of integrability -/

/-- Identity relating `eLpNorm · 1 μ` and the Bochner integral of the absolute difference. -/
private lemma ofReal_integral_abs_sub_eq_eLpNorm_one
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
    ENNReal.ofReal (∫ x, |u x - v x| ∂μ) = eLpNorm (u - v) 1 μ := by
  have hsub : Integrable (u - v) μ := hu.sub hv
  have hnorm : (∫ x, |u x - v x| ∂μ) = ∫ x, ‖(u - v) x‖ ∂μ := by
    simp [Pi.sub_apply, Real.norm_eq_abs]
  rw [hnorm, ofReal_integral_norm_eq_lintegral_enorm hsub,
    eLpNorm_one_eq_lintegral_enorm hsub.aestronglyMeasurable]

/-- **Equivalence of Bochner integrability and Friedman's simple-function definitions**
(Friedman, Definition 2.6.1 and Theorem 2.6.1, p. 42). For a real-valued function $f : \alpha \to
\mathbb{R}$ on an arbitrary measure space $(\alpha, \mu)$, the following three conditions are
equivalent:
1. $f$ is Bochner integrable (`Integrable f μ`).
2. There exists a sequence $(s_n)$ of integrable simple functions (`SimpleFunc α ℝ`) that is Cauchy
   in the mean ($\int |s_n - s_m|\,d\mu \to 0$ as $n, m \to \infty$) and converges to $f$
   $\mu$-almost everywhere.
3. There exists a sequence $(s_n)$ of integrable simple functions that is Cauchy in the mean and
   converges to $f$ in measure.

Friedman states Definition 2.6.1 and Theorem 2.6.1 for measurable extended real-valued functions,
then deduces from (b') that every integrable function is real-valued $\mu$-almost everywhere
(p. 43): indeed, if $|f| = \infty$ on a set of positive measure, both (2) and (3) are false because
a mean-Cauchy sequence of simple functions has an a.e. convergent real-valued subsequence by
Corollary 2.4.4, while if $|f| < \infty$ $\mu$-a.e. then modifying $f$ on that null set leaves both
(2) and (3) unchanged. Moreover, measurability of $f$ need not be assumed separately because each
condition implies `AEStronglyMeasurable f μ`. -/
theorem integrable_tfae {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} :
    List.TFAE
      [Integrable f μ,
       ∃ s : ℕ → SimpleFunc α ℝ, (∀ n, Integrable (s n) μ) ∧
         Tendsto (fun p : ℕ × ℕ => ∫ x, |s p.1 x - s p.2 x| ∂μ) atTop (𝓝 0) ∧
         ∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 (f x)),
       ∃ s : ℕ → SimpleFunc α ℝ, (∀ n, Integrable (s n) μ) ∧
         Tendsto (fun p : ℕ × ℕ => ∫ x, |s p.1 x - s p.2 x| ∂μ) atTop (𝓝 0) ∧
         TendstoInMeasure μ (fun n x => s n x) atTop f] := by
  tfae_have 1 → 2 := by
    intro hf
    let g : α → ℝ := hf.aemeasurable.mk f
    have hg_meas : Measurable g := hf.aemeasurable.measurable_mk
    have hfg : f =ᵐ[μ] g := hf.aemeasurable.ae_eq_mk
    have hg_int : Integrable g μ := hf.congr hfg
    let s : ℕ → SimpleFunc α ℝ := fun n => SimpleFunc.approxOn g hg_meas univ 0 (mem_univ 0) n
    have hs_int : ∀ n, Integrable (s n) μ := fun n =>
      memLp_one_iff_integrable.mp
        (SimpleFunc.memLp_approxOn hg_meas (memLp_one_iff_integrable.mpr hg_int)
          (mem_univ 0) MemLp.zero n)
    have hs_ae : ∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 (f x)) := by
      filter_upwards [hfg] with x hx
      rw [hx]
      exact SimpleFunc.tendsto_approxOn hg_meas (mem_univ 0) (by simp)
    have hs_l1 : Tendsto (fun n => eLpNorm (⇑(s n) - g) 1 μ) atTop (𝓝 0) :=
      SimpleFunc.tendsto_approxOn_Lp_eLpNorm hg_meas (mem_univ 0) ENNReal.one_ne_top (by simp)
        (by simpa using memLp_iff.mp (memLp_one_iff_integrable.mpr hg_int))
    have hs_real : Tendsto (fun n => ∫ x, |s n x - g x| ∂μ) atTop (𝓝 0) := by
      have hconv := (ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp hs_l1
      refine hconv.congr fun n => ?_
      have heq := ofReal_integral_abs_sub_eq_eLpNorm_one (hs_int n) hg_int
      have hnonneg : 0 ≤ ∫ x, |s n x - g x| ∂μ := integral_nonneg fun _ => abs_nonneg _
      simp only [Function.comp_def, ← heq, ENNReal.toReal_ofReal hnonneg]
    refine ⟨s, hs_int, ?_, hs_ae⟩
    have hmaj : Tendsto
        (fun p : ℕ × ℕ => (∫ x, |s p.1 x - g x| ∂μ) + ∫ x, |s p.2 x - g x| ∂μ) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using (hs_real.comp tendsto_fst).add (hs_real.comp tendsto_snd)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun _ => integral_nonneg fun _ => abs_nonneg _) fun p => ?_
    have hi1 : Integrable (fun x => |s p.1 x - g x|) μ := by
      simpa [Real.norm_eq_abs] using ((hs_int p.1).sub hg_int).norm
    have hi2 : Integrable (fun x => |s p.2 x - g x|) μ := by
      simpa [Real.norm_eq_abs] using ((hs_int p.2).sub hg_int).norm
    have hi12 : Integrable (fun x => |s p.1 x - s p.2 x|) μ := by
      simpa [Real.norm_eq_abs] using ((hs_int p.1).sub (hs_int p.2)).norm
    rw [← integral_add hi1 hi2]
    refine integral_mono hi12 (hi1.add hi2) fun x => ?_
    dsimp only [Pi.add_apply]
    have htri := abs_sub_le (s p.1 x) (g x) (s p.2 x)
    rwa [abs_sub_comm (g x) (s p.2 x)] at htri
  tfae_have 2 → 3 := by
    rintro ⟨s, hs_int, hcauchy, hae⟩
    have hcau_meas : ∀ ε : ℝ, 0 < ε →
        Tendsto (fun p : ℕ × ℕ => μ {x | ε ≤ |s p.1 x - s p.2 x|}) atTop (𝓝 0) := by
      intro ε hε
      have hofReal : Tendsto
          (fun p : ℕ × ℕ => ENNReal.ofReal (∫ x, |s p.1 x - s p.2 x| ∂μ)) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal hcauchy
      have hdiv : Tendsto
          (fun p : ℕ × ℕ =>
            ENNReal.ofReal (∫ x, |s p.1 x - s p.2 x| ∂μ) / ENNReal.ofReal ε) atTop (𝓝 0) := by
        simpa [ENNReal.zero_div] using ENNReal.Tendsto.div_const hofReal
          (Or.inr (ENNReal.ofReal_pos.mpr hε).ne')
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
        (fun _ => zero_le) fun p => ?_
      have hsub_int : Integrable (⇑(s p.1) - ⇑(s p.2)) μ := (hs_int p.1).sub (hs_int p.2)
      have hset : {x | ε ≤ |s p.1 x - s p.2 x|} ⊆
          {x | ENNReal.ofReal ε ≤ ‖(⇑(s p.1) - ⇑(s p.2)) x‖ₑ} := by
        intro x hx
        rw [mem_ofPred] at hx ⊢
        rw [Pi.sub_apply, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hx
      calc
        μ {x | ε ≤ |s p.1 x - s p.2 x|}
          ≤ μ {x | ENNReal.ofReal ε ≤ ‖(⇑(s p.1) - ⇑(s p.2)) x‖ₑ} := measure_mono hset
        _ ≤ (∫⁻ x, ‖(⇑(s p.1) - ⇑(s p.2)) x‖ₑ ∂μ) / ENNReal.ofReal ε :=
            meas_ge_le_lintegral_div hsub_int.aestronglyMeasurable.enorm
              (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (∫ x, |s p.1 x - s p.2 x| ∂μ) / ENNReal.ofReal ε := by
            rw [ofReal_integral_abs_sub_eq_eLpNorm_one (hs_int p.1) (hs_int p.2),
              eLpNorm_one_eq_lintegral_enorm hsub_int.aestronglyMeasurable]
    obtain ⟨g, -, hg_meas_conv⟩ :=
      exists_tendstoInMeasure_of_cauchyInMeasure (fun n => (s n).measurable) hcau_meas
    obtain ⟨ns, hns_mono, hns_ae⟩ := hg_meas_conv.exists_seq_tendsto_ae
    have hgf : g =ᵐ[μ] f := by
      filter_upwards [hns_ae, hae] with x hxg hxf
      exact tendsto_nhds_unique hxg (hxf.comp hns_mono.tendsto_atTop)
    exact ⟨s, hs_int, hcauchy, hg_meas_conv.congr_right hgf⟩
  tfae_have 3 → 1 := by
    rintro ⟨s, hs_int, hcauchy, hmeas_conv⟩
    have hev : ∀ᶠ p : ℕ × ℕ in atTop, ∫ x, |s p.1 x - s p.2 x| ∂μ < 1 :=
      (tendsto_order.mp hcauchy).2 1 zero_lt_one
    rw [Filter.eventually_atTop] at hev
    obtain ⟨p₀, hp₀⟩ := hev
    let N := max p₀.1 p₀.2
    let C : ℝ≥0∞ := 1 + eLpNorm (s N) 1 μ
    have hC_lt_top : C < ∞ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, memLp_one_iff_integrable.mpr (hs_int N)⟩
    have hbdd : ∀ᶠ n in atTop, eLpNorm (s n) 1 μ ≤ C := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have hdiff_lt : ∫ x, |s n x - s N x| ∂μ < 1 :=
        hp₀ (n, N) ⟨(le_max_left _ _).trans hn, le_max_right _ _⟩
      have hdiff_elp : eLpNorm (⇑(s n) - ⇑(s N)) 1 μ ≤ 1 := by
        rw [← ofReal_integral_abs_sub_eq_eLpNorm_one (hs_int n) (hs_int N)]
        exact ENNReal.ofReal_le_one.mpr hdiff_lt.le
      have hdecomp : (s n : α → ℝ) = (⇑(s n) - ⇑(s N)) + ⇑(s N) := by
        ext x
        simp
      rw [hdecomp]
      exact (eLpNorm_add_le le_rfl).trans (add_le_add hdiff_elp le_rfl)
    have hf_elp : eLpNorm f 1 μ ≤ C :=
      eLpNorm_le_of_tendstoInMeasure hbdd hmeas_conv (fun n => (s n).aestronglyMeasurable)
    exact memLp_one_iff_integrable.mp (hf_elp.trans_lt hC_lt_top)
  tfae_finish

/-- **Equivalence of Friedman's two simple-function definitions of integrability**
(Friedman, Theorem 2.6.1, p. 42). Existence of a mean-Cauchy sequence of integrable simple
functions converging $\mu$-almost everywhere to $f$ is equivalent to existence of a mean-Cauchy
sequence of integrable simple functions converging to $f$ in measure. -/
theorem exists_simpleFunc_cauchy_ae_iff_tendstoInMeasure
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} :
    (∃ s : ℕ → SimpleFunc α ℝ, (∀ n, Integrable (s n) μ) ∧
      Tendsto (fun p : ℕ × ℕ => ∫ x, |s p.1 x - s p.2 x| ∂μ) atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 (f x))) ↔
    (∃ s : ℕ → SimpleFunc α ℝ, (∀ n, Integrable (s n) μ) ∧
      Tendsto (fun p : ℕ × ℕ => ∫ x, |s p.1 x - s p.2 x| ∂μ) atTop (𝓝 0) ∧
      TendstoInMeasure μ (fun n x => s n x) atTop f) :=
  (integrable_tfae (μ := μ) (f := f)) _ (by simp) _ (by simp)

/-! ### Corollary 2.8.5: Set integrals over a sequence of sets converging to a null set -/

/-- **Set integrals vanish along a sequence of measurable sets converging to a null set**
(Friedman, Corollary 2.8.5, p. 53). On an arbitrary measure space $(\alpha, \mu)$, if $f$ is
Bochner integrable into a real Banach space $F$ and $(E_n)$ is a sequence of measurable sets with
set-theoretic limit $s$ ($\liminf_n E_n = s$ and $\limsup_n E_n = s$) satisfying $\mu(s) = 0$, then
$\int_{E_n} f\,d\mu \to 0$ as $n \to \infty$.

Friedman states Corollary 2.8.5 for real-valued integrable functions; stating it for any real
Banach space $F$ includes $F = \mathbb{R}$ directly while ensuring that Bochner integration is
non-vacuous via `[CompleteSpace F]` and `(hf : Integrable f μ)`. No finiteness hypothesis on $\mu$
is required because the weighted measure $\nu = \mu.\mathrm{withDensity}(\|f\|_e)$ is automatically
finite. -/
theorem tendsto_setIntegral_zero_of_liminf_eq_limsup_of_measure_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : α → F} (hf : Integrable f μ)
    {E : ℕ → Set α} (hE : ∀ n, MeasurableSet (E n))
    {s : Set α} (hliminf : liminf E atTop = s) (hlimsup : limsup E atTop = s)
    (hs : μ s = 0) :
    Tendsto (fun n => ∫ x in E n, f x ∂μ) atTop (𝓝 0) := by
  let ν : Measure α := μ.withDensity (fun x => ‖f x‖ₑ)
  have hν_univ : ν univ < ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hf.2
  have hν_fin : ν (⋃ n, E n) < ∞ := (measure_mono (subset_univ _)).trans_lt hν_univ
  have hlim : liminf E atTop = limsup E atTop := hliminf.trans hlimsup.symm
  have hν_tendsto : Tendsto (fun n => ν (E n)) atTop (𝓝 (ν (limsup E atTop))) :=
    tendsto_measure_of_liminf_eq_limsup hE hlim hν_fin
  have hmeas_s : MeasurableSet s := hlimsup ▸ measurableSet_limsup_nat hE
  have hν_zero : ν (limsup E atTop) = 0 := by
    rw [hlimsup, withDensity_apply _ hmeas_s, setLIntegral_measure_zero _ _ hs]
  rw [hν_zero] at hν_tendsto
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have henorm_tendsto : Tendsto (fun n => ‖∫ x in E n, f x ∂μ‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hν_tendsto
      (fun _ => zero_le) fun n => ?_
    rw [withDensity_apply _ (hE n)]
    exact enorm_integral_le_lintegral_enorm _
  have htoReal := (ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp henorm_tendsto
  simpa [Function.comp_def, enorm_eq_nnnorm] using htoReal

/-! ### Theorem 2.12.2: Epsilon-delta characterization of absolute continuity -/

/-- Upper bound for the pointwise superior limit of indicator functions. -/
private lemma limsup_indicator_one_le {α : Type*} (E : ℕ → Set α) (x : α) :
    limsup (fun n => (E n).indicator (1 : α → ℝ≥0∞) x) atTop ≤
      (limsup E atTop).indicator (1 : α → ℝ≥0∞) x := by
  by_cases hx : x ∈ limsup E atTop
  · rw [indicator_of_mem hx, Pi.one_apply]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    exact Eventually.of_forall fun n => indicator_le_self' (fun _ _ => zero_le) x
  · rw [indicator_of_notMem hx]
    have hev : ∀ᶠ n in atTop, x ∉ E n := by
      simpa [mem_limsup_iff_frequently_mem] using hx
    have heq : (fun n => (E n).indicator (1 : α → ℝ≥0∞) x) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [hev] with n hn
      simp [hn]
    rw [limsup_congr heq, limsup_const]

/-- **$\varepsilon$-$\delta$ characterization of absolute continuity for measures**
(Friedman, Theorem 2.12.2, p. 68, total-variation measure form). Let $\mu$ and $\nu$ be measures on
a measurable space $\alpha$ such that $\nu(E) < \infty$ for every measurable set $E$ with
$\mu(E) < \infty$. If $\nu \ll \mu$, then for every $\varepsilon > 0$ there exists $\delta > 0$
such that $\nu(E) < \varepsilon$ for every measurable set $E$ with $\mu(E) < \delta$.

In Friedman's Section 1.10 (pp. 25–28), a signed measure is an extended real-valued countably
additive set function assuming at most one of $+\infty$ and $-\infty$, so its total variation is a
general (possibly infinite) nonnegative `Measure α`; by Friedman's Lemma 2.12.1 (p. 68),
$\nu \ll \mu$ for signed measures is equivalent to $|\nu| \ll |\mu|$ for their total-variation
measures, and every nonnegative measure $\rho$ is the total variation of the signed measure
$\rho - 0$. Stating Theorem 2.12.2 for general `Measure α` therefore preserves the full strength of
Friedman's hypothesis `∀ E, MeasurableSet E → μ E < ∞ → ν E < ∞` without introducing a custom
extended-signed-measure type. For Mathlib's finite `SignedMeasure α`, see
`exists_delta_totalVariation_of_absolutelyContinuous`. -/
theorem exists_delta_of_absolutelyContinuous
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (hfin : ∀ E, MeasurableSet E → μ E < ∞ → ν E < ∞)
    (hac : ν ≪ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ E, MeasurableSet E → μ E < ENNReal.ofReal δ → ν E < ENNReal.ofReal ε := by
  by_contra! hcontra
  have hex : ∀ n : ℕ, ∃ E : Set α, MeasurableSet E ∧
      μ E < ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ∧ ENNReal.ofReal ε ≤ ν E :=
    fun n => hcontra ((1 / 2 : ℝ) ^ n) (by positivity)
  choose E hE_meas hE_mu hE_nu using hex
  have hmu_bound : ∀ n : ℕ, μ (E n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    intro n
    refine (hE_mu n).le.trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  have htsum_le : ∑' n : ℕ, μ (E n) ≤ 2 := by
    calc
      ∑' n : ℕ, μ (E n) ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.tsum_le_tsum hmu_bound
      _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have htsum_ne_top : ∑' n : ℕ, μ (E n) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofNat_ne_top htsum_le
  have hmu_limsup : μ (limsup E atTop) = 0 := measure_limsup_atTop_eq_zero htsum_ne_top
  have hnu_limsup : ν (limsup E atTop) = 0 := hac hmu_limsup
  have hmu_union : μ (⋃ n, E n) < ∞ :=
    (measure_iUnion_le E).trans_lt (htsum_le.trans_lt ENNReal.ofNat_lt_top)
  have hnu_union : ν (⋃ n, E n) < ∞ := hfin (⋃ n, E n) (MeasurableSet.iUnion hE_meas) hmu_union
  have hfatou : limsup (fun n => ν (E n)) atTop ≤ ν (limsup E atTop) := by
    calc
      limsup (fun n => ν (E n)) atTop
        = limsup (fun n => ∫⁻ x, (E n).indicator (1 : α → ℝ≥0∞) x ∂ν) atTop := by
          simp_rw [lintegral_indicator_one (hE_meas _)]
      _ ≤ ∫⁻ x, limsup (fun n => (E n).indicator (1 : α → ℝ≥0∞) x) atTop ∂ν :=
          limsup_lintegral_le ((⋃ n, E n).indicator (1 : α → ℝ≥0∞))
            (fun n => measurable_const.indicator (hE_meas n))
            (fun n => Eventually.of_forall fun x =>
              indicator_le_indicator_of_subset (subset_iUnion E n) (fun _ => zero_le) x)
            (by rwa [lintegral_indicator_one (MeasurableSet.iUnion hE_meas), ← lt_top_iff_ne_top])
      _ ≤ ∫⁻ x, (limsup E atTop).indicator (1 : α → ℝ≥0∞) x ∂ν :=
          lintegral_mono (limsup_indicator_one_le E)
      _ = ν (limsup E atTop) := lintegral_indicator_one (measurableSet_limsup_nat hE_meas)
  have hle_limsup : ENNReal.ofReal ε ≤ limsup (fun n => ν (E n)) atTop :=
    le_limsup_of_frequently_le (Eventually.of_forall hE_nu).frequently
      (by isBoundedDefault)
  have hε_le_zero : ENNReal.ofReal ε ≤ 0 :=
    (hle_limsup.trans hfatou).trans_eq hnu_limsup
  exact not_lt_of_ge hε_le_zero (ENNReal.ofReal_pos.mpr hε)

/-- **$\varepsilon$-$\delta$ characterization of absolute continuity for finite signed measures**
(Friedman, Theorem 2.12.2, p. 68, specialized to Mathlib's `SignedMeasure α`). If $\mu$ and $\nu$
are finite signed measures such that $\nu(E) = 0$ for every measurable set $E$ with
$|\mu|(E) = 0$ (Friedman's Definition 2.12.1, p. 67), then for every $\varepsilon > 0$ there exists
$\delta > 0$ such that $|\nu|(E) < \varepsilon$ for every measurable set $E$ with
$|\mu|(E) < \delta$.

Note that Friedman's Definition 2.12.1 requires $\nu(E) = 0$ when $|\mu|(E) = 0$, rather than
Mathlib's `ν ≪ᵥ μ` (`∀ E, μ E = 0 → ν E = 0`), which is strictly stronger when $\mu$ has canceling
positive and negative parts (for example on $\{0, 1\}$ with $\mu(\{0\}) = 1$, $\mu(\{1\}) = -1$,
$\nu(\{0\}) = 1$, $\nu(\{1\}) = 0$). -/
theorem exists_delta_totalVariation_of_absolutelyContinuous
    {α : Type*} [MeasurableSpace α] (μ ν : SignedMeasure α)
    (hac : ∀ E, MeasurableSet E → μ.totalVariation E = 0 → ν E = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ E, MeasurableSet E →
        μ.totalVariation E < ENNReal.ofReal δ →
        ν.totalVariation E < ENNReal.ofReal ε := by
  have htv_ac : ν.totalVariation ≪ μ.totalVariation := by
    have hv : ν ≪ᵥ μ.totalVariation.toENNRealVectorMeasure :=
      VectorMeasure.AbsolutelyContinuous.mk fun E hE hzero => by
        rw [Measure.toENNRealVectorMeasure_apply_measurable hE] at hzero
        exact hac E hE hzero
    simpa using (SignedMeasure.absolutelyContinuous_ennreal_iff ν
      μ.totalVariation.toENNRealVectorMeasure).mp hv
  exact exists_delta_of_absolutelyContinuous
    (fun E _ _ => measure_lt_top ν.totalVariation E) htv_ac hε

end AnalysisBase.Lp
