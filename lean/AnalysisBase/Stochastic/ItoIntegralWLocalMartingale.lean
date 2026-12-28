/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ContinuousModification
import AnalysisBase.Stochastic.ItoIntegralWContinuousVersion
import AnalysisBase.Stochastic.ItoIntegralWUniformApprox
import AnalysisBase.Stochastic.LocalMartingaleUniformLimit

/-!
# The Itô integral on `W` is a local martingale

Øksendal, *Stochastic Differential Equations*, Section 3.3, p. 35, after (3.3.1), for `f` in the
class `W_H = ⋂_{T > 0} W_H(0, T)`: "As before there exists a t-continuous version of this integral.
[...] It is, however, a local martingale." The definition of a local martingale is that of
Exercise 7.12, and also Mathlib's `ProbabilityTheory.Locally`.

* **A continuous version on `[0, ∞)`.** The continuous versions on `[0, n]`
  (`exists_continuousOn_itoIntegralW`) agree almost surely at all times of `[0, n]` at once, since
  their paths are continuous there (`ae_forall_mem_eq_of_continuousOn`). On a measurable event of
  full measure they agree for every `n`, and there the version at time `t` is the one on
  `[0, ⌊t⌋ + 1]`; off the event it is `0`.
* **Approximation by continuous martingales.** When `ℱ_0` contains the null sets, for every
  horizon `T` the integral processes of a fast elementary approximation of `f` on `[0, T]`, set to
  `0` on a null set of `ℱ_0`, are martingales with every path continuous, start at `0`, and
  converge to a continuous version `M` uniformly on `[0, T]` almost surely
  (`exists_martingale_tendstoUniformlyOn_itoIntegralW`).
* **Localization.** A process with measurable values and continuous paths that is approximated in
  this way is a local martingale (`localMartingale_of_forall_tendstoUniformlyOn`,
  `locally_martingale_of_forall_tendstoUniformlyOn`): it is adapted, and it is stopped at the
  times `τ_k` when `|M|` first reaches `k + 1`. The approximating martingales are stopped at
  `τ_k` and at their own first time at level `k + 2`, which bounds them, and pass the martingale
  property to the limit by bounded convergence.

## Main results

* `AnalysisBase.Stochastic.exists_continuous_itoIntegralW`: the continuous version on `[0, ∞)`.
* `AnalysisBase.Stochastic.localMartingale_itoIntegralW`: the integral is a local martingale, in
  the definition of Øksendal's Exercise 7.12.
* `AnalysisBase.Stochastic.locally_martingale_itoIntegralW`: the same with Mathlib's
  `ProbabilityTheory.Locally`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **Gluing versions continuous on `[0, n]`.** If, for every `n`, the process `J n` has
measurable values and paths continuous on `[0, n]`, and on a measurable event `G` the paths of
`J n` and `J (n + 1)` agree on `[0, n]` for every `n`, then there is a process with measurable
values and every path continuous that is `J n` on `[0, n]` on `G`: it is `J (⌊t⌋ + 1) t` on `G`
and `0` off `G`. -/
private lemma exists_glue_continuousOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {J : ℕ → ℝ≥0 → Ω → ℝ} (hJm : ∀ n t, Measurable (J n t))
    (hJc : ∀ n ω, ContinuousOn (fun t ↦ J n t ω) (Icc 0 n))
    {G : Set Ω} (hG : MeasurableSet G)
    (hJG : ∀ ω ∈ G, ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) n, J n t ω = J (n + 1) t ω) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (M t)) ∧ (∀ ω, Continuous fun t ↦ M t ω) ∧
      ∀ ω ∈ G, ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) n, M t ω = J n t ω := by
  set M : ℝ≥0 → Ω → ℝ := fun t ↦ G.indicator (J (⌊t⌋₊ + 1) t) with hM
  -- on `G`, the paths of `J m` and `J n` agree on `[0, n]` for `n ≤ m`
  have hmono : ∀ ω ∈ G, ∀ n m : ℕ, n ≤ m → ∀ t ∈ Icc (0 : ℝ≥0) n, J m t ω = J n t ω := by
    intro ω hω n m hnm t ht
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      have htm : t ∈ Icc (0 : ℝ≥0) m := ⟨ht.1, ht.2.trans (Nat.cast_le.2 hnm)⟩
      rw [← hJG ω hω m t htm, ih]
  -- on `G`, `M` is `J m` at every time `t ≤ m`
  have hMJ : ∀ ω ∈ G, ∀ m : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) m, M t ω = J m t ω := by
    intro ω hω m t ht
    have hft : t ∈ Icc (0 : ℝ≥0) ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0) :=
      ⟨zero_le, by exact_mod_cast (Nat.lt_floor_add_one t).le⟩
    simp only [hM, Set.indicator_of_mem hω]
    rcases le_total (⌊t⌋₊ + 1) m with h | h
    · exact (hmono ω hω _ m h t hft).symm
    · exact hmono ω hω m _ h t ht
  refine ⟨M, fun t ↦ (hJm _ t).indicator hG, fun ω ↦ ?_, hMJ⟩
  by_cases hω : ω ∈ G
  · refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
    -- near `t₀`, the path of `M` is that of `J m` for `m = ⌊t₀⌋ + 2 > t₀`
    set m : ℕ := ⌊t₀⌋₊ + 2
    have hlt : t₀ < (m : ℝ≥0) := by
      have := Nat.lt_floor_add_one t₀
      simp only [m, Nat.cast_add, Nat.cast_ofNat]
      calc t₀ < ⌊t₀⌋₊ + 1 := this
        _ ≤ ⌊t₀⌋₊ + 2 := by gcongr; norm_num
    have hnhds : Icc (0 : ℝ≥0) m ∈ 𝓝 t₀ :=
      mem_of_superset (Iio_mem_nhds hlt) fun x hx ↦ ⟨zero_le, le_of_lt hx⟩
    have heq : (fun t ↦ J m t ω) =ᶠ[𝓝 t₀] fun t ↦ M t ω :=
      Filter.mem_of_superset hnhds fun t ht ↦ (hMJ ω hω m t ht).symm
    exact ((hJc m ω).continuousAt hnhds).congr heq
  · have : (fun t ↦ M t ω) = fun _ ↦ 0 := by
      funext t
      simp only [hM, Set.indicator_of_notMem hω]
    rw [this]
    exact continuous_const

/-- **The Itô integral on `W` has a continuous version on `[0, ∞)`** (Øksendal, Section 3.3,
p. 35). For a real Brownian motion `B` for `ℱ` with almost surely continuous paths and `f` in
`W(0, T)` for every `T`, there is a process `M` with each `M t` measurable and every path
continuous, such that `M t = ∫_0^t f dB` almost surely for every `t ≥ 0`. -/
theorem exists_continuous_itoIntegralW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {f : ℝ≥0 → Ω → ℝ} (hf : ∀ T, f ∈ itoClassW ℱ P 0 T) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (M t)) ∧ (∀ ω, Continuous fun t ↦ M t ω) ∧
      ∀ t, M t =ᵐ[P] itoIntegralW B ℱ P 0 t f := by
  choose J hJm hJc hJv using fun n : ℕ ↦ exists_continuousOn_itoIntegralW hB hBc (hf n)
  -- consecutive versions agree on `[0, n]` almost surely, for every `n` at once
  have hagree : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) n, J n t ω = J (n + 1) t ω := by
    refine ae_all_iff.2 fun n ↦ ?_
    have hsub : Icc (0 : ℝ≥0) n ⊆ Icc 0 ((n + 1 : ℕ) : ℝ≥0) :=
      Icc_subset_Icc le_rfl (by exact_mod_cast Nat.le_succ n)
    refine ae_forall_mem_eq_of_continuousOn (ae_of_all _ fun ω ↦ hJc n ω)
      (ae_of_all _ fun ω ↦ (hJc (n + 1) ω).mono hsub) fun t ht ↦ ?_
    exact (hJv n t ht).trans (hJv (n + 1) t (hsub ht)).symm
  obtain ⟨G, hGae, hG, hJG⟩ := hagree.exists_measurable_mem
  obtain ⟨M, hMm, hMc, hMJ⟩ := exists_glue_continuousOn hJm hJc hG hJG
  refine ⟨M, hMm, hMc, fun t ↦ ?_⟩
  -- at time `t`, the glued process is the version on `[0, ⌊t⌋ + 1]`, almost surely
  have ht : t ∈ Icc (0 : ℝ≥0) ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0) :=
    ⟨zero_le, by exact_mod_cast (Nat.lt_floor_add_one t).le⟩
  refine EventuallyEq.trans ?_ (hJv _ t ht)
  filter_upwards [hGae] with ω hω
  exact hMJ ω hω _ t ht

/-- For every horizon `T`, continuous martingales starting at `0` converge almost surely to a
continuous version of the integral on `W`, uniformly on `[0, T]`, when `ℱ 0` contains the null
sets. -/
private lemma forall_exists_martingale_tendstoUniformlyOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {f : ℝ≥0 → Ω → ℝ} (hf : ∀ T, f ∈ itoClassW ℱ P 0 T)
    {M : ℝ≥0 → Ω → ℝ} (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hM : ∀ t, M t =ᵐ[P] itoIntegralW B ℱ P 0 t f) (T : ℝ≥0) :
    ∃ I : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, Martingale (I n) ℱ P) ∧
      (∀ n ω, Continuous fun t ↦ I n t ω) ∧ (∀ n ω, I n 0 ω = 0) ∧
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ I n t ω) (fun t ↦ M t ω) atTop (Icc 0 T) := by
  obtain ⟨I, hI, hIc, hI0, -, hIM⟩ := exists_martingale_tendstoUniformlyOn_itoIntegralW hB hBc
    hnull (hf T) (ae_of_all _ fun ω ↦ (hMc ω).continuousOn) fun t _ ↦ hM t
  exact ⟨I, hI, hIc, hI0, hIM⟩

/-- **The Itô integral on `W` is a local martingale** (Øksendal, Section 3.3, p. 35, with the
definition of Exercise 7.12). For a real Brownian motion `B` for `ℱ` with almost surely continuous
paths, a filtration whose `ℱ 0` contains the null sets, `f` in `W(0, T)` for every `T`, and a
version `M` of `t ↦ ∫_0^t f dB` with measurable values and continuous paths, `M` is adapted and
there are stopping times `τ_k`, increasing in `k`, with `τ_k → ∞` almost surely and
`t ↦ M_{t ∧ τ_k}` a martingale for every `k`. -/
theorem localMartingale_itoIntegralW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {f : ℝ≥0 → Ω → ℝ} (hf : ∀ T, f ∈ itoClassW ℱ P 0 T)
    {M : ℝ≥0 → Ω → ℝ} (hMm : ∀ t, Measurable (M t)) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hM : ∀ t, M t =ᵐ[P] itoIntegralW B ℱ P 0 t f) :
    Adapted ℱ M ∧ ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ k, IsStoppingTime ℱ (τ k)) ∧
      (∀ ω, Monotone fun k ↦ τ k ω) ∧ (∀ᵐ ω ∂P, Tendsto (fun k ↦ τ k ω) atTop (𝓝 ⊤)) ∧
      ∀ k, Martingale (stoppedProcess M (τ k)) ℱ P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hA, τ, hτ, hmono, hlim, hmart⟩ := localMartingale_of_forall_tendstoUniformlyOn hnull
    hMm hMc (forall_exists_martingale_tendstoUniformlyOn hB hBc hnull hf hMc hM)
  exact ⟨hA, τ, hτ, hmono, ae_of_all _ hlim, hmart⟩

/-- **The Itô integral on `W` is a local martingale**, with Mathlib's definition
`ProbabilityTheory.Locally` (Øksendal, Section 3.3, p. 35): under the hypotheses of
`localMartingale_itoIntegralW`, `M` is locally a martingale for `ℱ`. -/
theorem locally_martingale_itoIntegralW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {f : ℝ≥0 → Ω → ℝ} (hf : ∀ T, f ∈ itoClassW ℱ P 0 T)
    {M : ℝ≥0 → Ω → ℝ} (hMm : ∀ t, Measurable (M t)) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hM : ∀ t, M t =ᵐ[P] itoIntegralW B ℱ P 0 t f) :
    Locally (fun X ↦ Martingale X ℱ P) ℱ M P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  exact locally_martingale_of_forall_tendstoUniformlyOn hnull hMm hMc
    (forall_exists_martingale_tendstoUniformlyOn hB hBc hnull hf hMc hM)

end AnalysisBase.Stochastic
