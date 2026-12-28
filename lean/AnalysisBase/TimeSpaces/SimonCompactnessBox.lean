/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.TimeSpaces.SimonCompactness
import AnalysisBase.Sobolev.BoxSobolevRellichSub

/-!
# Compactness in `L¹(0,T; L^p(Ω))` for `C¹` functions on a space-time box

The conclusion of `u:localized-compactness` (lines 2250-2260 of `GomesRicciardi2026`), for the
classical `C¹` functions `uⁿ` of the paper, on the space-time box `[0,T] × Ω̄`,
`Ω = ∏ (aᵢ, bᵢ) ⊆ ℝ^{n+1}`: if `uⁿ` is bounded in `L¹(0,T; W^{1,r}(Ω))` and `∂ₜ uⁿ` is bounded in
`L¹((0,T) × Ω)`, then for every `1 ≤ p < ∞` with `p < r N / (N - r)` when `r < N` a subsequence of
`uⁿ` converges in `L¹(0,T; L^p(Ω))` to a function `F`, and a further subsequence converges in
`L^p(Ω)` for almost every time (`simon_Lp_compact_c1`).

This replaces the conditional lemma announced in `SimonCompactness.lean`: the spatial embedding is
now supplied by `BoxSobolevEmbedding`. The proof follows `GR-BOX-3`: the `L¹` compactness
(`simon_L1_compact_c1`), a measurable representative `F` and an almost everywhere convergent
subsequence, the bound `∫₀ᵀ ‖F(t)‖_{L^{p'}} dt ≤ liminf ∫₀ᵀ ‖uⁿ(t)‖_{L^{p'}} dt` (Fatou in `x`, then
in `t`) with `p' > p` an exponent of the embedding, and the time-integrated Lyapunov inequality
(`timeLp_le_interp_measurable`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.TimeSpaces

noncomputable section

section Slices

variable {N : ℕ}

theorem contDiff_cons (t : ℝ) :
    ContDiff ℝ ∞ (fun x : Fin N → ℝ => (Fin.cons t x : Fin (N + 1) → ℝ)) :=
  contDiff_pi.2 fun j => by
    refine Fin.cases ?_ ?_ j
    · simpa using contDiff_const
    · intro i; simpa using contDiff_apply ℝ (fun _ : Fin N => ℝ) i

theorem cons_add_smul_single (t : ℝ) (x : Fin N → ℝ) (i : Fin N) (s : ℝ) :
    (Fin.cons t (x + s • Pi.single i 1) : Fin (N + 1) → ℝ) =
      (Fin.cons t x : Fin (N + 1) → ℝ) + s • Pi.single i.succ 1 := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp
  · intro k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk, Fin.succ_inj]

/-- **The derivative of a slice.** For `u` of class `C¹` on the space-time box,
`∂ᵢ (u(t, ·)) = (∂_{i+1} u)(t, ·)`. -/
theorem fderiv_slice {u : (Fin (N + 1) → ℝ) → ℝ} {t : ℝ} (hu : ContDiff ℝ 1 u) (x : Fin N → ℝ)
    (i : Fin N) :
    fderiv ℝ (fun y : Fin N → ℝ => u (Fin.cons t y)) x (Pi.single i 1) =
      fderiv ℝ u (Fin.cons t x) (Pi.single i.succ 1) := by
  have hd : DifferentiableAt ℝ (fun y : Fin N → ℝ => u (Fin.cons t y)) x :=
    (hu.comp ((contDiff_cons t).of_le (by simp))).differentiable (by simp) x
  have h1 : HasDerivAt (fun s : ℝ => u (Fin.cons t (x + s • Pi.single i 1)))
      (fderiv ℝ (fun y : Fin N → ℝ => u (Fin.cons t y)) x (Pi.single i 1)) 0 := by
    have h : HasDerivAt (fun s : ℝ => x + s • (Pi.single i 1 : Fin N → ℝ)) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Fin N → ℝ)).const_add x
    have h2 : HasFDerivAt (fun y : Fin N → ℝ => u (Fin.cons t y))
        (fderiv ℝ (fun y : Fin N → ℝ => u (Fin.cons t y)) x) (x + (0 : ℝ) • Pi.single i 1) := by
      simpa using hd.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h
  have h2 : HasDerivAt (fun s : ℝ => u (Fin.cons t x + s • Pi.single i.succ 1))
      (fderiv ℝ u (Fin.cons t x) (Pi.single i.succ 1)) 0 := by
    have h : HasDerivAt (fun s : ℝ => (Fin.cons t x : Fin (N + 1) → ℝ) +
        s • (Pi.single i.succ 1 : Fin (N + 1) → ℝ)) (Pi.single i.succ 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single i.succ 1 : Fin (N + 1) → ℝ)).const_add (Fin.cons t x : Fin (N + 1) → ℝ)
    have h3 : HasFDerivAt u (fderiv ℝ u (Fin.cons t x))
        ((Fin.cons t x : Fin (N + 1) → ℝ) + (0 : ℝ) • Pi.single i.succ 1) := by
      simpa using (hu.differentiable (by simp) _).hasFDerivAt
    exact h3.comp_hasDerivAt 0 h
  simp only [cons_add_smul_single] at h1
  exact h1.unique h2

end Slices

section Interpolation

variable {N : ℕ}

/-- **Interpolation in time for slices of a measurable function** (the proof of
`timeLp_le_interp`, which assumes continuity only for measurability). -/
theorem timeLp_le_interp_measurable (a b : Fin N → ℝ) (T : ℝ) {F : (Fin (N + 1) → ℝ) → ℝ}
    (hF : Measurable F) {p p' : ℝ≥0∞} (hp't : p' ≠ ⊤) (hp'0 : p' ≠ 0) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * p'⁻¹) :
    ∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) p (volume.restrict (Icc a b)) ≤
      (∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) 1 (volume.restrict (Icc a b))) ^
        (1 - θ) *
      (∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) p' (volume.restrict (Icc a b))) ^
        θ := by
  refine lintegral_le_rpow_mul_rpow ?_ ?_ hθ0 hθ1 fun t => ?_
  · exact (measurable_sliceNorm _ hF one_ne_zero ENNReal.one_ne_top).aemeasurable
  · exact (measurable_sliceNorm _ hF hp'0 hp't).aemeasurable
  · exact AnalysisBase.Lp.eLpNorm_lyapunov one_ne_zero hp'0 hθ0.le hθ1.le hp
      (hF.comp (continuous_cons t).measurable).aestronglyMeasurable

/-- The interpolation parameter: `1 < p < p' < ∞` gives `θ ∈ (0,1)` with
`1/p = (1 - θ) + θ/p'`. -/
theorem exists_theta {p q : ℝ≥0∞} (hp1 : 1 < p) (hpq : p < q) (hq_top : q ≠ ⊤) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * q⁻¹ := by
  have hp_top : p ≠ ⊤ := (hpq.trans_le le_top).ne_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans (hp1.trans hpq)).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp1
  have hpqr : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).2 hpq
  have hqr : 1 < q.toReal := hpr.trans hpqr
  have hip : 0 < 1 - 1 / p.toReal := by
    rw [sub_pos]; exact (div_lt_one (by linarith)).2 hpr
  have hiq : 0 < 1 - 1 / q.toReal := by
    rw [sub_pos]; exact (div_lt_one (by linarith)).2 hqr
  have hlt : 1 - 1 / p.toReal < 1 - 1 / q.toReal := by
    have : 1 / q.toReal < 1 / p.toReal := one_div_lt_one_div_of_lt (by linarith) hpqr
    linarith
  refine ⟨(1 - 1 / p.toReal) / (1 - 1 / q.toReal), div_pos hip hiq,
    (div_lt_one hiq).2 hlt, ?_⟩
  set θ := (1 - 1 / p.toReal) / (1 - 1 / q.toReal) with hθ
  have hθ0 : 0 < θ := div_pos hip hiq
  have hθ1 : θ < 1 := (div_lt_one hiq).2 hlt
  have key : θ * (1 - 1 / q.toReal) = 1 - 1 / p.toReal := div_mul_cancel₀ _ hiq.ne'
  have hreal : 1 / p.toReal = (1 - θ) + θ * (1 / q.toReal) := by linarith [key]
  have hpi : p⁻¹ = ENNReal.ofReal (1 / p.toReal) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_toReal hp_top]
  have hqi : q⁻¹ = ENNReal.ofReal (1 / q.toReal) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_toReal hq_top]
  have h1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ1.le
  have h2 : 0 ≤ θ * (1 / q.toReal) := mul_nonneg hθ0.le (by positivity)
  have hfin : ENNReal.ofReal (1 / p.toReal) = ENNReal.ofReal (1 - θ) +
      ENNReal.ofReal θ * ENNReal.ofReal (1 / q.toReal) := by
    rw [← ENNReal.ofReal_mul hθ0.le, ← ENNReal.ofReal_add h1 h2, ← hreal]
  rw [hpi, hqi, inv_one, mul_one]
  exact hfin

/-- From convergence of integrals to `0` extract a subsequence converging almost everywhere. -/
theorem exists_subseq_ae_tendsto_zero {μ : Measure ℝ} {g : ℕ → ℝ → ℝ≥0∞}
    (hg : ∀ k, Measurable (g k)) (h : Tendsto (fun k => ∫⁻ t, g k t ∂μ) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ t ∂μ, Tendsto (fun j => g (ψ j) t) atTop (𝓝 0) := by
  have hev : ∀ j : ℕ, ∀ᶠ k in atTop, ∫⁻ t, g k t ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ j := fun j =>
    eventually_atTop.2 ((ENNReal.tendsto_atTop_zero.1 h) _ (ENNReal.pow_pos (by simp) j))
  obtain ⟨ψ, hψ, hψj⟩ := Filter.extraction_forall_of_eventually hev
  refine ⟨ψ, hψ, ?_⟩
  have hsum : ∫⁻ t, ∑' j, g (ψ j) t ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun j => (hg (ψ j)).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hψj)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    simp
  have hae := ae_lt_top (Measurable.ennreal_tsum fun j => hg (ψ j)) hsum
  filter_upwards [hae] with t ht
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne

end Interpolation

section Main

variable {n : ℕ}

open AnalysisBase.Sobolev AnalysisBase.Sobolev.BoxSobolev AnalysisBase.Domains

/-- **The spatial Sobolev inequality for a `C¹` function on the closed box.** If
`‖value u‖_{L^q} ≤ C ‖u‖_{W^{1,r}}` on `W^{1,r}(Ω)`, then a `C¹` function `w` satisfies
`‖w‖_{L^q(Ω)} ≤ C (‖w‖_{L^r(Ω)} + ∑ᵢ ‖∂ᵢ w‖_{L^r(Ω)})`. -/
theorem eLpNorm_le_of_contDiff {a b : Fin (n + 1) → ℝ} (hlt : ∀ i, a i < b i)
    {r q : ℝ≥0∞} [Fact (1 ≤ r)] {C : ℝ}
    (hE : ∀ u : BoxW1p a b r, eLpNorm (⇑(value u)) q (boxMeasure a b) ≤
      ENNReal.ofReal C * ENNReal.ofReal ‖u‖)
    {w : (Fin (n + 1) → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) :
    eLpNorm w q (volume.restrict (Icc a b)) ≤ ENNReal.ofReal C *
      (eLpNorm w r (volume.restrict (Icc a b)) +
        ∑ i, eLpNorm (fun x => fderiv ℝ w x (Pi.single i 1)) r (volume.restrict (Icc a b))) := by
  have hat : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 w x := fun x _ => hw.contDiffAt
  set U := ofContDiffAt (fun i => (hlt i).le) hat r with hU
  rw [← boxMeasure_eq_restrict_Icc]
  have e0 : value U =ᵐ[boxMeasure a b] w := value_ofContDiffAt (fun i => (hlt i).le) hat r
  have e1 : ∀ i, BoxSobolev.gradient i U =ᵐ[boxMeasure a b] fun x => fderiv ℝ w x (Pi.single i 1) :=
    gradient_ofContDiffAt (fun i => (hlt i).le) hat r
  have hv : eLpNorm w r (boxMeasure a b) = ENNReal.ofReal ‖value U‖ := by
    rw [← eLpNorm_coe_eq, eLpNorm_congr_ae e0]
  have hg : ∀ i, eLpNorm (fun x => fderiv ℝ w x (Pi.single i 1)) r (boxMeasure a b) =
      ENNReal.ofReal ‖BoxSobolev.gradient i U‖ := fun i => by
    rw [← eLpNorm_coe_eq, eLpNorm_congr_ae (e1 i)]
  set S := eLpNorm w r (boxMeasure a b) +
    ∑ i, eLpNorm (fun x => fderiv ℝ w x (Pi.single i 1)) r (boxMeasure a b) with hS
  have hSfin : S ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · rw [hv]; exact ENNReal.ofReal_ne_top
    · exact (ENNReal.sum_lt_top.2 fun i _ => by rw [hg i]; exact ENNReal.ofReal_lt_top).ne
  have hUS : ‖U‖ ≤ S.toReal := by
    rw [norm_boxW1p_le_iff _ ENNReal.toReal_nonneg]
    refine ⟨?_, fun i => ?_⟩
    · have : ENNReal.ofReal ‖value U‖ ≤ S := by rw [← hv]; exact le_self_add
      exact (ENNReal.ofReal_le_iff_le_toReal hSfin).1 this
    · have : ENNReal.ofReal ‖BoxSobolev.gradient i U‖ ≤ S := by
        rw [← hg i]
        exact (Finset.single_le_sum (f := fun i => eLpNorm (fun x => fderiv ℝ w x (Pi.single i 1))
          r (boxMeasure a b)) (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_add_self
      exact (ENNReal.ofReal_le_iff_le_toReal hSfin).1 this
  calc eLpNorm w q (boxMeasure a b) = eLpNorm (⇑(value U)) q (boxMeasure a b) :=
        (eLpNorm_congr_ae e0).symm
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ‖U‖ := hE U
    _ ≤ ENNReal.ofReal C * S := by
        refine mul_le_mul' le_rfl ?_
        rw [← ENNReal.ofReal_toReal hSfin]
        exact ENNReal.ofReal_le_ofReal hUS

/-- **Compactness in `L¹(0,T; L^p(Ω))` for `C¹` functions on a space-time box**
(`u:localized-compactness`, lines 2250-2260 of `GomesRicciardi2026`).

Let `Ω = ∏ (aᵢ, bᵢ) ⊆ ℝ^{n+1}`, `1 ≤ r < ∞`, and `uₖ` functions of class `C¹` on the space-time
box `[0,T] × Ω̄` (time is the coordinate `0` of `Fin (n + 2) → ℝ`) with

* `∫₀ᵀ ‖uₖ(t)‖_{L^r(Ω)} dt ≤ C` and `∫₀ᵀ ‖∂_{xᵢ} uₖ(t)‖_{L^r(Ω)} dt ≤ C` (the `L¹(0,T; W^{1,r}(Ω))`
  bound), and
* `‖∂ₜ uₖ‖_{L¹((0,T) × Ω)} ≤ C`.

Let `1 ≤ p < ∞`, and `p < N r / (N - r)` if `r < N` (`N = n + 1`). Then a subsequence converges in
`L¹(0,T; L^p(Ω))` to a measurable `F ∈ L¹((0,T) × Ω)`, and a further subsequence converges in
`L^p(Ω)` for almost every `t ∈ (0,T)`. -/
theorem simon_Lp_compact_c1 {n : ℕ} (a b : Fin (n + 1) → ℝ) (hlt : ∀ i, a i < b i) (T : ℝ)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr_top : r ≠ ⊤) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hcrit : r < ((n + 1 : ℕ) : ℝ≥0∞) →
      p < ((n + 1 : ℕ) : ℝ≥0∞) * r / (((n + 1 : ℕ) : ℝ≥0∞) - r))
    {u : ℕ → (Fin (n + 1 + 1) → ℝ) → ℝ} (hu : ∀ k, ContDiff ℝ 1 (u k)) {C : ℝ}
    (hx0 : ∀ k, ∫⁻ t in Icc 0 T, eLpNorm (fun x => u k (Fin.cons t x)) r
      (volume.restrict (Icc a b)) ≤ ENNReal.ofReal C)
    (hxi : ∀ k (i : Fin (n + 1)), ∫⁻ t in Icc 0 T,
      eLpNorm (fun x => fderiv ℝ (u k) (Fin.cons t x) (Pi.single i.succ 1)) r
        (volume.restrict (Icc a b)) ≤ ENNReal.ofReal C)
    (ht : ∀ k, eLpNorm (fun z => fderiv ℝ (u k) z (Pi.single 0 1)) 1
      (volume.restrict (Icc (Fin.cons 0 a : Fin (n + 1 + 1) → ℝ) (Fin.cons T b))) ≤
        ENNReal.ofReal C) :
    ∃ (F : (Fin (n + 1 + 1) → ℝ) → ℝ) (φ : ℕ → ℕ), Measurable F ∧ StrictMono φ ∧
      MemLp F 1 (volume.restrict (Icc (Fin.cons 0 a : Fin (n + 1 + 1) → ℝ) (Fin.cons T b))) ∧
      Tendsto (fun k => ∫⁻ t in Icc 0 T, eLpNorm (fun x => u (φ k) (Fin.cons t x) -
        F (Fin.cons t x)) p (volume.restrict (Icc a b))) atTop (𝓝 0) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
        Tendsto (fun j => eLpNorm (fun x => u (φ (ψ j)) (Fin.cons t x) - F (Fin.cons t x)) p
          (volume.restrict (Icc a b))) atTop (𝓝 0) := by
  classical
  have hr1 : 1 ≤ r := Fact.out
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨F₀, φ₀, hF₀, hφ₀, hconv₀⟩ := simon_L1_compact_c1 a b T hr1 hu hx0 hxi ht
  set μQ : Measure (Fin (n + 1 + 1) → ℝ) :=
    volume.restrict (Icc (Fin.cons 0 a : Fin (n + 1 + 1) → ℝ) (Fin.cons T b)) with hμQ
  set ν : Measure (Fin (n + 1) → ℝ) := volume.restrict (Icc a b) with hν
  -- a measurable representative of the limit
  obtain ⟨F, hFm, hFae⟩ : ∃ F : (Fin (n + 1 + 1) → ℝ) → ℝ, Measurable F ∧ F₀ =ᵐ[μQ] F :=
    ⟨hF₀.aestronglyMeasurable.mk F₀, hF₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hF₀.aestronglyMeasurable.ae_eq_mk⟩
  have hFmem : MemLp F 1 μQ := hF₀.ae_eq hFae
  have hconv1 : Tendsto (fun k => eLpNorm (fun z => u (φ₀ k) z - F z) 1 μQ) atTop (𝓝 0) :=
    hconv₀.congr fun k => eLpNorm_congr_ae (by filter_upwards [hFae] with z hz; simp [hz])
  -- an almost everywhere convergent subsequence
  have hmeasQ : TendstoInMeasure μQ (fun k z => u (φ₀ k) z) atTop F :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hconv1
  obtain ⟨ns, hns, hae⟩ := hmeasQ.exists_seq_tendsto_ae
  set φ : ℕ → ℕ := φ₀ ∘ ns with hφdef
  have hφ : StrictMono φ := hφ₀.comp hns
  have hconv : Tendsto (fun k => eLpNorm (fun z => u (φ k) z - F z) 1 μQ) atTop (𝓝 0) :=
    hconv1.comp hns.tendsto_atTop
  have hae' : ∀ᵐ z ∂μQ, Tendsto (fun j => u (φ j) z) atTop (𝓝 (F z)) := hae
  have hcont : ∀ k, Continuous (u k) := fun k => (hu k).continuous
  have hmeasd : ∀ k, Measurable (fun z => u (φ k) z - F z) := fun k =>
    (hcont _).measurable.sub hFm
  have hmain : Tendsto (fun k => ∫⁻ t in Icc 0 T,
      eLpNorm (fun x => u (φ k) (Fin.cons t x) - F (Fin.cons t x)) p ν) atTop (𝓝 0) := by
    by_cases hpone : p = 1
    · subst hpone
      exact hconv.congr fun k => eLpNorm_one_Icc_cons a b T (hmeasd k)
    have hp1' : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hpone)
    obtain ⟨q₂, hpq₂, hq₂top, CS, hCS, hE⟩ := AnalysisBase.Sobolev.BoxSobolev.exists_embedding_above
      (a := a) (b := b) hlt (r := r) hp1 hp_top hcrit
    obtain ⟨θ, hθ0, hθ1, hθrel⟩ := exists_theta hp1' hpq₂ hq₂top
    have hq₂1 : 1 ≤ q₂ := hp1.trans hpq₂.le
    have hq₂0 : q₂ ≠ 0 := (zero_lt_one.trans_le hq₂1).ne'
    set B : ℝ≥0∞ := ENNReal.ofReal CS *
      (ENNReal.ofReal C + ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal C) with hB
    have hBfin : B ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
        ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top⟩)
    -- the `L¹(0,T; L^{q₂})` bound of the sequence
    have hslice_bound : ∀ k, ∫⁻ t in Icc 0 T, eLpNorm (fun x => u k (Fin.cons t x)) q₂ ν ≤ B := by
      intro k
      have hdc : ∀ i : Fin (n + 1), Measurable
          (fun z => fderiv ℝ (u k) z (Pi.single i.succ 1)) := fun i =>
        (((hu k).continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
      have hpt : ∀ t : ℝ, eLpNorm (fun x => u k (Fin.cons t x)) q₂ ν ≤ ENNReal.ofReal CS *
          (eLpNorm (fun x => u k (Fin.cons t x)) r ν + ∑ i : Fin (n + 1),
            eLpNorm (fun x => fderiv ℝ (u k) (Fin.cons t x) (Pi.single i.succ 1)) r ν) := by
        intro t
        have hw : ContDiff ℝ 1 (fun x : Fin (n + 1) → ℝ => u k (Fin.cons t x)) :=
          (hu k).comp ((contDiff_cons t).of_le (by simp))
        have := eLpNorm_le_of_contDiff hlt hE hw
        simp only [fderiv_slice (hu k)] at this
        exact this
      calc ∫⁻ t in Icc 0 T, eLpNorm (fun x => u k (Fin.cons t x)) q₂ ν
          ≤ ∫⁻ t in Icc 0 T, ENNReal.ofReal CS *
            (eLpNorm (fun x => u k (Fin.cons t x)) r ν + ∑ i : Fin (n + 1),
              eLpNorm (fun x => fderiv ℝ (u k) (Fin.cons t x) (Pi.single i.succ 1)) r ν) :=
            lintegral_mono hpt
        _ = ENNReal.ofReal CS * ((∫⁻ t in Icc 0 T, eLpNorm (fun x => u k (Fin.cons t x)) r ν) +
              ∑ i : Fin (n + 1), ∫⁻ t in Icc 0 T,
                eLpNorm (fun x => fderiv ℝ (u k) (Fin.cons t x) (Pi.single i.succ 1)) r ν) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_left (measurable_sliceNorm ν (hcont k).measurable hr0 hr_top),
              lintegral_finsetSum _ fun i _ =>
                measurable_sliceNorm ν (hdc i) hr0 hr_top]
        _ ≤ B := by
            refine mul_le_mul' le_rfl (add_le_add (hx0 k) ?_)
            calc ∑ i : Fin (n + 1), ∫⁻ t in Icc 0 T,
                  eLpNorm (fun x => fderiv ℝ (u k) (Fin.cons t x) (Pi.single i.succ 1)) r ν
                ≤ ∑ _i : Fin (n + 1), ENNReal.ofReal C := Finset.sum_le_sum fun i _ => hxi k i
              _ = _ := by simp
    -- almost every slice converges almost everywhere
    have hslice_ae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ᵐ x ∂ν,
        Tendsto (fun j => u (φ j) (Fin.cons t x)) atTop (𝓝 (F (Fin.cons t x))) := by
      set Bad : Set (Fin (n + 1 + 1) → ℝ) :=
        {z | ¬ Tendsto (fun j => u (φ j) z) atTop (𝓝 (F z))} with hBad
      have hbad : μQ Bad = 0 := ae_iff.1 hae'
      set Bm := toMeasurable μQ Bad with hBm
      have hBm0 : μQ Bm = 0 := by rw [hBm, measure_toMeasurable]; exact hbad
      have hmBm : MeasurableSet Bm := measurableSet_toMeasurable _ _
      have hind : Measurable (Bm.indicator (1 : (Fin (n + 1 + 1) → ℝ) → ℝ≥0∞)) :=
        measurable_one.indicator hmBm
      have h1 : ∫⁻ t in Icc 0 T, ∫⁻ x in Icc a b, Bm.indicator 1 (Fin.cons t x) = 0 := by
        rw [← lintegral_Icc_cons a b T hind]
        rw [lintegral_indicator_one hmBm]
        exact hBm0
      have hmeas2 : Measurable (fun t : ℝ => ∫⁻ x in Icc a b, Bm.indicator 1 (Fin.cons t x)) :=
        Measurable.lintegral_prod_right' (f := fun q : ℝ × (Fin (n + 1) → ℝ) =>
          Bm.indicator 1 (Fin.cons q.1 q.2 : Fin (n + 1 + 1) → ℝ))
          (hind.comp measurable_cons_prod)
      filter_upwards [(lintegral_eq_zero_iff hmeas2).1 h1] with t ht
      have ht' := (lintegral_eq_zero_iff (hind.comp (continuous_cons t).measurable)).1 ht
      filter_upwards [ht'] with x hx
      simp only [Function.comp_apply, Pi.zero_apply] at hx
      by_contra hcon
      have hmem : (Fin.cons t x : Fin (n + 1 + 1) → ℝ) ∈ Bad := hcon
      have := subset_toMeasurable μQ Bad hmem
      rw [← hBm] at this
      simp [Set.indicator_of_mem this] at hx
    -- Fatou: the limit has the same bound
    have hF_L : ∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) q₂ ν ≤ B := by
      calc ∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) q₂ ν
          ≤ ∫⁻ t in Icc 0 T, Filter.liminf
              (fun j => eLpNorm (fun x => u (φ j) (Fin.cons t x)) q₂ ν) atTop := by
            refine lintegral_mono_ae ?_
            filter_upwards [hslice_ae] with t ht
            exact Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun j x => u (φ j) (Fin.cons t x))
              (fun j => ((hcont _).comp (continuous_cons t)).aestronglyMeasurable)
              (fun x => F (Fin.cons t x))
              ((hFm.comp (continuous_cons t).measurable).aestronglyMeasurable) ht
        _ ≤ Filter.liminf (fun j => ∫⁻ t in Icc 0 T,
              eLpNorm (fun x => u (φ j) (Fin.cons t x)) q₂ ν) atTop :=
            lintegral_liminf_le fun j =>
              measurable_sliceNorm ν (hcont _).measurable hq₂0 hq₂top
        _ ≤ B := liminf_le_of_frequently_le' (Frequently.of_forall fun j => hslice_bound (φ j))
    have hdiff_bound : ∀ k, ∫⁻ t in Icc 0 T,
        eLpNorm (fun x => u (φ k) (Fin.cons t x) - F (Fin.cons t x)) q₂ ν ≤ B + B := by
      intro k
      calc ∫⁻ t in Icc 0 T, eLpNorm (fun x => u (φ k) (Fin.cons t x) - F (Fin.cons t x)) q₂ ν
          ≤ ∫⁻ t in Icc 0 T, (eLpNorm (fun x => u (φ k) (Fin.cons t x)) q₂ ν +
              eLpNorm (fun x => F (Fin.cons t x)) q₂ ν) :=
            lintegral_mono fun t => eLpNorm_sub_le
              (f := fun x => u (φ k) (Fin.cons t x)) (g := fun x => F (Fin.cons t x)) hq₂1
        _ = (∫⁻ t in Icc 0 T, eLpNorm (fun x => u (φ k) (Fin.cons t x)) q₂ ν) +
              ∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) q₂ ν :=
            lintegral_add_left (measurable_sliceNorm ν (hcont _).measurable hq₂0 hq₂top) _
        _ ≤ B + B := add_le_add (hslice_bound _) hF_L
    -- interpolation
    have hbound : ∀ k, ∫⁻ t in Icc 0 T,
        eLpNorm (fun x => u (φ k) (Fin.cons t x) - F (Fin.cons t x)) p ν ≤
        eLpNorm (fun z => u (φ k) z - F z) 1 μQ ^ (1 - θ) * (B + B) ^ θ := by
      intro k
      have h1 := timeLp_le_interp_measurable a b T (hmeasd k) hq₂top hq₂0 hθ0 hθ1 hθrel
      rw [← eLpNorm_one_Icc_cons a b T (hmeasd k)] at h1
      exact h1.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hdiff_bound k) hθ0.le))
    have hrpow : Tendsto (fun k => eLpNorm (fun z => u (φ k) z - F z) 1 μQ ^ (1 - θ)) atTop
        (𝓝 0) := by
      have h := ((ENNReal.continuous_rpow_const (y := 1 - θ)).tendsto (0 : ℝ≥0∞)).comp hconv
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (sub_pos.2 hθ1)] using h
    have hBB : (B + B) ^ θ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hθ0.le (ENNReal.add_ne_top.2 ⟨hBfin, hBfin⟩)
    have hmaj : Tendsto (fun k => eLpNorm (fun z => u (φ k) z - F z) 1 μQ ^ (1 - θ) *
        (B + B) ^ θ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hrpow (Or.inr hBB)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun _ => zero_le) hbound
  refine ⟨F, φ, hFm, hφ, hFmem, hmain, ?_⟩
  exact exists_subseq_ae_tendsto_zero (μ := volume.restrict (Icc (0 : ℝ) T))
    (g := fun k t => eLpNorm (fun x => u (φ k) (Fin.cons t x) - F (Fin.cons t x)) p ν)
    (fun k => measurable_sliceNorm ν (hmeasd k) hp0 hp_top) hmain

end Main

end

end AnalysisBase.TimeSpaces
