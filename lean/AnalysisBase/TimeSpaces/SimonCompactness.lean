/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxRellich
import AnalysisBase.Lp.Lyapunov

/-!
# Compactness in time for `C¹` functions on a space-time box

The form of Simon's compactness theorem used in `u:localized-compactness` (lines 2250-2260 of
`GomesRicciardi2026`) for classical `C¹` functions on the space-time box `[0,T] × Ω̄`,
`Ω = ∏ (aᵢ, bᵢ)`: a sequence bounded in `L¹(0,T; W^{1,r}(Ω))` with `∂_t u` bounded in
`L¹((0,T) × Ω)` has a subsequence converging in `L¹((0,T) × Ω)`
(`simon_L1_compact_c1`). The time-integrated interpolation inequality that upgrades `L¹` to
`L¹(0,T; L^p)` (`timeLp_le_interp`, from Lyapunov's inequality slice by slice and Hölder in `t`) is
proved too; the remaining step, which needs the spatial embedding `W^{1,r}(Ω) ↪ L^{p'}(Ω)` of packet
L5 as a hypothesis, is described in `docs/proposals/GR-BOX-3.md`.

The space-time box is the box `Set.Icc (Fin.cons 0 a) (Fin.cons T b)` of `Fin (N + 1) → ℝ`, time
being coordinate `0` and space coordinates `1, …, N` (`Fin.succ i`), the carrier of
`Sobolev/BoxRellich.lean`, whose `C¹` Rellich theorem is the compactness input. The bridge between
integrals over the space-time box and iterated integrals `∫ dt ∫ dx` is `lintegral_Icc_cons`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AnalysisBase.TimeSpaces

noncomputable section

variable {N : ℕ}

/-- **Fubini on the space-time box.** Integrals over `Set.Icc (Fin.cons 0 a) (Fin.cons T b)` in
`Fin (N + 1) → ℝ` are iterated integrals over time and space. -/
theorem lintegral_Icc_cons (a b : Fin N → ℝ) (T : ℝ) {G : (Fin (N + 1) → ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ z in Icc (Fin.cons 0 a : Fin (N + 1) → ℝ) (Fin.cons T b), G z =
      ∫⁻ t in Icc 0 T, ∫⁻ x in Icc a b, G (Fin.cons t x) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
  have hset : Icc (Fin.cons 0 a : Fin (N + 1) → ℝ) (Fin.cons T b) =
      e ⁻¹' (Icc 0 T ×ˢ Icc a b) := by
    ext z
    simp only [mem_Icc, mem_preimage, mem_prod, Pi.le_def, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, e, MeasurableEquiv.piFinSuccAbove_apply]
    tauto
  have h1 := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun p => G (e.symm p)) (Icc 0 T ×ˢ Icc a b)
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  rw [hset, h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p => G (e.symm p)) ((hG.comp e.symm.measurable).aemeasurable)]
  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem continuous_cons (t : ℝ) :
    Continuous (fun x : Fin N → ℝ => (Fin.cons t x : Fin (N + 1) → ℝ)) :=
  continuous_pi fun j => by
    refine Fin.cases ?_ ?_ j
    · simpa using continuous_const
    · intro i; simpa using continuous_apply i

/-- The `L¹` norm over the space-time box is the time integral of the `L¹` norms of the slices. -/
theorem eLpNorm_one_Icc_cons (a b : Fin N → ℝ) (T : ℝ) {F : (Fin (N + 1) → ℝ) → ℝ}
    (hF : Measurable F) :
    eLpNorm F 1 (volume.restrict (Icc (Fin.cons 0 a : Fin (N + 1) → ℝ) (Fin.cons T b))) =
      ∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) 1 (volume.restrict (Icc a b)) := by
  rw [eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable]
  refine (lintegral_Icc_cons a b T hF.enorm).trans ?_
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  exact (eLpNorm_one_eq_lintegral_enorm
    (hF.comp (continuous_cons t).measurable).aestronglyMeasurable).symm

theorem exponent_nonneg {r : ℝ≥0∞} (hr : 1 ≤ r) : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / r.toReal := by
  by_cases hrt : r = ⊤
  · simp [hrt]
  · have : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
    simp only [ENNReal.toReal_one, div_one]
    rw [sub_nonneg]
    exact div_le_one_of_le₀ (by simpa using this) (by simp)

/-- The space-time `L¹` norm is controlled by the time integral of the `L^r` norms of slices. -/
theorem eLpNorm_one_Icc_cons_le (a b : Fin N → ℝ) (T : ℝ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {F : (Fin (N + 1) → ℝ) → ℝ} (hF : Continuous F) :
    eLpNorm F 1 (volume.restrict (Icc (Fin.cons 0 a : Fin (N + 1) → ℝ) (Fin.cons T b))) ≤
      (∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) r (volume.restrict (Icc a b))) *
        volume (Icc a b) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / r.toReal) := by
  rw [eLpNorm_one_Icc_cons a b T hF.measurable]
  calc ∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) 1 (volume.restrict (Icc a b))
      ≤ ∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) r (volume.restrict (Icc a b)) *
          volume (Icc a b) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / r.toReal) := by
        refine lintegral_mono fun t => ?_
        have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Icc a b))
          (p := 1) (q := r) hr (hF.comp (continuous_cons t)).aestronglyMeasurable
        rw [Measure.restrict_apply_univ] at this
        exact this
    _ = _ := lintegral_mul_const' _ _
        (ENNReal.rpow_ne_top_of_nonneg (exponent_nonneg hr) measure_Icc_lt_top.ne)

/-- **Compactness in `L¹` of the space-time box.** Let `u_k` be `C¹` functions on `Fin (N+1) → ℝ`
(time is coordinate `0`), with, for `r ≥ 1`,

* `∫₀ᵀ ‖u_k(t)‖_{L^r(Ω)} dt ≤ C` and `∫₀ᵀ ‖∂_{xᵢ} u_k(t)‖_{L^r(Ω)} dt ≤ C` for every `i` (the
  `L¹(0,T; W^{1,r}(Ω))` bound of the paper, for each piece of the `W^{1,r}` norm), where
  `Ω = ∏ (aᵢ, bᵢ)` and the partial derivatives are those of the space-time function, and
* `‖∂_t u_k‖_{L¹((0,T) × Ω)} ≤ C` (the `L¹(0,T; L¹(Ω))` bound on `u_t`).

Then a subsequence converges in `L¹((0,T) × Ω)` to some `F ∈ L¹`. This is the `L¹(Q)` half of
`u:localized-compactness`: Simon's Corollary 4 / Theorem 5 for `C¹` functions with `p = 1`. -/
theorem simon_L1_compact_c1 (a b : Fin N → ℝ) (T : ℝ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {u : ℕ → (Fin (N + 1) → ℝ) → ℝ} (hu : ∀ k, ContDiff ℝ 1 (u k)) {C : ℝ}
    (hx0 : ∀ k, ∫⁻ t in Icc 0 T, eLpNorm (fun x => u k (Fin.cons t x)) r
      (volume.restrict (Icc a b)) ≤ ENNReal.ofReal C)
    (hxi : ∀ k (i : Fin N), ∫⁻ t in Icc 0 T,
      eLpNorm (fun x => fderiv ℝ (u k) (Fin.cons t x) (Pi.single i.succ 1)) r
        (volume.restrict (Icc a b)) ≤ ENNReal.ofReal C)
    (ht : ∀ k, eLpNorm (fun z => fderiv ℝ (u k) z (Pi.single 0 1)) 1
      (volume.restrict (Icc (Fin.cons 0 a : Fin (N + 1) → ℝ) (Fin.cons T b))) ≤
        ENNReal.ofReal C) :
    ∃ (F : (Fin (N + 1) → ℝ) → ℝ) (φ : ℕ → ℕ),
      MemLp F 1 (volume.restrict (Icc (Fin.cons 0 a : Fin (N + 1) → ℝ) (Fin.cons T b))) ∧
      StrictMono φ ∧ Tendsto (fun k => eLpNorm (fun z => u (φ k) z - F z) 1
        (volume.restrict (Icc (Fin.cons 0 a : Fin (N + 1) → ℝ) (Fin.cons T b)))) atTop (𝓝 0) := by
  set μ := volume.restrict (Icc (Fin.cons 0 a : Fin (N + 1) → ℝ) (Fin.cons T b)) with hμ
  have hc : ∀ k, Continuous (u k) := fun k => (hu k).continuous
  have hdc : ∀ k j, Continuous (fun z => fderiv ℝ (u k) z (Pi.single j 1)) := fun k j =>
    ((hu k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hmem : ∀ k, MemLp (u k) 1 μ := fun k => memLp_one_iff_integrable.2 (hc k).integrableOn_Icc
  set cr := volume (Icc a b) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / r.toReal) with hcr
  have hcr_ne : cr ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (exponent_nonneg hr) measure_Icc_lt_top.ne
  set B : ℝ≥0∞ := ((N + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal C * cr) + ENNReal.ofReal C with hB
  have hB_ne : B ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) hcr_ne),
      by simp⟩
  have hbound : ∀ k, eLpNorm (u k) 1 μ + ∑ j : Fin (N + 1),
      eLpNorm (fun z => fderiv ℝ (u k) z (Pi.single j 1)) 1 μ ≤ ENNReal.ofReal B.toReal := by
    intro k
    rw [ENNReal.ofReal_toReal hB_ne, Fin.sum_univ_succ, hB]
    have e0 : eLpNorm (u k) 1 μ ≤ ENNReal.ofReal C * cr :=
      (eLpNorm_one_Icc_cons_le a b T hr (hc k)).trans
        (mul_le_mul' (hx0 k) le_rfl)
    have et : eLpNorm (fun z => fderiv ℝ (u k) z (Pi.single 0 1)) 1 μ ≤ ENNReal.ofReal C := ht k
    have ei : ∀ i : Fin N, eLpNorm (fun z => fderiv ℝ (u k) z (Pi.single i.succ 1)) 1 μ ≤
        ENNReal.ofReal C * cr := fun i =>
      (eLpNorm_one_Icc_cons_le a b T hr (hdc k i.succ)).trans
        (mul_le_mul' (hxi k i) le_rfl)
    have hsum : ∑ i : Fin N, eLpNorm (fun z => fderiv ℝ (u k) z (Pi.single i.succ 1)) 1 μ ≤
        N * (ENNReal.ofReal C * cr) :=
      (Finset.sum_le_sum fun i _ => ei i).trans (by simp)
    calc _ ≤ ENNReal.ofReal C * cr + (eLpNorm (fun z => fderiv ℝ (u k) z (Pi.single 0 1)) 1 μ +
          ∑ i : Fin N, eLpNorm (fun z => fderiv ℝ (u k) z (Pi.single i.succ 1)) 1 μ) := by
          gcongr
      _ ≤ ENNReal.ofReal C * cr + (ENNReal.ofReal C + N * (ENNReal.ofReal C * cr)) := by
          gcongr
      _ = _ := by
          push_cast
          ring
  obtain ⟨f, φ, hφ, hlim⟩ := AnalysisBase.Sobolev.box_c1_rellich_subsequence
    (Fin.cons 0 a : Fin (N + 1) → ℝ) (Fin.cons T b) (p := 1) hu hmem hbound
  refine ⟨⇑f, φ, Lp.memLp f, hφ, ?_⟩
  have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ f).1 hlim
  refine this.congr fun k => ?_
  exact eLpNorm_congr_ae (((hmem (φ k)).coeFn_toLp).sub (ae_eq_refl _))

/-! ### Interpolation in time-integrated form -/

/-- **Hölder's inequality in time for an interpolated norm.** If `P ≤ A^{1-θ} Q^θ` pointwise
(the Lyapunov inequality `‖d(t)‖_p ≤ ‖d(t)‖_1^{1-θ} ‖d(t)‖_{p'}^θ` for each `t`), then
`∫ P ≤ (∫ A)^{1-θ} (∫ Q)^θ`. With `A(t) = ‖d(t)‖_{L¹(Ω)}` small in `L¹(0,T)` and
`Q(t) = ‖d(t)‖_{L^{p'}}` bounded in `L¹(0,T)`, this makes `d` small in `L¹(0,T; L^p)`: the
interpolation step of the route to `L¹(0,T; L^p)` convergence. -/
theorem lintegral_le_rpow_mul_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P A Q : α → ℝ≥0∞} (hA : AEMeasurable A μ) (hQ : AEMeasurable Q μ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hP : ∀ x, P x ≤ A x ^ (1 - θ) * Q x ^ θ) :
    ∫⁻ x, P x ∂μ ≤ (∫⁻ x, A x ∂μ) ^ (1 - θ) * (∫⁻ x, Q x ∂μ) ^ θ := by
  have h1 : 0 < 1 - θ := sub_pos.2 hθ1
  have hpq : (1 / (1 - θ)).HolderConjugate (1 / θ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ h1]; linarith, ?_⟩
    simp only [one_div, inv_inv]; ring
  calc ∫⁻ x, P x ∂μ ≤ ∫⁻ x, A x ^ (1 - θ) * Q x ^ θ ∂μ := lintegral_mono hP
    _ ≤ (∫⁻ x, (A x ^ (1 - θ)) ^ (1 / (1 - θ)) ∂μ) ^ (1 / (1 / (1 - θ))) *
        (∫⁻ x, (Q x ^ θ) ^ (1 / θ) ∂μ) ^ (1 / (1 / θ)) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hA.pow_const _) (hQ.pow_const _)
    _ = _ := by
        have e1 : ∀ x, (A x ^ (1 - θ)) ^ (1 / (1 - θ)) = A x := fun x => by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel h1.ne', ENNReal.rpow_one]
        have e2 : ∀ x, (Q x ^ θ) ^ (1 / θ) = Q x := fun x => by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one]
        simp only [e1, e2, one_div_one_div]

theorem measurable_cons_prod :
    Measurable (fun p : ℝ × (Fin N → ℝ) => (Fin.cons p.1 p.2 : Fin (N + 1) → ℝ)) := by
  have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0).symm.measurable
  convert h using 1
  funext p
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp

/-- The slice norm `t ↦ ‖F(t, ·)‖_{L^q(Ω)}` is measurable in `t`, for `0 < q < ∞`. -/
theorem measurable_sliceNorm (ν : Measure (Fin N → ℝ)) [SFinite ν]
    {F : (Fin (N + 1) → ℝ) → ℝ} (hF : Measurable F) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ⊤) :
    Measurable (fun t : ℝ => eLpNorm (fun x => F (Fin.cons t x)) q ν) := by
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun x => F (Fin.cons t x)) ν := fun t =>
    (hF.comp (continuous_cons t).measurable).aestronglyMeasurable
  have hfun : (fun t : ℝ => eLpNorm (fun x => F (Fin.cons t x)) q ν) = fun t =>
      (∫⁻ x, ‖F (Fin.cons t x)‖ₑ ^ q.toReal ∂ν) ^ (1 / q.toReal) := funext fun t =>
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt (hmeas t)
  rw [hfun]
  refine Measurable.pow_const ?_ _
  exact Measurable.lintegral_prod_right'
    (f := fun p : ℝ × (Fin N → ℝ) => ‖F (Fin.cons p.1 p.2)‖ₑ ^ q.toReal)
    ((hF.comp measurable_cons_prod).enorm.pow_const _)

/-- **Interpolation in time for slices.** For a continuous `F` on the space-time box and exponents
`1 ≤ p ≤ p'` with `1/p = (1-θ) + θ/p'`, `0 < θ < 1`:
`∫₀ᵀ ‖F(t)‖_p dt ≤ (∫₀ᵀ ‖F(t)‖_1 dt)^{1-θ} (∫₀ᵀ ‖F(t)‖_{p'} dt)^θ`
(norms over `Ω = Icc a b`; `p'` finite). Pointwise Lyapunov, then Hölder in `t`. -/
theorem timeLp_le_interp (a b : Fin N → ℝ) (T : ℝ) {F : (Fin (N + 1) → ℝ) → ℝ}
    (hF : Continuous F) {p p' : ℝ≥0∞} (hp't : p' ≠ ⊤) (hp'0 : p' ≠ 0) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * p'⁻¹) :
    ∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) p (volume.restrict (Icc a b)) ≤
      (∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) 1 (volume.restrict (Icc a b))) ^
        (1 - θ) *
      (∫⁻ t in Icc 0 T, eLpNorm (fun x => F (Fin.cons t x)) p' (volume.restrict (Icc a b))) ^
        θ := by
  refine lintegral_le_rpow_mul_rpow ?_ ?_ hθ0 hθ1 fun t => ?_
  · exact (measurable_sliceNorm _ hF.measurable one_ne_zero ENNReal.one_ne_top).aemeasurable
  · exact (measurable_sliceNorm _ hF.measurable hp'0 hp't).aemeasurable
  · exact AnalysisBase.Lp.eLpNorm_lyapunov one_ne_zero hp'0 hθ0.le hθ1.le hp
      (hF.comp (continuous_cons t)).aestronglyMeasurable

end

end AnalysisBase.TimeSpaces
