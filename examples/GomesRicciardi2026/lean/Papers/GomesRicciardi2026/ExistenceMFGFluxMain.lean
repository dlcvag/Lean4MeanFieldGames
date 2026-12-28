/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ExistenceMFGFlux

/-!
# `teo:ex_mfg`: the flux identity `w = -m H_p(x,∇u)` (packet P12, 2092–2142)

Record: `docs/proposals/GR-EXISTENCE-MFG.md`. No new definition.

`flux_identity_ae`: for a minimizer `d` of `𝒦` and a minimizer `(m,w)` of `𝓜` (with
`inf 𝒦 = -min 𝓜`), `w = -m H_p(x,∇u)` almost everywhere in the cylinder (`drift_true`, 2141).
The proof follows the paper: the recovery sequence of the minimizer, the Hamiltonian defects
`δ_k` with `∫ δ_k → 0` (`ham_defect_bound`, the energy equality), a common subsequence along
which `δ_k → 0` and `∇v_k → ∇u` almost everywhere, and the pointwise limit `flux_pointwise`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

/-- A sequence of nonnegative integrable functions with integrals tending to `0` has a
subsequence tending to `0` almost everywhere (convergence in `L¹` implies convergence in measure,
which gives an almost everywhere convergent subsequence). -/
theorem exists_ae_subseq_of_integral_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} (hint : ∀ n, Integrable (F n) μ) (hnn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ F n x)
    (h : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun i => F (ns i) x) atTop (𝓝 0) := by
  have h1 : ∀ n, eLpNorm (F n - fun _ => (0 : ℝ)) 1 μ = ENNReal.ofReal (∫ x, F n x ∂μ) := by
    intro n
    rw [show (F n - fun _ => (0 : ℝ)) = F n from by funext x; simp,
      eLpNorm_one_eq_lintegral_enorm (hint n).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (hint n) (hnn n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hnn n] with x hx
    rw [Real.enorm_of_nonneg hx]
  have hm : TendstoInMeasure μ F atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    simp_rw [h1]
    simpa using ENNReal.tendsto_ofReal h
  exact hm.exists_seq_tendsto_ae

section FluxMain

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **The flux identity** (`drift_true`, 2141): `w = -m H_p(x,∇u)` almost everywhere. -/
theorem flux_identity_ae (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (hBH : BoundaryHolder a b T H uT q r)
    (hD : DualInequalityHolds a b T f H m0 j uT q r)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N} (hmm : Measurable m)
    (hwm : Measurable w) (hadm : IsAdmissible a b T m0 j m w)
    (hfin : actionM a b T f H m0 j uT m w < ⊤)
    (hval : relaxedValue a b T f H m0 j uT q r = -(actionM a b T f H m0 j uT m w))
    (hmin : relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d : ℝ) : EReal)) :
    ∀ᵐ z ∂(cylMeasure a b T), w z = -(m z • Hp z.2 (d.g z)) := by
  classical
  set μ := cylMeasure a b T with hμ
  have hq := hp.q_gt
  have hq' : 1 ≤ conjExp q := (one_lt_conjExp hq).le
  obtain ⟨hmq, ℓ, hℓI, hℓ, -, -, hE⟩ := energy_package hp hD hd hmm hwm hadm hfin hval hmin
  obtain ⟨v, S, hvT, hHJ, hSmem, hS1, -, hvr, hlat, hI, -⟩ :=
    strong_recovery hp hpos hHe hHold hBH hd hmin
  have hS2 : Tendsto (fun k => ∫ z, ‖S k z - d.α z‖ ^ conjExp q ∂μ) atTop (𝓝 0) :=
    tendsto_integral_norm_rpow_of_eLpNorm hq'
      (fun n => ((hSmem n).sub hd.alpha_mem).aestronglyMeasurable) hS1
  have hmS := tendsto_integral_mul_of_Lp hq hmq hd.alpha_mem hSmem hS2
  -- the defects
  set δ : ℕ → SpaceTime N → ℝ := fun k z =>
    ℓ z + w z ⬝ (v k).grad z + m z * H z.2 ((v k).grad z) with hδ
  have hbd := fun k => ham_defect_bound hp hpos hmm hwm hadm hmq hℓI hℓ (hvT k) (hSmem k)
    (hHJ k)
  set tp : ℝ := terminalPairing a b T m0 j uT w with htp
  set Λ : ℝ := ∫ z, ℓ z ∂μ with hΛ
  set R : ℕ → ℝ := fun k => Λ + tp - lamFun a b T m0 j (v k) + ∫ z, m z * S k z ∂μ with hR
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have h1 := ((hI.add hlat).const_sub (Λ + tp)).add hmS
    have e : Λ + tp - ((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b T)) + ∫ z, m z * d.α z ∂μ = 0 := by
      rw [hE]; ring
    rw [e] at h1
    refine h1.congr fun k => ?_
    simp only [hR, lamFun]
    rfl
  have hint0 : Tendsto (fun k => ∫ z, δ k z ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRlim
      (fun k => integral_nonneg_of_ae (hbd k).1) (fun k => (hbd k).2.2)
  obtain ⟨ns1, hns1, hae1⟩ := exists_ae_subseq_of_integral_tendsto (fun k => (hbd k).2.1)
    (fun k => (hbd k).1) hint0
  -- the gradients
  have hgI : ∀ k i, Integrable (fun z => (v k).grad z i - d.g z i) μ := fun k i =>
    (Integrable.of_bound ((v k).aestronglyMeasurable_der_apply (0, Pi.single i 1)) ‖v k‖
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact (v k).abs_grad_le z i)).sub (hd.bv.integrable_g i)
  have hg1 : ∀ i, Tendsto (fun k => eLpNorm (fun z => (v k).grad z i - d.g z i) 1 μ) atTop
      (𝓝 0) := fun i =>
    tendsto_eLpNorm_one_of_rpow hp.r_gt.le (fun n => (hgI n i).aestronglyMeasurable) (hvr i)
  set D : ℕ → SpaceTime N → ℝ := fun k z => ∑ i, |(v k).grad z i - d.g z i| with hDdef
  have hDI : ∀ k, Integrable (D k) μ := fun k =>
    integrable_finsetSum _ fun i _ => (hgI k i).abs
  have hDint : Tendsto (fun k => ∫ z, D k z ∂μ) atTop (𝓝 0) := by
    have : ∀ k, ∫ z, D k z ∂μ = ∑ i, ∫ z, |(v k).grad z i - d.g z i| ∂μ := fun k =>
      integral_finsetSum _ fun i _ => (hgI k i).abs
    simp_rw [this]
    have hz : ∀ i, Tendsto (fun k => ∫ z, |(v k).grad z i - d.g z i| ∂μ) atTop (𝓝 0) := by
      intro i
      have e : ∀ k, ∫ z, |(v k).grad z i - d.g z i| ∂μ =
          (eLpNorm (fun z => (v k).grad z i - d.g z i) 1 μ).toReal := by
        intro k
        rw [eLpNorm_one_eq_lintegral_enorm (hgI k i).aestronglyMeasurable,
          ← integral_norm_eq_lintegral_enorm (hgI k i).aestronglyMeasurable]
        simp only [Real.norm_eq_abs]
      simp_rw [e]
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hg1 i)
      simpa [Function.comp_def] using this
    simpa using tendsto_finsetSum Finset.univ fun i _ => hz i
  have hDint' : Tendsto (fun n => ∫ z, D (ns1 n) z ∂μ) atTop (𝓝 0) :=
    hDint.comp hns1.tendsto_atTop
  obtain ⟨ns2, hns2, hae2⟩ := exists_ae_subseq_of_integral_tendsto
    (fun n => hDI (ns1 n)) (fun n => Eventually.of_forall fun z =>
      Finset.sum_nonneg fun i _ => abs_nonneg _) hDint'
  -- the pointwise limit
  have hcyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  filter_upwards [hae1, hae2, hℓ, hadm.nonneg_m, hcyl] with z h1 h2 h3 h4 hz
  have hδz : Tendsto (fun i => δ (ns1 (ns2 i)) z) atTop (𝓝 0) := h1.comp hns2.tendsto_atTop
  have hpn : Tendsto (fun i => (v (ns1 (ns2 i))).grad z) atTop (𝓝 (d.g z)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have hle : ∀ n, |(v (ns1 n)).grad z i - d.g z i| ≤ D (ns1 n) z := fun n =>
      Finset.single_le_sum (f := fun i => |(v (ns1 n)).grad z i - d.g z i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h5 : Tendsto (fun n => |(v (ns1 (ns2 n))).grad z i - d.g z i|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _) (fun n => hle (ns2 n)) h2
    have h6 := (tendsto_zero_iff_abs_tendsto_zero _).2 h5
    simpa using h6.add_const (d.g z i)
  rcases eq_or_lt_of_le h4 with h0 | hpos'
  · -- the vacuum
    rw [← h0] at h3 ⊢
    simp only [zero_smul, neg_zero]
    exact flux_vacuum (x := z.2) (ℓ := ℓ z) (w := w z) h3.symm
  · exact flux_pointwise hp hz.2 hpos' (ℓ := ℓ z) h3.symm hpn hδz

end FluxMain

end GomesRicciardiChallenge
end
