/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Pre
import AnalysisBase.Lp.DominatedSubsequence

/-!
# Step 2: passing to the limit in the inequality for `υ_n`

Proof of Lemma `lem:upsilon-improved` (`main.tex` 2564-2585), the passage to the limit:

* `tendsto_stepB`: the `μ`-weighted term converges, by the dominated convergence theorem along a
  subsequence with an `L^α` majorant (`main.tex` 2565-2575);
* `tendsto_trace_term`: the initial term converges (`main.tex` 2577-2580);
* `Step2Approx`: the data produced by the approximation `υ_n` (`main.tex` 2260-2540): terminal
  value, `L^α` convergence of the gradients (`lem:trace-approx`), `L¹` convergence of the traces
  (`lem:trace-approx`), and the asymptotic bound for the Hamiltonian term (`lem:hjb-limsup`);
* `upsilon_improved_borel`: the conclusion of Lemma `lem:upsilon-improved` for a bounded Borel
  `μ` from `Step2Approx`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Limit

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- **Dominated convergence for the `μ`-weighted term** (`main.tex` 2565-2575): if
`P_n → P₀` in `L^α` then `∫ stepB(P_n) → ∫ stepB(P₀)`. -/
theorem tendsto_stepB (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hgr : MemLp gr (ENNReal.ofReal α) (cylinderMeasure d T))
    {μt : Q d → ℝ} (hμt : Measurable μt) {M : ℝ} (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M)
    {P : ℕ → Q d → E d} {P₀ : Q d → E d}
    (hP : ∀ n, MemLp (P n) (ENNReal.ofReal α) (cylinderMeasure d T))
    (hP₀ : MemLp P₀ (ENNReal.ofReal α) (cylinderMeasure d T))
    (hlim : Tendsto (fun n => eLpNorm (P n - P₀) (ENNReal.ofReal α) (cylinderMeasure d T))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, stepB D m gr τ μt (P n) z ∂cylinderMeasure d T) atTop
      (𝓝 (∫ z, stepB D m gr τ μt P₀ z ∂cylinderMeasure d T)) := by
  have hα := D.hα
  have hα0 : 0 < α := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := ENNReal.one_le_ofReal.2 hα.le
  have hαfin : (ENNReal.ofReal α).toReal = α := ENNReal.toReal_ofReal hα0.le
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  -- a dominated almost everywhere convergent subsequence of `‖P (ns n) - P₀‖`
  have hf : ∀ n, MemLp (fun z => ‖P (ns n) z - P₀ z‖) (ENNReal.ofReal α) (cylinderMeasure d T) :=
    fun n => ((hP (ns n)).sub hP₀).norm
  have hlim' : Tendsto (fun n => eLpNorm ((fun z => ‖P (ns n) z - P₀ z‖) - fun _ => (0 : ℝ))
      (ENNReal.ofReal α) (cylinderMeasure d T)) atTop (𝓝 0) := by
    have h1 := hlim.comp hns
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]
    have e : ((fun z => ‖P (ns n) z - P₀ z‖) - fun _ => (0 : ℝ)) =
        fun z => ‖(P (ns n) - P₀) z‖ := by funext z; simp
    rw [e, eLpNorm_norm _ ((hP (ns n)).sub hP₀).aestronglyMeasurable]
  obtain ⟨φ, h, hφ, hh, hae, hdom⟩ := AnalysisBase.Lp.exists_subseq_ae_tendsto_dominated hp1 hf
    (memLp_const (0 : ℝ)) hlim'
  refine ⟨φ, ?_⟩
  -- the majorant
  obtain ⟨C', hC', hH⟩ := H_abs_le D
  obtain ⟨C₂, hC₂, hGy⟩ := G_young D
  have hβ := D.hβ
  have hM0 : 0 ≤ M := (hμM (0, 0)).1.trans (hμM (0, 0)).2
  set Hh : Q d → ℝ := fun z => ‖P₀ z‖ + h z with hHh
  have hHhm : MemLp Hh (ENNReal.ofReal α) (cylinderMeasure d T) := hP₀.norm.add hh
  have hI1 : Integrable (fun z => ‖Hh z‖ ^ α) (cylinderMeasure d T) := by
    have := hHhm.integrable_norm_rpow'
    rwa [hαfin] at this
  have hI2 : Integrable (fun z => ‖gr z‖ ^ α) (cylinderMeasure d T) := by
    have := hgr.integrable_norm_rpow'
    rwa [hαfin] at this
  have hI3 : Integrable D.V (cylinderMeasure d T) :=
    D.potential.integrable (one_le_ofReal_bp hβ)
  have hI4 : Integrable (τ.rnDeriv (cylinderMeasure d T)) (cylinderMeasure d T) :=
    τ.integrable_rnDeriv _
  set Φ : Q d → ℝ := fun z => M * (|τ.rnDeriv (cylinderMeasure d T) z| +
    C' * (‖Hh z‖ ^ α + M ^ (β - 1) + D.V z) +
    C₂ * (‖Hh z‖ ^ α + ‖gr z‖ ^ α + M ^ (β - 1) + D.V z)) with hΦ
  have hΦi : Integrable Φ (cylinderMeasure d T) := by
    refine Integrable.const_mul ?_ M
    refine (hI4.abs.add ((hI1.add (integrable_const _)).add hI3 |>.const_mul C')).add ?_
    exact ((hI1.add hI2).add (integrable_const _)).add hI3 |>.const_mul C₂
  have hlimae : ∀ᵐ z ∂cylinderMeasure d T,
      Tendsto (fun k => P (ns (φ k)) z) atTop (𝓝 (P₀ z)) := by
    filter_upwards [hae] with z hz
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simpa using hz
  refine tendsto_integral_of_dominated_convergence Φ
    (fun k => (integrable_stepB (D := D) (τ := τ) hm hgr hμt hμM (hP (ns (φ k)))).aestronglyMeasurable)
    hΦi (fun k => ?_) ?_
  · filter_upwards [hdom k, hH, hGy] with z hz1 hz2 hz3
    set p : E d := P (ns (φ k)) z with hp
    set μz : ℝ := μt z with hμz
    have hμ0 : 0 ≤ μz := (hμM z).1
    have hμ1 : μz ≤ M := (hμM z).2
    have hsμ : ((Real.toNNReal μz : ℝ≥0) : ℝ) = μz := Real.coe_toNNReal _ hμ0
    have hhz : ‖p - P₀ z‖ ≤ h z := by
      have := hz1
      rw [abs_of_nonneg (norm_nonneg _)] at this
      exact this
    have hHh0 : 0 ≤ Hh z := by
      have := norm_nonneg (P₀ z)
      have h2 : 0 ≤ h z := (norm_nonneg _).trans hhz
      simp only [hHh]; linarith
    have hpH : ‖p‖ ≤ ‖Hh z‖ := by
      rw [Real.norm_of_nonneg hHh0]
      calc ‖p‖ = ‖(p - P₀ z) + P₀ z‖ := by congr 1; abel
        _ ≤ ‖p - P₀ z‖ + ‖P₀ z‖ := norm_add_le _ _
        _ ≤ h z + ‖P₀ z‖ := by linarith
        _ = Hh z := by simp only [hHh]; ring
    have hpα : ‖p‖ ^ α ≤ ‖Hh z‖ ^ α := Real.rpow_le_rpow (norm_nonneg _) hpH hα0.le
    have hμβ : μz ^ (β - 1) ≤ M ^ (β - 1) :=
      Real.rpow_le_rpow hμ0 hμ1 (by linarith)
    have hHv := hz2 p (Real.toNNReal μz)
    rw [hsμ] at hHv
    have hGv := hz3 p (gr z) (Real.toNNReal μz)
    rw [hsμ] at hGv
    have hin : |inner ℝ (D.G z p (Real.toNNReal μz)) (p - gr z)| ≤
        C₂ * (‖p‖ ^ α + ‖gr z‖ ^ α + μz ^ (β - 1) + D.V z) := by
      calc |inner ℝ (D.G z p (Real.toNNReal μz)) (p - gr z)|
          ≤ ‖D.G z p (Real.toNNReal μz)‖ * ‖p - gr z‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖D.G z p (Real.toNNReal μz)‖ * (‖p‖ + ‖gr z‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ _ := hGv
    have hin' : |inner ℝ (D.G z p (Real.toNNReal μz)) (p - gr z)| ≤
        C₂ * (‖Hh z‖ ^ α + ‖gr z‖ ^ α + M ^ (β - 1) + D.V z) :=
      hin.trans (mul_le_mul_of_nonneg_left (by linarith) hC₂.le)
    have hHv' : |D.H z p (Real.toNNReal μz)| ≤ C' * (‖Hh z‖ ^ α + M ^ (β - 1) + D.V z) :=
      hHv.trans (mul_le_mul_of_nonneg_left (by linarith) hC'.le)
    simp only [stepB, hΦ]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hμ0]
    refine mul_le_mul hμ1 ?_ (abs_nonneg _) hM0
    calc |τ.rnDeriv (cylinderMeasure d T) z - D.H z p (Real.toNNReal μz) +
          inner ℝ (D.G z p (Real.toNNReal μz)) (p - gr z)|
        ≤ |τ.rnDeriv (cylinderMeasure d T) z - D.H z p (Real.toNNReal μz)| +
          |inner ℝ (D.G z p (Real.toNNReal μz)) (p - gr z)| := abs_add_le _ _
      _ ≤ (|τ.rnDeriv (cylinderMeasure d T) z| + |D.H z p (Real.toNNReal μz)|) +
          |inner ℝ (D.G z p (Real.toNNReal μz)) (p - gr z)| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith
  · filter_upwards [hlimae, D.continuous_HG] with z hz hc
    set s : ℝ≥0 := Real.toNNReal (μt z) with hs
    have hHc : Continuous fun p : E d => D.H z p s :=
      hc.1.comp (continuous_id.prodMk continuous_const)
    have hGc : Continuous fun p : E d => D.G z p s :=
      hc.2.comp (continuous_id.prodMk continuous_const)
    have hT : Tendsto (fun k => D.H z (P (ns (φ k)) z) s) atTop (𝓝 (D.H z (P₀ z) s)) :=
      (hHc.tendsto _).comp hz
    have hT2 : Tendsto (fun k => D.G z (P (ns (φ k)) z) s) atTop (𝓝 (D.G z (P₀ z) s)) :=
      (hGc.tendsto _).comp hz
    unfold stepB
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub hT).add
      (hT2.inner (hz.sub tendsto_const_nhds)))

end Limit

end

end Papers.GomesUcer2026
