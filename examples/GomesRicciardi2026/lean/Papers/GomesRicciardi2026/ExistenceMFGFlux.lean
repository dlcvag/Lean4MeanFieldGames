/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ExistenceMFGEnergy

/-!
# `teo:ex_mfg`: the Hamiltonian defect and the flux identity (packet P12, 2092–2142)

Record: `docs/proposals/GR-EXISTENCE-MFG.md`. No new definition.

Along the recovery sequence `(v_k, S_k)` of the minimizer `d` of `𝒦`, put
`δ_k = m L(x,w/m) + w ⬝ ∇v_k + m H(x,∇v_k) ≥ 0` (the Hamiltonian Fenchel defect, with the
Lagrangian cost `ℓ` in place of `m L(x,w/m)`). Pairing the equation of `(m,w)` with `v_k` and
using `-∂_t v_k + H(x,∇v_k) ≤ S_k` gives the bound
`∫ δ_k ≤ ∫ ℓ + tp - ∫ v_k(0) m₀ - ∫∫ j v_k + ∫ m S_k`
(`ham_defect_bound`, the first half of the proof of `cor:dual`). The right side tends to `0` by the
energy equality (`energy_package`), the `liminf` of the initial terms being all that is used (the
paper's "true limit", 2096–2099, is not needed: `strong_recovery` gives the convergence anyway).
Then a subsequence has `δ_k → 0` and `∇v_k → ∇v` almost everywhere, and the pointwise limit step
`Hp_eq_of_defect_tendsto` (continuity of `H(x,·)` only) gives
`w = -m H_p(x,∇v)` on `{m > 0}`; on `{m = 0}` the finiteness of the Lagrangian cost gives `w = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

section Flux

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **The pointwise step** (`drift_true`, 2109–2142): at a point where `m > 0`, the Lagrangian cost
is `ℓ = m H^*(x,-w/m)`, the defects `δ_k → 0` and `p_k → p` give `w = -m H_p(x,p)`. -/
theorem flux_pointwise (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) {m ℓ : ℝ} (hm : 0 < m) {w : Point N}
    (hℓ : ((ℓ : ℝ) : EReal) = perspective (LagE H x) (m, toE w))
    {pn : ℕ → Point N} {p : Point N} (hpn : Tendsto pn atTop (𝓝 p))
    (hδ : Tendsto (fun n => ℓ + w ⬝ pn n + m * H x (pn n)) atTop (𝓝 0)) :
    w = -(m • Hp x p) := by
  rw [perspective_of_pos _ hm, EReal.coe_eq_coe_iff] at hℓ
  set y : Point N := -(m⁻¹ • w) with hy
  have hv : WithLp.ofLp (m⁻¹ • toE w) = m⁻¹ • w := by simp [toE]
  have hℓ' : ℓ = m * Hstar H x y := by
    rw [hℓ]; unfold LagE; rw [hv]
  have hdot : ∀ p' : Point N, y ⬝ p' = -(m⁻¹ * (w ⬝ p')) := fun p' => by
    rw [hy, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  have hδ' : Tendsto (fun n => Hstar H x y + H x (pn n) - y ⬝ pn n) atTop (𝓝 0) := by
    have := hδ.const_mul m⁻¹
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [hℓ', hdot]
    field_simp
    ring
  have hpe := Hp_eq_of_defect_tendsto hp hx y hpn hδ'
  rw [hy] at hpe
  rw [hpe, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]

/-- At a point where `m = 0` and the Lagrangian cost is finite, `w = 0`. -/
theorem flux_vacuum {x : Point N} {ℓ : ℝ} {w : Point N}
    (hℓ : ((ℓ : ℝ) : EReal) = perspective (LagE H x) ((0 : ℝ), toE w)) : w = 0 := by
  by_contra hw
  have hne : ((0 : ℝ), toE w) ≠ (0 : ℝ × EuclideanSpace ℝ (Fin N)) := by
    intro h
    apply hw
    have h' : toE w = toE (0 : Point N) := (congrArg Prod.snd h).trans (by simp [toE])
    exact toE_injective h'
  rw [perspective_of_not_pos _ (lt_irrefl 0) hne] at hℓ
  exact EReal.coe_ne_top _ hℓ

/-- **The bound on the Hamiltonian defect for one term of the recovery sequence** (first half of
the proof of `cor:dual`, 1812–1830, in the real form): the defect
`δ = ℓ + w ⬝ ∇v + m H(x,∇v)` is nonnegative, integrable, and
`∫ δ ≤ ∫ ℓ + tp - (∫ v(0) m₀ + ∫∫ j v) + ∫ m S`. -/
theorem ham_defect_bound (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd)
    {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N} (hmm : Measurable m)
    (hwm : Measurable w) (hadm : IsAdmissible a b T m0 j m w)
    (hmq : MemLp m (ENNReal.ofReal q) (cylMeasure a b T))
    {ℓ : SpaceTime N → ℝ} (hℓI : Integrable ℓ (cylMeasure a b T))
    (hℓ : (fun z => perspective (LagE H z.2) (m z, toE (w z))) =ᵐ[cylMeasure a b T]
      fun z => ((ℓ z : ℝ) : EReal))
    {v : C1Cyl a b T} (hv : v ∈ termSet a b T uT) {S : SpaceTime N → ℝ}
    (hS : MemLp S (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hHJ : ∀ z ∈ cylinder a b T, -(v.dt z) + H z.2 (v.grad z) ≤ S z) :
    (∀ᵐ z ∂(cylMeasure a b T), 0 ≤ ℓ z + w z ⬝ v.grad z + m z * H z.2 (v.grad z)) ∧
    Integrable (fun z => ℓ z + w z ⬝ v.grad z + m z * H z.2 (v.grad z)) (cylMeasure a b T) ∧
    (∫ z, (ℓ z + w z ⬝ v.grad z + m z * H z.2 (v.grad z)) ∂(cylMeasure a b T)) ≤
      (∫ z, ℓ z ∂(cylMeasure a b T)) + terminalPairing a b T m0 j uT w
        - lamFun a b T m0 j v + ∫ z, m z * S z ∂(cylMeasure a b T) := by
  classical
  set μ := cylMeasure a b T with hμ
  have hq := hp.q_gt
  obtain ⟨x₀, hx0v, hx0t, hx0g⟩ := exists_terminalDatum hp
  have hmI := hadm.integrable_m
  have hwI := hadm.integrable_w
  have hPI := pairing_identity hp hpos hx0v hx0t hx0g hmI hwI
    (fun ξ hξ => c1_equation_of_admissible hp hadm ξ hξ) hv
  have hcI := integrable_pairing hmI hwI v
  have hmS : Integrable (fun z => m z * S z) μ := integrable_mul_of_Lq hq hmq hS
  have hae_cyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  set c : SpaceTime N → ℝ := fun z => m z * v.dt z + w z ⬝ v.grad z with hc
  set δ : SpaceTime N → ℝ := fun z => ℓ z + w z ⬝ v.grad z + m z * H z.2 (v.grad z) with hδ
  -- nonnegativity and the upper bound, pointwise
  have hnn : ∀ᵐ z ∂μ, 0 ≤ δ z := by
    filter_upwards [hℓ, hadm.nonneg_m, hae_cyl] with z h1 hmz hz
    have h2 := hamDefectE_nonneg hp hz.2 hmz (w z) (v.grad z)
    rw [h1, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h2
    simp only [hδ]; linarith
  have hle : ∀ᵐ z ∂μ, δ z ≤ ℓ z + c z + m z * S z := by
    filter_upwards [hadm.nonneg_m, hae_cyl] with z hmz hz
    have h1 := mul_le_mul_of_nonneg_left (hHJ z hz) hmz
    simp only [hδ, hc]; nlinarith
  have hg1 : Integrable (fun z => ℓ z + c z + m z * S z) μ := (hℓI.add hcI).add hmS
  -- measurability of `δ`
  have hgrm : AEStronglyMeasurable v.grad μ :=
    (aemeasurable_pi_iff.mpr fun i =>
      (v.aestronglyMeasurable_der_apply (0, Pi.single i 1)).aemeasurable).aestronglyMeasurable
  have hdotm : AEStronglyMeasurable (fun z => w z ⬝ v.grad z) μ := by
    unfold dotProduct
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (((measurable_pi_apply i).comp hwm).aestronglyMeasurable).mul
      (v.aestronglyMeasurable_der_apply (0, Pi.single i 1))
  have hHm := H_comp_aestronglyMeasurable hp hgrm
  have hδm : AEStronglyMeasurable δ μ :=
    (hℓI.aestronglyMeasurable.add hdotm).add (hmm.aestronglyMeasurable.mul hHm)
  have hδI : Integrable δ μ := by
    refine hg1.mono' hδm ?_
    filter_upwards [hnn, hle] with z h1 h2
    rw [Real.norm_of_nonneg h1]; exact h2
  refine ⟨hnn, hδI, ?_⟩
  have h3 : (∫ z, δ z ∂μ) ≤ ∫ z, (ℓ z + c z + m z * S z) ∂μ := integral_mono_ae hδI hg1 hle
  have h4 : (∫ z, (ℓ z + c z + m z * S z) ∂μ) =
      (∫ z, ℓ z ∂μ) + (∫ z, c z ∂μ) + ∫ z, m z * S z ∂μ := by
    have e1 : (∫ z, (ℓ z + c z + m z * S z) ∂μ) =
        (∫ z, (ℓ z + c z) ∂μ) + ∫ z, m z * S z ∂μ := integral_add (hℓI.add hcI) hmS
    have e2 : (∫ z, (ℓ z + c z) ∂μ) = (∫ z, ℓ z ∂μ) + ∫ z, c z ∂μ := integral_add hℓI hcI
    rw [e1, e2]
  rw [h4] at h3
  linarith

end Flux

end GomesRicciardiChallenge
end
