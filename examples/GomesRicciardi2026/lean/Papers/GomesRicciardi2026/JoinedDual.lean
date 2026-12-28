/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.JoinedRecovery
import Papers.GomesRicciardi2026.ReverseDefs

/-!
# The dual inequality and the relaxation theorem from `BoundaryHolder` alone (Part A)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

## What the dual inequality needs at the initial term

`dual_inequality_finite_action_of_recovery` asks for the convergence `∫ v_k(0) m₀ → ∫ u₀ m₀`.
Its proof uses only one direction: for each `k`, the pairing identity gives
`∫ v_k(0) m₀ + ∫∫ j v_k ≤ tp + ∫ m S_k + ∫ m L`, and the target inequality is for the *limit*
quantity `∫ u₀ m₀ + ∫∫ j uLat`, so what is needed is `∫ u₀ m₀ ≤ liminf ∫ v_k(0) m₀`, which is
exactly what `initial_liminf` gives. The `limsup` direction is not needed.
`dual_inequality_finite_action_of_liminf` is the variant with that weaker hypothesis.

* `relaxationHolds_of_boundaryHolder`: `RelaxationHolds` from `BoundaryHolder`;
* `dualInequalityHolds_of_boundaryHolder`: `DualInequalityHolds` from `BoundaryHolder`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

section JoinedDual

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **The dual inequality `cor:dual`, with the one-sided hypothesis on the initial term.** As
`dual_inequality_finite_action_of_recovery`, with `∫ v_k(0) m₀ → ∫ u₀ m₀` replaced by the lower
bound on the liminf: for every `δ > 0`, eventually `∫ u₀ m₀ - δ ≤ ∫ v_k(0) m₀`. -/
theorem dual_inequality_finite_action_of_liminf
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
    {x₀ : C1Cyl a b T}
    (hx0v : ∀ z ∈ closedCylinder a b T, x₀.val z = uT z.2)
    (hx0t : ∀ z ∈ closedCylinder a b T, x₀.dt z = 0)
    (hx0g : ∀ z ∈ cylinder a b T, x₀.grad z = gradField uT z.2)
    {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hmm : Measurable m) (hwm : Measurable w)
    (hmI : Integrable m (cylMeasure a b T))
    (hwI : ∀ i, Integrable (fun z => w z i) (cylMeasure a b T))
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z)
    (heq : ∀ ξ ∈ topVanish a b T,
      (∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T))
        + lamFun a b T m0 j ξ = 0)
    (hfin : actionM a b T f H m0 j uT m w < ⊤)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    {vk : ℕ → C1Cyl a b T} {αk : ℕ → SpaceTime N → ℝ}
    (hvk : ∀ k, vk k ∈ termSet a b T uT)
    (hHJ : ∀ k, ∀ z ∈ cylinder a b T, -((vk k).dt z) + H z.2 ((vk k).grad z) ≤ αk k z)
    (hαk : ∀ k, MemLp (αk k) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hαconv : Tendsto (fun k => ∫ z, ‖αk k z - d.α z‖ ^ conjExp q ∂(cylMeasure a b T))
      atTop (𝓝 0))
    (h0 : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) - δ ≤
        ∫ x, (vk k).val (0, x) * m0 x ∂(boxMeasure a b))
    (hlat : Tendsto (fun k => ∫ z, j z * (vk k).val z ∂(lateralMeasure a b T)) atTop
      (𝓝 (∫ z, j z * d.uLat z ∂(lateralMeasure a b T)))) :
    (((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) : ℝ) : EReal) ≤
      ((terminalPairing a b T m0 j uT w + ∫ z, m z * d.α z ∂(cylMeasure a b T) : ℝ) : EReal)
        + erealIntegral (cylMeasure a b T)
          (fun z => perspective (LagE H z.2) (m z, toE (w z))) := by
  classical
  obtain ⟨hmq, hL⟩ := finite_action_dual_data hp hmm hwm hm0 hfin
  set μ := cylMeasure a b T with hμ
  have hq := hp.q_gt
  have hae_cyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  set Glag : SpaceTime N → EReal := fun z => perspective (LagE H z.2) (m z, toE (w z)) with hGlag
  set Gc : SpaceTime N → EReal := fun z => perspective (Lcut a b H z) (m z, toE (w z)) with hGc
  have hGcm : Measurable Gc := by
    have := measurable_action (fun (_ : SpaceTime N) (_ : ℝ) => (0 : ℝ)) (Lcut a b H)
      measurable_const (Lcut_measurable hp) m (fun z => toE (w z)) hmm
      ((PiLp.continuous_toLp 2 _).measurable.comp hwm)
    simpa using this
  have hGGc : Glag =ᵐ[μ] Gc := by
    filter_upwards [hae_cyl] with z hz
    have h2 : Lcut a b H z = LagE H z.2 := by
      funext v; simp [Lcut, hz.2]
    simp only [hGlag, hGc, h2]
  have hGne : ∀ z, Glag z ≠ ⊥ := fun z => perspective_ne_bot _ _
  have hGcne : ∀ᵐ z ∂μ, Gc z ≠ ⊥ := by
    filter_upwards [hGGc] with z hz
    rw [← hz]; exact hGne z
  have hLc : erealIntegral μ Gc < ⊤ := by rwa [← erealIntegral_congr_ae hGGc]
  set c : ℕ → SpaceTime N → ℝ := fun k z => m z * (vk k).dt z + w z ⬝ (vk k).grad z with hc
  have hcI : ∀ k, Integrable (c k) μ := fun k => integrable_pairing hmI hwI (vk k)
  have hmαI : ∀ k, Integrable (fun z => m z * αk k z) μ :=
    fun k => integrable_mul_of_Lq hq hmq (hαk k)
  have hbd : ∀ k, ∀ᵐ z ∂μ, ((-(c k z + m z * αk k z) : ℝ) : EReal) ≤ Gc z := by
    intro k
    filter_upwards [hae_cyl, hm0, hGGc] with z hz hmz hzG
    have hx : z.2 ∈ boxOpen a b := hz.2
    have h1 := hamDefectE_nonneg hp hx hmz (w z) ((vk k).grad z)
    have h2 := ereal_neg_le_of_nonneg_add (hGne z) h1
    rw [hzG] at h2
    refine le_trans ?_ h2
    rw [EReal.coe_le_coe_iff]
    have h3 := mul_nonneg hmz (sub_nonneg.mpr (hHJ k z hz))
    simp only [hc]
    nlinarith
  obtain ⟨hGcfin, hGcint⟩ := ae_ne_top_integrable_of_erealIntegral_lt_top Gc hGcm
    (fun z => -(c 0 z + m z * αk 0 z)) ((hcI 0).add (hmαI 0)).neg (hbd 0) hLc
  set g : SpaceTime N → ℝ := fun z => (Gc z).toReal with hg
  have hAg : erealIntegral μ Glag = ((∫ z, g z ∂μ : ℝ) : EReal) := by
    rw [erealIntegral_congr_ae hGGc]
    have : Gc =ᵐ[μ] fun z => (g z : EReal) := by
      filter_upwards [hGcfin, hGcne] with z h1 h2
      exact (EReal.coe_toReal h1 h2).symm
    rw [erealIntegral_congr_ae this, erealIntegral_coe_eq _ hGcint]
  have hk : ∀ k, (∫ x, (vk k).val (0, x) * m0 x ∂(boxMeasure a b)) +
      (∫ z, j z * (vk k).val z ∂(lateralMeasure a b T)) ≤
      terminalPairing a b T m0 j uT w + (∫ z, m z * αk k z ∂μ) + ∫ z, g z ∂μ := by
    intro k
    have hPI := pairing_identity hp hpos hx0v hx0t hx0g hmI hwI heq (hvk k)
    have hle : ∫ z, -(c k z + m z * αk k z) ∂μ ≤ ∫ z, g z ∂μ := by
      refine integral_mono_ae ((hcI k).add (hmαI k)).neg hGcint ?_
      filter_upwards [hbd k, hGcfin, hGcne] with z h1 h2 h3
      have := EReal.toReal_le_toReal h1 (EReal.coe_ne_bot _) h2
      rw [EReal.toReal_coe] at this
      exact this
    rw [integral_neg, integral_add (hcI k) (hmαI k)] at hle
    unfold lamFun at hPI
    simp only [hc] at hle
    linarith
  -- the limit, with only the lower bound on the initial terms
  have hlim : Tendsto (fun k => (∫ z, j z * (vk k).val z ∂(lateralMeasure a b T)) -
      ∫ z, m z * αk k z ∂μ) atTop
      (𝓝 ((∫ z, j z * d.uLat z ∂(lateralMeasure a b T)) - ∫ z, m z * d.α z ∂μ)) :=
    hlat.sub (tendsto_integral_mul_of_Lp hq hmq hd.alpha_mem hαk hαconv)
  have hfin' : ((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b T)) - ∫ z, m z * d.α z ∂μ ≤
      terminalPairing a b T m0 j uT w + ∫ z, g z ∂μ := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hlim2 := (tendsto_const_nhds (x := (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) - δ)).add
      hlim
    have hev := h0 δ hδ
    have : ((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) - δ) +
        ((∫ z, j z * d.uLat z ∂(lateralMeasure a b T)) - ∫ z, m z * d.α z ∂μ) ≤
        terminalPairing a b T m0 j uT w + ∫ z, g z ∂μ :=
      le_of_tendsto hlim2 (hev.mono fun k hk' => by linarith [hk k])
    linarith
  rw [hAg, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- `RelaxationHolds` from `BoundaryHolder` (`FinalDuality`, 1337); `BoundaryHolder` is proved by
`boundaryHolder`, see `relaxationHolds_unconditional`. -/
theorem relaxationHolds_of_boundaryHolder (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (hBH : BoundaryHolder a b T H uT q r) :
    RelaxationHolds a b T f H m0 j uT q r :=
  primalValue_le_relaxedValue_of_boundaryHolder hp hpos hHe hHold hBH

/-- **`DualInequalityHolds` from `BoundaryHolder`** (`cor:dual`, 1801–1834; `BoundaryHolder` is
proved by `boundaryHolder`, see `dualInequalityHolds_unconditional`): the
recovery sequence `joined_recovery` and `dual_inequality_finite_action_of_liminf`. -/
theorem dualInequalityHolds_of_boundaryHolder (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (hBH : BoundaryHolder a b T H uT q r) :
    DualInequalityHolds a b T f H m0 j uT q r := by
  intro d hd m w hmm hwm hmI hwI hm0 heq hfin
  obtain ⟨x₀, hx0v, hx0t, hx0g⟩ := exists_terminalDatum hp
  obtain ⟨v, S, hvT, hvineq, hSmem, -, hS2, -, -, hlat, h0⟩ :=
    joined_recovery hp hpos hHe hHold hBH hd
  exact dual_inequality_finite_action_of_liminf hp hpos hx0v hx0t hx0g hmm hwm hmI hwI hm0 heq
    hfin hd hvT hvineq hSmem hS2 h0 hlat

end JoinedDual

end GomesRicciardiChallenge
end
