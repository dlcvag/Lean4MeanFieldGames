/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ReverseValue

/-!
# `reverse`, steps S10–S11: `(m,w)` minimizes `𝓜`; uniqueness of the density (paper 2207–2236)

Record: `docs/proposals/GR-REVERSE.md`. All results here use the
hypothesis `DualInequalityHolds` (`ReverseDefs`; proved by `dualInequalityHolds_unconditional`).

* `weak_le_action_measurable`, `weak_minimizes_action_of_dualInequality` (S10): for `(μ,z) ∈ 𝓜`
  of finite action, `𝓜(m,w) ≤ 𝓜(μ,z)`. The proof is the paper's: the tangent of `F`
  (`Fprim_tangent`, 2217), the dual inequality for the pair `(u,α)`, `(μ,z)` (`dual_leq`), and the
  energy equality (`dual_eq`, item 5) for `(u,α)`, `(m,w)`.
* `reverse_of_pending`: the statement of Proposition `reverse` (2164–2168), with the two hypotheses
  `DualInequalityHolds` and `RelaxationHolds`.
* `weak_density_unique_of_dualInequality` (S11): two weak solutions have the same density and the
  same flux a.e. (the argument of the proof of `thm:main`, 2331–2335, with the uniqueness half of
  `duality`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

section Min

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
  {u m : SpaceTime N → ℝ} {g : SpaceTime N → Point N} {τ : SignedMeasure (SpaceTime N)}
  {u0 uEnd : Point N → ℝ} {uLat : SpaceTime N → ℝ}
include hp

/-- **`(m,w)` beats every measurable finite-action `(μ,z) ∈ 𝓜`** (2207–2236). -/
theorem weak_le_action_measurable (hD : DualInequalityHolds a b T f H m0 j uT q r)
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat)
    {μ : SpaceTime N → ℝ} {z : SpaceTime N → Point N}
    (hμm : Measurable μ) (hzm : Measurable z) (hadm : IsAdmissible a b T m0 j μ z)
    (hfin : actionM a b T f H m0 j uT μ z < ⊤) :
    actionM a b T f H m0 j uT m (weakFlux Hp m g) ≤ actionM a b T f H m0 j uT μ z := by
  have hcyl : ∀ᵐ x ∂(cylMeasure a b T), x ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_cylinder a b T)
  obtain ⟨hμq, hΦμ, ℓ, hℓ, hperspℓ⟩ := finite_action_real hp hμm hzm hadm.nonneg_m hfin
  have hΦ := Fprim_integrable hp hw.density_lq hw.density_nonneg
  obtain ⟨hΨ, hact⟩ := weak_actionM_eq hp hw
  have hα := source_memLp hp hw.density_lq hw.density_nonneg
  have hmα : Integrable (fun x => m x * f x.1 x.2 (m x)) (cylMeasure a b T) :=
    integrable_mul_of_Lq hp.q_gt hw.density_lq hα
  have hμα : Integrable (fun x => μ x * f x.1 x.2 (m x)) (cylMeasure a b T) :=
    integrable_mul_of_Lq hp.q_gt hμq hα
  -- the action of `(μ,z)` as a real number
  have hactμ : actionM a b T f H m0 j uT μ z =
      (((∫ x, Fprim f x.1 x.2 (μ x) ∂(cylMeasure a b T)) + (∫ x, ℓ x ∂(cylMeasure a b T)) +
        terminalPairing a b T m0 j uT z : ℝ) : EReal) := by
    have e1 : erealIntegral (cylMeasure a b T) (fun x => actionDens f H x (μ x) (z x)) =
        erealIntegral (cylMeasure a b T)
          (fun x => ((Fprim f x.1 x.2 (μ x) + ℓ x : ℝ) : EReal)) := by
      refine erealIntegral_congr_ae ?_
      filter_upwards [hperspℓ] with x hx
      simp only [actionDens, hx, EReal.coe_add]
    unfold actionM
    rw [e1, erealIntegral_coe_eq (fun x => Fprim f x.1 x.2 (μ x) + ℓ x) (hΦμ.add hℓ),
      integral_add hΦμ hℓ, ← EReal.coe_add]
  -- the dual inequality for `(u, α)` and `(μ, z)`
  have hdc := hD.of_admissible hp (weakData_isAdmissible hp hw) hadm hfin
  unfold DualConclusion at hdc
  rw [erealIntegral_congr_ae hperspℓ, erealIntegral_coe_eq _ hℓ, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hdc
  change (∫ x, u0 x * m0 x ∂(boxMeasure a b)) + ∫ x, j x * uLat x ∂(lateralMeasure a b T) ≤
    terminalPairing a b T m0 j uT z + (∫ x, μ x * f x.1 x.2 (m x) ∂(cylMeasure a b T))
      + ∫ x, ℓ x ∂(cylMeasure a b T) at hdc
  -- the tangent inequality for `F`
  have htan : (∫ x, Fprim f x.1 x.2 (m x) ∂(cylMeasure a b T)) +
      ((∫ x, μ x * f x.1 x.2 (m x) ∂(cylMeasure a b T)) -
        ∫ x, m x * f x.1 x.2 (m x) ∂(cylMeasure a b T)) ≤
      ∫ x, Fprim f x.1 x.2 (μ x) ∂(cylMeasure a b T) := by
    have hdiff : Integrable (fun x => μ x * f x.1 x.2 (m x) - m x * f x.1 x.2 (m x))
        (cylMeasure a b T) := hμα.sub hmα
    rw [← integral_sub hμα hmα, ← integral_add hΦ hdiff]
    refine integral_mono_ae (hΦ.add hdiff) hΦμ ?_
    filter_upwards [hcyl, hw.density_nonneg, hadm.nonneg_m] with x hx h1 h2
    have := Fprim_tangent hp (Ioo_subset_Icc_self hx.1) hx.2 h1 h2
    linarith
  -- the energy equality for `(u, α)` and `(m, w)`
  have e2 : (∫ x, m x * (Hstar H x.2 (Hp x.2 (g x)) + f x.1 x.2 (m x)) ∂(cylMeasure a b T)) =
      (∫ x, m x * Hstar H x.2 (Hp x.2 (g x)) ∂(cylMeasure a b T)) +
        ∫ x, m x * f x.1 x.2 (m x) ∂(cylMeasure a b T) := by
    rw [← integral_add hΨ hmα]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [mul_add])
  have hen : (∫ x, u0 x * m0 x ∂(boxMeasure a b)) +
      ∫ x, j x * uLat x ∂(lateralMeasure a b T) =
      terminalPairing a b T m0 j uT (weakFlux Hp m g) +
        ∫ x, m x * (Hstar H x.2 (Hp x.2 (g x)) + f x.1 x.2 (m x)) ∂(cylMeasure a b T) :=
    hw.energy_eq
  rw [e2] at hen
  rw [hact, hactμ, EReal.coe_le_coe_iff]
  linarith

end Min

section Reverse

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
  {u m : SpaceTime N → ℝ} {g : SpaceTime N → Point N} {τ : SignedMeasure (SpaceTime N)}
  {u0 uEnd : Point N → ℝ} {uLat : SpaceTime N → ℝ}
include hp

/-- **`(m,w)` minimizes `𝓜` (S10), from the dual inequality** (2207–2236). -/
theorem weak_minimizes_action_of_dualInequality (hD : DualInequalityHolds a b T f H m0 j uT q r)
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat)
    {μ : SpaceTime N → ℝ} {z : SpaceTime N → Point N} (hadm : IsAdmissible a b T m0 j μ z) :
    actionM a b T f H m0 j uT m (weakFlux Hp m g) ≤ actionM a b T f H m0 j uT μ z := by
  by_cases hfin : actionM a b T f H m0 j uT μ z < ⊤
  swap
  · rw [not_lt_top_iff.mp hfin]; exact le_top
  have hmm := hadm.integrable_m.aestronglyMeasurable
  have hwm : AEMeasurable z (cylMeasure a b T) :=
    aemeasurable_pi_iff.mpr fun i => (hadm.integrable_w i).aemeasurable
  have hadm' := isAdmissible_congr hadm hmm.ae_eq_mk hwm.ae_eq_mk
  have hcongr := actionM_congr (f := f) (H := H) (m0 := m0) (j := j) (uT := uT)
    hmm.ae_eq_mk hwm.ae_eq_mk
  rw [hcongr]
  exact weak_le_action_measurable hp hD hw hmm.stronglyMeasurable_mk.measurable
    hwm.measurable_mk hadm' (hcongr ▸ hfin)

include hpos in
/-- **Proposition `reverse`** (2164–2168), with the two hypotheses `DualInequalityHolds` and
`RelaxationHolds`. A weak solution gives
`(u,α) ∈ 𝒦`, `(m,w) ∈ 𝓜` of finite action, and they minimize `𝒦` and `𝓜`, with
`inf 𝒦 = 𝒦(u,α) = inf 𝓘 = −𝓜(m,w)`. -/
theorem reverse_of_pending (hD : DualInequalityHolds a b T f H m0 j uT q r)
    (hrel : RelaxationHolds a b T f H m0 j uT q r)
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat) :
    (weakData f u m g τ u0 uEnd uLat).IsAdmissible a b T H uT q r ∧
    IsAdmissible a b T m0 j m (weakFlux Hp m g) ∧
    actionM a b T f H m0 j uT m (weakFlux Hp m g) < ⊤ ∧
    (∀ d' : RelaxedData N, d'.IsAdmissible a b T H uT q r →
      relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) ≤ relaxedK a b T f m0 j d') ∧
    (∀ (μ : SpaceTime N → ℝ) (z : SpaceTime N → Point N), IsAdmissible a b T m0 j μ z →
      actionM a b T f H m0 j uT m (weakFlux Hp m g) ≤ actionM a b T f H m0 j uT μ z) ∧
    relaxedValue a b T f H m0 j uT q r =
      ((relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) : ℝ) : EReal) ∧
    primalValue a b T f H m0 j uT = -(actionM a b T f H m0 j uT m (weakFlux Hp m g)) := by
  obtain ⟨hd, hmin, hV, hP⟩ := weak_minimizes_relaxed_of_relaxation hp hpos hrel hw
  refine ⟨hd, weak_isAdmissible hp hw, ?_, hmin, fun μ z hμ => ?_, hV, ?_⟩
  · rw [(weak_actionM_eq hp hw).2]; exact EReal.coe_lt_top _
  · exact weak_minimizes_action_of_dualInequality hp hD hw hμ
  · rw [hP, neg_actionM_weak hp hw]

include hpos in
/-- **Uniqueness of the density and the flux** (S11; `thm:main`, 2331–2335). Two weak solutions
`(u₁,m₁)`, `(u₂,m₂)` have `m₁ = m₂` and `m₁ H_p(x,∇u₁) = m₂ H_p(x,∇u₂)` a.e. in the cylinder:
each `(m_i, w_i)` is a minimizer of `𝓜` by `weak_minimizes_action_of_dualInequality`, and the
minimizer is unique (`duality`). Under `hp`, `hp3` and the dual inequality only (no `hp4`). -/
theorem weak_density_unique_of_dualInequality
    (hD : DualInequalityHolds a b T f H m0 j uT q r)
    {u₁ m₁ u₂ m₂ : SpaceTime N → ℝ} {g₁ g₂ : SpaceTime N → Point N}
    {τ₁ τ₂ : SignedMeasure (SpaceTime N)} {u0₁ uEnd₁ u0₂ uEnd₂ : Point N → ℝ}
    {uLat₁ uLat₂ : SpaceTime N → ℝ}
    (h₁ : IsWeakSolution a b T H Hp f m0 j uT q r u₁ m₁ g₁ τ₁ u0₁ uEnd₁ uLat₁)
    (h₂ : IsWeakSolution a b T H Hp f m0 j uT q r u₂ m₂ g₂ τ₂ u0₂ uEnd₂ uLat₂) :
    m₁ =ᵐ[cylMeasure a b T] m₂ ∧
      ∀ᵐ z ∂(cylMeasure a b T), weakFlux Hp m₁ g₁ z = weakFlux Hp m₂ g₂ z := by
  obtain ⟨m, w, -, -, -, -, -, -, huniq⟩ := duality hp hpos
  have k₁ := huniq m₁ (weakFlux Hp m₁ g₁) (weak_isAdmissible hp h₁)
    (fun μ z hμ => weak_minimizes_action_of_dualInequality hp hD h₁ hμ)
  have k₂ := huniq m₂ (weakFlux Hp m₂ g₂) (weak_isAdmissible hp h₂)
    (fun μ z hμ => weak_minimizes_action_of_dualInequality hp hD h₂ hμ)
  refine ⟨k₁.1.trans k₂.1.symm, ?_⟩
  filter_upwards [k₁.2, k₂.2] with z e1 e2
  rw [e1, e2]

end Reverse

end GomesRicciardiChallenge
end
