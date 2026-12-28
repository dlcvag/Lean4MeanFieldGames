/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ReverseFlux

/-!
# `reverse`, steps S7–S9: the value `𝒦(u,α) = −𝓜(m,w)` and minimality for `𝒦` (paper 2181–2206)

Record: `docs/proposals/GR-REVERSE.md`.

* `relaxedK_weakData`: `𝒦(u, f(m)) = −(∫ F(m) + ∫ m H^*(x,H_p(x,∇u)) + terminalPairing)`. Uses the
  energy equality (item 5, `energy_eq`) and the Fenchel equality `F^*(f(m)) + F(m) = f(m) m`
  (`Fstar_f_eq`), so that the terms `∫ m α` cancel (the last two lines of 2203–2205).
* `weak_duality_of_admissible`: weak duality for admissible pairs without measurability
  (`weak_duality` applied to measurable representatives, as in `duality`).
* `relaxedK_weakData_le_primalI`: `𝒦(u,α) ≤ 𝓘(v)` for every `v ∈ 𝓘` (2183–2206); the Green
  identity against the `C¹` test `v` and the two Fenchel inequalities are inside `weak_duality`.
  **Unconditional.**
* `weak_minimizes_relaxed_of_relaxation` (S9): `(u,α)` minimizes `𝒦` over `𝒦`, with the hypothesis
  `RelaxationHolds` (the paper's "thanks to `FinalDuality`", 2181).
* `weak_minimizes_relaxed_of_dualInequality`: the same conclusion from
  `DualInequalityHolds` instead (not the paper's route: it uses the dual inequality for the pair
  `(d', (m,w))` with `d' ∈ 𝒦` arbitrary).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

section Weak

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)
  {u m : SpaceTime N → ℝ} {g : SpaceTime N → Point N} {τ : SignedMeasure (SpaceTime N)}
  {u0 uEnd : Point N → ℝ} {uLat : SpaceTime N → ℝ}
include hp

/-- **The value of the relaxed functional at `(u, f(m))`** (2203–2205):
`𝒦(u,α) = −(∫ F(m) + ∫ m H^*(x,H_p(x,∇u)) + terminalPairing)`. Fields used: `energy_eq`,
`energy_integrable`, `density_lq`, `density_nonneg`. -/
theorem relaxedK_weakData
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat) :
    relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) =
      -((∫ z, Fprim f z.1 z.2 (m z) ∂(cylMeasure a b T)) +
        (∫ z, m z * Hstar H z.2 (Hp z.2 (g z)) ∂(cylMeasure a b T)) +
        terminalPairing a b T m0 j uT (weakFlux Hp m g)) := by
  have hΦ := Fprim_integrable hp hw.density_lq hw.density_nonneg
  have hmf : Integrable (fun z => m z * f z.1 z.2 (m z)) (cylMeasure a b T) :=
    integrable_mul_of_Lq hp.q_gt hw.density_lq (source_memLp hp hw.density_lq hw.density_nonneg)
  have hΨ := (weak_actionM_eq hp hw).1
  have hcyl : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_cylinder a b T)
  have e1 : (∫ z, Fstar f z.1 z.2 (f z.1 z.2 (m z)) ∂(cylMeasure a b T)) =
      (∫ z, m z * f z.1 z.2 (m z) ∂(cylMeasure a b T)) -
        ∫ z, Fprim f z.1 z.2 (m z) ∂(cylMeasure a b T) := by
    rw [← integral_sub hmf hΦ]
    refine integral_congr_ae ?_
    filter_upwards [hcyl, hw.density_nonneg] with z hz hmz
    have := Fstar_f_eq hp (Ioo_subset_Icc_self hz.1) hz.2 hmz
    linarith
  have e2 : (∫ z, m z * (Hstar H z.2 (Hp z.2 (g z)) + f z.1 z.2 (m z))
      ∂(cylMeasure a b T)) =
      (∫ z, m z * Hstar H z.2 (Hp z.2 (g z)) ∂(cylMeasure a b T)) +
        ∫ z, m z * f z.1 z.2 (m z) ∂(cylMeasure a b T) := by
    rw [← integral_add hΨ hmf]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [mul_add])
  have hen : (∫ x, u0 x * m0 x ∂(boxMeasure a b)) +
      ∫ z, j z * uLat z ∂(lateralMeasure a b T) =
      terminalPairing a b T m0 j uT (weakFlux Hp m g) +
        ∫ z, m z * (Hstar H z.2 (Hp z.2 (g z)) + f z.1 z.2 (m z)) ∂(cylMeasure a b T) :=
    hw.energy_eq
  change (∫ z, Fstar f z.1 z.2 (f z.1 z.2 (m z)) ∂(cylMeasure a b T)) -
    (∫ x, u0 x * m0 x ∂(boxMeasure a b)) - ∫ z, j z * uLat z ∂(lateralMeasure a b T) = _
  rw [e1]
  rw [e2] at hen
  linarith

/-- **`𝒦(u,α) = −𝓜(m,w)`** as an equality in `EReal`. -/
theorem neg_actionM_weak
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat) :
    -(actionM a b T f H m0 j uT m (weakFlux Hp m g)) =
      ((relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) : ℝ) : EReal) := by
  rw [(weak_actionM_eq hp hw).2, relaxedK_weakData hp hw, ← EReal.coe_neg]

end Weak

section Duality

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
include hp hpos

/-- **Weak duality for admissible pairs** (no measurability assumption): `−𝓜(m,w) ≤ 𝓘(v)` for
`(m,w) ∈ 𝓜` of finite action and `v ∈ 𝓘`. -/
theorem weak_duality_of_admissible {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hadm : IsAdmissible a b T m0 j m w) (hfin : actionM a b T f H m0 j uT m w < ⊤)
    {v : C1Cyl a b T} (hv : v ∈ termSet a b T uT) :
    -(actionM a b T f H m0 j uT m w) ≤ ((primalI f H m0 j v : ℝ) : EReal) := by
  obtain ⟨x₀, hx0v, hx0t, hx0g⟩ := exists_terminalDatum hp (uT := uT)
  have hmm := hadm.integrable_m.aestronglyMeasurable
  have hwm : AEMeasurable w (cylMeasure a b T) :=
    aemeasurable_pi_iff.mpr fun i => (hadm.integrable_w i).aemeasurable
  have hadm' := isAdmissible_congr hadm hmm.ae_eq_mk hwm.ae_eq_mk
  have hcongr := actionM_congr (f := f) (H := H) (m0 := m0) (j := j) (uT := uT)
    hmm.ae_eq_mk hwm.ae_eq_mk
  rw [hcongr]
  exact weak_duality hp hpos hx0v hx0t hx0g hmm.stronglyMeasurable_mk.measurable
    hwm.measurable_mk hadm'.integrable_m hadm'.integrable_w hadm'.nonneg_m
    (fun ξ hξ => c1_equation_of_admissible hp hadm' ξ hξ) (hcongr ▸ hfin) hv

variable {u m : SpaceTime N → ℝ} {g : SpaceTime N → Point N} {τ : SignedMeasure (SpaceTime N)}
  {u0 uEnd : Point N → ℝ} {uLat : SpaceTime N → ℝ}

/-- **`𝒦(u,α) ≤ 𝓘(v)` for `v ∈ 𝓘`** (2183–2206), unconditionally. -/
theorem coe_relaxedK_weakData_le_primalValue
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat) :
    ((relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) : ℝ) : EReal) ≤
      primalValue a b T f H m0 j uT := by
  classical
  have hfin : actionM a b T f H m0 j uT m (weakFlux Hp m g) < ⊤ := by
    rw [(weak_actionM_eq hp hw).2]; exact EReal.coe_lt_top _
  unfold primalValue
  refine le_iInf fun v => ?_
  by_cases hv : v ∈ termSet a b T uT
  · simp only [hv, ite_true]
    rw [← neg_actionM_weak hp hw]
    exact weak_duality_of_admissible hp hpos (weak_isAdmissible hp hw) hfin hv
  · simp only [hv, ite_false]
    exact le_top

/-- **`(u,α)` minimizes `𝒦` (S9, 2181), with the relaxation theorem as hypothesis.** Also the
equalities `inf 𝒦 = 𝒦(u,α) = inf 𝓘 = −𝓜(m,w)`. -/
theorem weak_minimizes_relaxed_of_relaxation
    (hrel : RelaxationHolds a b T f H m0 j uT q r)
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat) :
    (weakData f u m g τ u0 uEnd uLat).IsAdmissible a b T H uT q r ∧
    (∀ d' : RelaxedData N, d'.IsAdmissible a b T H uT q r →
      relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) ≤ relaxedK a b T f m0 j d') ∧
    relaxedValue a b T f H m0 j uT q r =
      ((relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) : ℝ) : EReal) ∧
    primalValue a b T f H m0 j uT =
      ((relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) : ℝ) : EReal) := by
  have hd := weakData_isAdmissible hp hw
  have h1 := coe_relaxedK_weakData_le_primalValue hp hpos hw
  have h2 : relaxedValue a b T f H m0 j uT q r ≤
      ((relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) : ℝ) : EReal) :=
    relaxedValue_le hd
  have h3 := hrel
  have hP : primalValue a b T f H m0 j uT =
      ((relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) : ℝ) : EReal) :=
    le_antisymm (h3.trans h2) h1
  refine ⟨hd, fun d' hd' => ?_, le_antisymm h2 (h1.trans h3), hP⟩
  have := relaxedValue_le (f := f) (m0 := m0) (j := j) hd'
  have h4 : ((relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) : ℝ) : EReal) ≤
      relaxedValue a b T f H m0 j uT q r := h1.trans h3
  exact EReal.coe_le_coe_iff.mp (h4.trans this)

/-- **`(u,α)` minimizes `𝒦` from the dual inequality** (not the paper's route): for
`d' ∈ 𝒦`, `𝒦(d') ≥ −𝓜(m,w) = 𝒦(u,α)`, by the dual inequality for the pair `(d', (m,w))` and the
Fenchel inequality `F^*(α') ≥ α' m − F(m)`. -/
theorem weak_minimizes_relaxed_of_dualInequality
    (hD : DualInequalityHolds a b T f H m0 j uT q r)
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat)
    {d' : RelaxedData N} (hd' : d'.IsAdmissible a b T H uT q r) :
    relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) ≤ relaxedK a b T f m0 j d' := by
  have hfin : actionM a b T f H m0 j uT m (weakFlux Hp m g) < ⊤ := by
    rw [(weak_actionM_eq hp hw).2]; exact EReal.coe_lt_top _
  have hdc := DualInequalityHolds.of_admissible hp hD hd' (weak_isAdmissible hp hw) hfin
  obtain ⟨hΨ, -⟩ := weak_actionM_eq hp hw
  have hΦ := Fprim_integrable hp hw.density_lq hw.density_nonneg
  have hmα : Integrable (fun z => m z * d'.α z) (cylMeasure a b T) :=
    integrable_mul_of_Lq hp.q_gt hw.density_lq hd'.alpha_mem
  have hFs := Fstar_integrable hp hd'.alpha_mem
  -- the Lagrangian cost is `∫ m H^*(H_p)`
  have hpers : erealIntegral (cylMeasure a b T)
      (fun z => perspective (LagE H z.2) (m z, toE (weakFlux Hp m g z))) =
      ((∫ z, m z * Hstar H z.2 (Hp z.2 (g z)) ∂(cylMeasure a b T) : ℝ) : EReal) := by
    rw [← erealIntegral_coe_eq _ hΨ]
    refine erealIntegral_congr_ae ?_
    filter_upwards [hw.density_nonneg] with z hz
    have := perspective_flux (H := H) hz z.2 (Hp z.2 (g z))
    simpa [weakFlux, neg_smul] using this
  unfold DualConclusion at hdc
  rw [hpers, ← EReal.coe_add, EReal.coe_le_coe_iff] at hdc
  have hcyl : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_cylinder a b T)
  have hint : (∫ z, m z * d'.α z ∂(cylMeasure a b T)) -
      (∫ z, Fprim f z.1 z.2 (m z) ∂(cylMeasure a b T)) ≤
      ∫ z, Fstar f z.1 z.2 (d'.α z) ∂(cylMeasure a b T) := by
    rw [← integral_sub hmα hΦ]
    refine integral_mono_ae (hmα.sub hΦ) hFs ?_
    filter_upwards [hcyl, hw.density_nonneg] with z hz hmz
    have := fenchel_young_F hp (Ioo_subset_Icc_self hz.1) hz.2 hmz (d'.α z)
    linarith
  rw [relaxedK_weakData hp hw]
  unfold relaxedK
  linarith

end Duality

end GomesRicciardiChallenge
end
