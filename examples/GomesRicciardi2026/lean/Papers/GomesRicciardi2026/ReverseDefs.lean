/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.PointwiseDual
import Papers.GomesRicciardi2026.PointwiseFinite
import Papers.GomesRicciardi2026.RelaxedSmooth
import Papers.GomesRicciardi2026.DualityTheorem

/-!
# `reverse` (packet P13): the two hypotheses `DualInequalityHolds`, `RelaxationHolds`

Record: `docs/proposals/GR-REVERSE.md`. The proof of the paper's
Proposition `reverse` (2164–2236) uses two results that were not yet proved when this file was
written (both are now proved: `dualInequalityHolds_unconditional` and
`relaxationHolds_unconditional`, `BoundaryHolderCorollaries.lean`). Each is stated once here as a
`Prop`, and appears as a hypothesis of the theorems whose names end in
`_of_dualInequality` or `_of_relaxation`, and nowhere else.

* `DualInequalityHolds`: the conclusion of the dual inequality `cor:dual` (1801–1834) for every
  pair of the relaxed class `𝒦` and every finite-action admissible `(m,w)`. It is supplied, for a
  given pair, by `dual_inequality_finite_action_of_recovery` once the recovery sequence with
  convergence of the initial and lateral traces exists (the recovery lemma and the trace
  question `Q7`, another packet). Proved by `dualInequalityHolds_unconditional`.
* `RelaxationHolds`: `inf_𝒦 = inf_𝓘`, in the form `primalValue ≤ relaxedValue` (the other
  inequality is `relaxedValue_le_primalValue`), the relaxation theorem, equation `FinalDuality`
  (1337). Proved by `relaxationHolds_unconditional`.

The definitions here are new and internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- The conclusion of the dual inequality `cor:dual` (1801–1834) for the datum `d ∈ 𝒦` and the
pair `(m,w)`: `∫ u0 m₀ + ∫∫ j uLat ≤ ∫ m(T) u_T + ∫∫ m α + ∫∫ m L(x,w/m)`, in `EReal` (the
terminal term is the challenge's `terminalPairing`, `remark35`, 1080). -/
def DualConclusion (a b : Point N) (T : ℝ) (H : Point N → Point N → ℝ) (m0 : Point N → ℝ)
    (j : SpaceTime N → ℝ) (uT : Point N → ℝ) (d : RelaxedData N) (m : SpaceTime N → ℝ)
    (w : SpaceTime N → Point N) : Prop :=
  (((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
      ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) : ℝ) : EReal) ≤
    ((terminalPairing a b T m0 j uT w + ∫ z, m z * d.α z ∂(cylMeasure a b T) : ℝ) : EReal)
      + erealIntegral (cylMeasure a b T)
        (fun z => perspective (LagE H z.2) (m z, toE (w z)))

/-- **The dual inequality** (proved by `dualInequalityHolds_unconditional`). For every `d ∈ 𝒦` and
every measurable `(m,w)` of finite action (`m ≥ 0`, integrable, the continuity equation against the
`C¹` tests vanishing at `T`), `DualConclusion d m w`. This is exactly the conclusion of
`dual_inequality_finite_action_of_recovery`, which proves it for a datum `d` once a recovery
sequence with trace convergence is given. -/
def DualInequalityHolds (a b : Point N) (T : ℝ) (f : ℝ → Point N → ℝ → ℝ)
    (H : Point N → Point N → ℝ) (m0 : Point N → ℝ) (j : SpaceTime N → ℝ) (uT : Point N → ℝ)
    (q r : ℝ) : Prop :=
  ∀ (d : RelaxedData N), d.IsAdmissible a b T H uT q r →
    ∀ (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N), Measurable m → Measurable w →
      Integrable m (cylMeasure a b T) → (∀ i, Integrable (fun z => w z i) (cylMeasure a b T)) →
      (∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z) →
      (∀ ξ ∈ topVanish a b T,
        (∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T))
          + lamFun a b T m0 j ξ = 0) →
      actionM a b T f H m0 j uT m w < ⊤ →
      DualConclusion a b T H m0 j uT d m w

/-- **The relaxation theorem** `inf_𝒦 = inf_𝓘` (`FinalDuality`, 1337; proved by
`relaxationHolds_unconditional`), in the form `primalValue ≤ relaxedValue`. The other inequality is
`relaxedValue_le_primalValue`. -/
def RelaxationHolds (a b : Point N) (T : ℝ) (f : ℝ → Point N → ℝ → ℝ)
    (H : Point N → Point N → ℝ) (m0 : Point N → ℝ) (j : SpaceTime N → ℝ) (uT : Point N → ℝ)
    (q r : ℝ) : Prop :=
  primalValue a b T f H m0 j uT ≤ relaxedValue a b T f H m0 j uT q r

/-- `DualConclusion` only depends on `(m,w)` up to a.e. equality. -/
theorem DualConclusion.congr {d : RelaxedData N} {m m' : SpaceTime N → ℝ}
    {w w' : SpaceTime N → Point N} (hm : m =ᵐ[cylMeasure a b T] m')
    (hw : ∀ᵐ z ∂(cylMeasure a b T), w z = w' z)
    (h : DualConclusion a b T H m0 j uT d m w) : DualConclusion a b T H m0 j uT d m' w' := by
  unfold DualConclusion at *
  have e1 : terminalPairing a b T m0 j uT w = terminalPairing a b T m0 j uT w' := by
    have : (∫ z, w z ⬝ gradField uT z.2 ∂(cylMeasure a b T)) =
        ∫ z, w' z ⬝ gradField uT z.2 ∂(cylMeasure a b T) :=
      integral_congr_ae (by filter_upwards [hw] with z hz; rw [hz])
    simp only [terminalPairing, this]
  have e2 : (∫ z, m z * d.α z ∂(cylMeasure a b T)) = ∫ z, m' z * d.α z ∂(cylMeasure a b T) :=
    integral_congr_ae (by filter_upwards [hm] with z hz; rw [hz])
  have e3 : erealIntegral (cylMeasure a b T)
        (fun z => perspective (LagE H z.2) (m z, toE (w z))) =
      erealIntegral (cylMeasure a b T)
        (fun z => perspective (LagE H z.2) (m' z, toE (w' z))) :=
    erealIntegral_congr_ae (by filter_upwards [hm, hw] with z h1 h2; rw [h1, h2])
  rwa [← e1, ← e2, ← e3]

/-- **The dual inequality for admissible pairs, without measurability.** From
`DualInequalityHolds`, for every `d ∈ 𝒦` and every `(m,w) ∈ 𝓜` of finite action. -/
theorem DualInequalityHolds.of_admissible (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hD : DualInequalityHolds a b T f H m0 j uT q r) {d : RelaxedData N}
    (hd : d.IsAdmissible a b T H uT q r) {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hadm : IsAdmissible a b T m0 j m w) (hfin : actionM a b T f H m0 j uT m w < ⊤) :
    DualConclusion a b T H m0 j uT d m w := by
  have hmm := hadm.integrable_m.aestronglyMeasurable
  have hwm : AEMeasurable w (cylMeasure a b T) :=
    aemeasurable_pi_iff.mpr fun i => (hadm.integrable_w i).aemeasurable
  have hadm' := isAdmissible_congr hadm hmm.ae_eq_mk hwm.ae_eq_mk
  have hcongr := actionM_congr (f := f) (H := H) (m0 := m0) (j := j) (uT := uT)
    hmm.ae_eq_mk hwm.ae_eq_mk
  have h := hD d hd _ _ hmm.stronglyMeasurable_mk.measurable hwm.measurable_mk
    hadm'.integrable_m hadm'.integrable_w hadm'.nonneg_m
    (fun ξ hξ => c1_equation_of_admissible hp hadm' ξ hξ) (hcongr ▸ hfin)
  exact h.congr hmm.ae_eq_mk.symm (hwm.ae_eq_mk.mono fun z hz => hz.symm)

end GomesRicciardiChallenge
end
