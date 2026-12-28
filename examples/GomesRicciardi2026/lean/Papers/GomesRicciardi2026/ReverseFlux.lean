/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ReverseFinite

/-!
# `reverse`, steps S4–S6: `(m, w) ∈ 𝓜` with finite action (paper 2178, 822–824)

Record: `docs/proposals/GR-REVERSE.md`. From a weak solution `(u,m)`:

* `weakFlux`: the flux `w = -m H_p(x,∇u)` (the expression of the challenge's `transport` and
  `energy_eq`);
* `perspective_flux`, `actionDens_flux`: `m L(x,w/m) = m H^*(x,H_p)` with the vacuum convention
  (both sides are `0` at `m = 0`), 822–824;
* `weak_isAdmissible`: `(m,w) ∈ 𝓜`. Fields used: `density_lq`, `density_nonneg`,
  `weighted_gradient` (through `flux_integrable_component`), `value_bv.integrable_g`, `transport`;
* `weak_actionM_eq`: `m H^*(x,H_p(x,∇u))` is integrable (fields `energy_integrable`,
  `density_lq`) and `𝓜(m,w) = ∫ F(m) + ∫ m H^*(x,H_p(x,∇u)) + terminalPairing` (finite).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- The flux `w = -m H_p(x,∇u)` of a weak solution (809). -/
def weakFlux (Hp : Point N → Point N → Point N) (m : SpaceTime N → ℝ)
    (g : SpaceTime N → Point N) : SpaceTime N → Point N :=
  fun z => -(m z) • Hp z.2 (g z)

/-- **`m L(x, w/m) = m H^*(x, p)` for `w = -m p`** (822–824), with the vacuum convention of the
perspective: at `m = 0` both sides are `0`. -/
theorem perspective_flux {m : ℝ} (hm : 0 ≤ m) (x p : Point N) :
    perspective (LagE H x) (m, toE (-(m • p))) = ((m * Hstar H x p : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hm with h0 | hpos
  · subst h0
    have h1 : toE (-((0 : ℝ) • p)) = toE (0 : Point N) := by simp
    have h2 : ((0 : ℝ), toE (0 : Point N)) = (0 : ℝ × EuclideanSpace ℝ (Fin N)) := by
      ext <;> simp [toE]
    rw [h1, h2, perspective_zero]
    simp
  · rw [perspective_of_pos _ hpos]
    have hv : WithLp.ofLp (m⁻¹ • toE (-(m • p))) = m⁻¹ • (-(m • p)) := by simp [toE]
    have h3 : -(m⁻¹ • (-(m • p))) = p := by
      rw [smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    have : LagE H x (m⁻¹ • toE (-(m • p))) = Hstar H x p := by
      unfold LagE
      rw [hv, h3]
    rw [this]

/-- The action density at the flux `w = -m p`: `F(m) + m H^*(x,p)`, as an element of `EReal`. -/
theorem actionDens_flux {m : ℝ} (hm : 0 ≤ m) (z : SpaceTime N) (p : Point N) :
    actionDens f H z m (-(m • p)) = ((Fprim f z.1 z.2 m + m * Hstar H z.2 p : ℝ) : EReal) := by
  unfold actionDens
  rw [perspective_flux hm, EReal.coe_add]

section Weak

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)
  {u m : SpaceTime N → ℝ} {g : SpaceTime N → Point N} {τ : SignedMeasure (SpaceTime N)}
  {u0 uEnd : Point N → ℝ} {uLat : SpaceTime N → ℝ}
include hp

theorem weak_g_aestronglyMeasurable
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat) :
    AEStronglyMeasurable g (cylMeasure a b T) :=
  (aemeasurable_pi_iff.mpr fun i => (hw.value_bv.integrable_g i).aemeasurable).aestronglyMeasurable

/-- **`(m, w) ∈ 𝓜`** (2178), `w = -m H_p(x,∇u)`. -/
theorem weak_isAdmissible
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat) :
    IsAdmissible a b T m0 j m (weakFlux Hp m g) where
  integrable_m := hw.density_lq.integrable (ENNReal.one_le_ofReal.mpr hp.q_gt.le)
  integrable_w := fun i => by
    have := (flux_integrable_component hp hw.density_lq hw.density_nonneg
      (weak_g_aestronglyMeasurable hp hw) hw.weighted_gradient i).neg
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp [weakFlux]
  nonneg_m := hw.density_nonneg
  equation := fun ξ => (hw.transport ξ).2.2

/-- **Finite action and the value of the action** (822–824, `energy_integrable`):
`m H^*(x,H_p(x,∇u))` is integrable and
`𝓜(m,w) = ∫ F(m) + ∫ m H^*(x,H_p(x,∇u)) + terminalPairing`. -/
theorem weak_actionM_eq
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat) :
    Integrable (fun z => m z * Hstar H z.2 (Hp z.2 (g z))) (cylMeasure a b T) ∧
    actionM a b T f H m0 j uT m (weakFlux Hp m g) =
      (((∫ z, Fprim f z.1 z.2 (m z) ∂(cylMeasure a b T)) +
        (∫ z, m z * Hstar H z.2 (Hp z.2 (g z)) ∂(cylMeasure a b T)) +
        terminalPairing a b T m0 j uT (weakFlux Hp m g) : ℝ) : EReal) := by
  have hΦ := Fprim_integrable hp hw.density_lq hw.density_nonneg
  have hmf : Integrable (fun z => m z * f z.1 z.2 (m z)) (cylMeasure a b T) :=
    integrable_mul_of_Lq hp.q_gt hw.density_lq (source_memLp hp hw.density_lq hw.density_nonneg)
  have hΨ : Integrable (fun z => m z * Hstar H z.2 (Hp z.2 (g z))) (cylMeasure a b T) := by
    refine (hw.energy_integrable.sub hmf).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    ring
  refine ⟨hΨ, ?_⟩
  have e1 : erealIntegral (cylMeasure a b T)
      (fun z => actionDens f H z (m z) (weakFlux Hp m g z)) =
      erealIntegral (cylMeasure a b T) (fun z => ((Fprim f z.1 z.2 (m z) +
        m z * Hstar H z.2 (Hp z.2 (g z)) : ℝ) : EReal)) := by
    refine erealIntegral_congr_ae ?_
    filter_upwards [hw.density_nonneg] with z hz
    have := actionDens_flux (f := f) (H := H) hz z (Hp z.2 (g z))
    simpa [weakFlux, neg_smul] using this
  unfold actionM
  rw [e1, erealIntegral_coe_eq (fun z => Fprim f z.1 z.2 (m z) +
    m z * Hstar H z.2 (Hp z.2 (g z))) (hΦ.add hΨ), integral_add hΦ hΨ, ← EReal.coe_add]

end Weak

end GomesRicciardiChallenge
end
