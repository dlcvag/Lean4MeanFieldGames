/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ExistenceMFGClip
import Papers.GomesRicciardi2026.PointwiseDefects
import Papers.GomesRicciardi2026.PointwiseFinite

/-!
# `teo:ex_mfg`: the Hamilton–Jacobi equality on `{m > 0}` (packet P12, `u:HJ-contact`, 2144–2160)

Record: `docs/proposals/GR-EXISTENCE-MFG.md`. No new definition.

Let `d` be a minimizer of `𝒦` with `α ≥ f(·,0)` (the paper's clipping, 2046) and `α = f(m)` where
`m > 0`. Write `A = -u_t^{ac} + H(x,∇u)` (`u_t^{ac}` the density of the absolutely continuous part
of `u_t`). The Lebesgue decomposition gives `A ≤ α` almost everywhere and `u_t^s ≥ 0`
(`ae_form_of_hj`, `gap:measure-order`). The clipped datum `d̃ = (u, A ∨ f(·,0))` is in `𝒦`
(`withAlpha_admissible`, which is where the Green formula in time against the tests `C^{1,0}` is
used), has `α̃ ≤ α` and the same traces, hence `F*(α̃) ≤ F*(α)` and by minimality
`∫ F*(α̃) = ∫ F*(α)`; `F*` is strictly increasing above `f(·,0)`, so `α̃ = α` almost
everywhere, and on `{m > 0}`, `A ∨ f(·,0) = f(m) > f(·,0)` gives `A = f(m)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

section Contact

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **`u:HJ-contact`** (2144–2160): `-u_t^{ac} + H(x,∇u) = f(t,x,m)` almost everywhere on
`{m > 0}`, for a minimizer `d` of `𝒦` with `α ≥ f(·,0)` and `α = f(m)` on `{m > 0}`. -/
theorem hj_contact (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    (hmin : relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d : ℝ) : EReal))
    (hge : ∀ᵐ z ∂(cylMeasure a b T), f z.1 z.2 0 ≤ d.α z)
    (huT : Integrable uT (boxMeasure a b)) {m : SpaceTime N → ℝ}
    (hcoup : ∀ᵐ z ∂(cylMeasure a b T), 0 < m z → d.α z = f z.1 z.2 (m z)) :
    ∀ᵐ z ∂(cylMeasure a b T), 0 < m z →
      -(timeDerivAC d.τ z) + H z.2 (d.g z) = f z.1 z.2 (m z) := by
  classical
  set μ := cylMeasure a b T with hμ
  have hT := hp.time_pos
  have hq := hp.q_gt
  have hgm : MemLp d.g (ENNReal.ofReal r) μ := memLp_pi_iff.mpr hd.grad_mem
  have hH : Integrable (fun z => H z.2 (d.g z)) μ := H_integrable hp hd.grad_mem
  obtain ⟨-, hA⟩ := ae_form_of_hj hT hq hd hH
  have hAm : AEStronglyMeasurable (fun z => -(timeDerivAC d.τ z) + H z.2 (d.g z)) μ := by
    have h1 : Measurable (timeDerivAC d.τ) := SignedMeasure.measurable_rnDeriv _ _
    exact h1.aestronglyMeasurable.neg.add (H_comp_aestronglyMeasurable hp hgm.aestronglyMeasurable)
  set α' : SpaceTime N → ℝ := fun z =>
    max (-(timeDerivAC d.τ z) + H z.2 (d.g z)) (f z.1 z.2 0) with hα'
  have hα'mem := clip_memLp hp hAm hd.alpha_mem hA hge
  have hd' := withAlpha_admissible hT hq hd hH hα'mem
    (Eventually.of_forall fun z => le_max_left _ _) huT
  have hα'le : ∀ᵐ z ∂μ, α' z ≤ d.α z := by
    filter_upwards [hA, hge] with z h1 h2 using max_le h1 h2
  -- the values
  have h1 := relaxedValue_le (f := f) (m0 := m0) (j := j) hd'
  rw [hmin] at h1
  have h1' : relaxedK a b T f m0 j d ≤ relaxedK a b T f m0 j (d.withAlpha α') := by
    exact_mod_cast h1
  have hFα := Fstar_integrable hp hd.alpha_mem
  have hFα' := Fstar_integrable hp hα'mem
  have hcyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  have hmono : ∀ᵐ z ∂μ, Fstar f z.1 z.2 (α' z) ≤ Fstar f z.1 z.2 (d.α z) := by
    filter_upwards [hα'le, hcyl] with z h2 hz
    exact Fstar_monotone hp (Ioo_subset_Icc_self hz.1) hz.2 h2
  have hK : relaxedK a b T f m0 j (d.withAlpha α') - relaxedK a b T f m0 j d =
      (∫ z, Fstar f z.1 z.2 (α' z) ∂μ) - ∫ z, Fstar f z.1 z.2 (d.α z) ∂μ := by
    simp only [relaxedK, RelaxedData.withAlpha]; ring
  have hle : (∫ z, Fstar f z.1 z.2 (α' z) ∂μ) ≤ ∫ z, Fstar f z.1 z.2 (d.α z) ∂μ :=
    integral_mono_ae hFα' hFα hmono
  have hint0 : (∫ z, (Fstar f z.1 z.2 (d.α z) - Fstar f z.1 z.2 (α' z)) ∂μ) = 0 := by
    rw [integral_sub hFα hFα']
    linarith
  have hzero := ae_zero_of_integral_zero (d := fun z => Fstar f z.1 z.2 (d.α z) -
    Fstar f z.1 z.2 (α' z)) (hmono.mono fun z hz => sub_nonneg.mpr hz) (hFα.sub hFα') hint0
  -- `α' = α`
  filter_upwards [hzero, hα'le, hge, hcyl, hcoup] with z h1 h2 h3 hz h4 hm
  have h5 : Fstar f z.1 z.2 (α' z) = Fstar f z.1 z.2 (d.α z) := by linarith
  have h6 : f z.1 z.2 0 ≤ α' z := le_max_right _ _
  have h7 := clip_eq_of_Fstar_eq hp (Ioo_subset_Icc_self hz.1) hz.2 h6 h2 h5
  -- on `{m > 0}`
  have h8 : max (-(timeDerivAC d.τ z) + H z.2 (d.g z)) (f z.1 z.2 0) = f z.1 z.2 (m z) := by
    have : α' z = f z.1 z.2 (m z) := h7.trans (h4 hm)
    exact this
  exact eq_of_clip_eq hp (Ioo_subset_Icc_self hz.1) hz.2 hm h8

end Contact

end GomesRicciardiChallenge
end
