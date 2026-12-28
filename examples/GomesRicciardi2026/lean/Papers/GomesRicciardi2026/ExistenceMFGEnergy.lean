/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.StrongRecovery
import Papers.GomesRicciardi2026.PointwiseDefects
import Papers.GomesRicciardi2026.ReverseFinite

/-!
# `teo:ex_mfg`: the energy identity and the vanishing coupling defect (packet P12, 2045–2090)

Record: `docs/proposals/GR-EXISTENCE-MFG.md`. No new definition.

For a minimizer `d` of `𝒦` and a minimizer `(m,w)` of `𝓜`, with `inf 𝒦 = -min 𝓜`:

* the Lagrangian cost is a real integrable function `ℓ` (`finite_action_real`), so the equality
  `𝒦(d) + 𝓜(m,w) = 0` unfolds into the real identity `E1`:
  `∫ F*(α) + ∫ F(m) = ∫ u₀ m₀ + ∫∫ j u_Lat - tp - ∫ ℓ` (the first display of 2050);
* with the dual inequality `dual_leq` and the Fenchel–Young inequality the chain of 2063–2072 has
  the same first and last term, so every inequality is an equality: the identity `dual_eq`
  `∫ u₀ m₀ + ∫∫ j u_Lat = tp + ∫ m α + ∫ ℓ` (the energy equality, 2073) and the vanishing of the
  coupling defect (`∫ (F*(α) + F(m) - α m) = 0`).

`energy_package` collects all of it. No clipping is used here; the clipping is only needed to turn
the vanishing defect into `α = f(m)` on the vacuum (`coupling_eq_of_ge`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

section Energy

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **The energy identity and the vanishing coupling defect** (`teo:ex_mfg`, 2045–2090). -/
theorem energy_package (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hD : DualInequalityHolds a b T f H m0 j uT q r)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N} (hmm : Measurable m)
    (hwm : Measurable w) (hadm : IsAdmissible a b T m0 j m w)
    (hfin : actionM a b T f H m0 j uT m w < ⊤)
    (hval : relaxedValue a b T f H m0 j uT q r = -(actionM a b T f H m0 j uT m w))
    (hmin : relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d : ℝ) : EReal)) :
    MemLp m (ENNReal.ofReal q) (cylMeasure a b T) ∧
    ∃ ℓ : SpaceTime N → ℝ, Integrable ℓ (cylMeasure a b T) ∧
      (fun z => perspective (LagE H z.2) (m z, toE (w z))) =ᵐ[cylMeasure a b T]
        (fun z => ((ℓ z : ℝ) : EReal)) ∧
      Integrable (fun z => couplingDefect f z.1 z.2 (d.α z) (m z)) (cylMeasure a b T) ∧
      (∫ z, couplingDefect f z.1 z.2 (d.α z) (m z) ∂(cylMeasure a b T)) = 0 ∧
      (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
          ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) =
        terminalPairing a b T m0 j uT w + (∫ z, m z * d.α z ∂(cylMeasure a b T))
          + ∫ z, ℓ z ∂(cylMeasure a b T) := by
  classical
  set μ := cylMeasure a b T with hμ
  obtain ⟨hmq, hΦI, ℓ, hℓI, hℓ⟩ := finite_action_real hp hmm hwm hadm.nonneg_m hfin
  have hq := hp.q_gt
  have hαI : Integrable (fun z => Fstar f z.1 z.2 (d.α z)) μ := Fstar_integrable hp hd.alpha_mem
  have hmα : Integrable (fun z => m z * d.α z) μ := integrable_mul_of_Lq hq hmq hd.alpha_mem
  -- the action as a real number
  have hdens : (fun z => actionDens f H z (m z) (w z)) =ᵐ[μ]
      fun z => ((Fprim f z.1 z.2 (m z) + ℓ z : ℝ) : EReal) := by
    filter_upwards [hℓ] with z hz
    unfold actionDens
    rw [hz, ← EReal.coe_add]
  set Φ : ℝ := ∫ z, Fprim f z.1 z.2 (m z) ∂μ with hΦ
  set Λ : ℝ := ∫ z, ℓ z ∂μ with hΛ
  set tp : ℝ := terminalPairing a b T m0 j uT w with htp
  have hA : actionM a b T f H m0 j uT m w = ((Φ + Λ + tp : ℝ) : EReal) := by
    unfold actionM
    rw [erealIntegral_congr_ae hdens,
      erealIntegral_coe_eq (fun z => Fprim f z.1 z.2 (m z) + ℓ z) (hΦI.add hℓI),
      integral_add hΦI hℓI, ← EReal.coe_add]
  have hK : relaxedK a b T f m0 j d = -(Φ + Λ + tp) := by
    have h : ((relaxedK a b T f m0 j d : ℝ) : EReal) = -(((Φ + Λ + tp : ℝ)) : EReal) := by
      rw [← hmin, hval, hA]
    rw [← EReal.coe_neg, EReal.coe_eq_coe_iff] at h
    exact h
  -- the dual inequality
  have hDC := DualInequalityHolds.of_admissible hp hD hd hadm hfin
  unfold DualConclusion at hDC
  rw [erealIntegral_congr_ae hℓ, erealIntegral_coe_eq _ hℓI, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hDC
  set I0 : ℝ := ∫ x, d.u0 x * m0 x ∂(boxMeasure a b) with hI0
  set J0 : ℝ := ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) with hJ0
  set B0 : ℝ := ∫ z, Fstar f z.1 z.2 (d.α z) ∂μ with hB0
  set Pm : ℝ := ∫ z, m z * d.α z ∂μ with hPm
  have hKexp : relaxedK a b T f m0 j d = B0 - I0 - J0 := rfl
  -- Fenchel-Young
  have hcyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  have hdef_int : Integrable (fun z => couplingDefect f z.1 z.2 (d.α z) (m z)) μ := by
    have h := (hαI.add hΦI).sub hmα
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, couplingDefect]
    ring
  have hdef_nn : ∀ᵐ z ∂μ, 0 ≤ couplingDefect f z.1 z.2 (d.α z) (m z) := by
    filter_upwards [hadm.nonneg_m, hcyl] with z hz hzc
    exact couplingDefect_nonneg hp (Ioo_subset_Icc_self hzc.1) hzc.2 hz _
  have hdef_eq : (∫ z, couplingDefect f z.1 z.2 (d.α z) (m z) ∂μ) = B0 + Φ - Pm := by
    have h1 : (fun z => couplingDefect f z.1 z.2 (d.α z) (m z)) =
        fun z => (Fstar f z.1 z.2 (d.α z) + Fprim f z.1 z.2 (m z)) - m z * d.α z := by
      funext z; simp only [couplingDefect]; ring
    have e1 : (∫ z, (Fstar f z.1 z.2 (d.α z) + Fprim f z.1 z.2 (m z)) - m z * d.α z ∂μ) =
        (∫ z, (Fstar f z.1 z.2 (d.α z) + Fprim f z.1 z.2 (m z)) ∂μ) - ∫ z, m z * d.α z ∂μ :=
      integral_sub (hαI.add hΦI) hmα
    have e2 : (∫ z, (Fstar f z.1 z.2 (d.α z) + Fprim f z.1 z.2 (m z)) ∂μ) = B0 + Φ :=
      integral_add hαI hΦI
    rw [h1, e1, e2]
  have hge : 0 ≤ ∫ z, couplingDefect f z.1 z.2 (d.α z) (m z) ∂μ :=
    integral_nonneg_of_ae hdef_nn
  refine ⟨hmq, ℓ, hℓI, hℓ, hdef_int, ?_, ?_⟩
  · rw [hdef_eq] at hge ⊢
    linarith
  · rw [hdef_eq] at hge
    linarith

end Energy

end GomesRicciardiChallenge
end
