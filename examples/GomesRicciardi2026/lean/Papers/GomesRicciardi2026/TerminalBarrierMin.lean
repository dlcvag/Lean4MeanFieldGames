/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.TerminalBarrier

/-!
# A relaxed minimizer attains the terminal datum, by a barrier

Cardaliaguet, *Weak solutions for first order mean field games with
local coupling*, Proposition 3.4, inequality (25), adapted.

`exists_relaxed_minimizer_terminal_eq`: the relaxed problem `𝒦` has a minimizer `d` with
`d.uEnd = u_T` almost everywhere. Route: a minimizer with source `α ≥ f(·,·,0) ≥ -C`
(`exists_clipped_minimizer`); the barrier `ψ = u_T(x) - K (T - t)` with `K = B + C`
(`exists_barrier`), whose datum with source `α` is in `𝒦` (`withAlpha_admissible`); the maximum
of the two data with the common source `α` (`exists_max_datum_paper`, the general two-datum
form of the paper); minimality of the maximum (`max_datum_minimal`, with `lateralTraceOrder`);
and the terminal trace of the maximum is the maximum of the traces (uniqueness of traces), which
is `u_T` since `d.uEnd ≤ u_T`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open AnalysisBase.BoundedVariation

namespace GomesRicciardiChallenge

section Main

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C Cd : ℝ}

/-- **A relaxed minimizer attains the terminal datum**, box of dimension `n + 1`. -/
theorem exists_relaxed_minimizer_terminal_eq_succ
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
    (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r) :
    ∃ d : RelaxedData (n + 1), d.IsAdmissible a b T H uT q r ∧
      relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d : ℝ) : EReal) ∧
      ∀ᵐ x ∂(boxMeasure a b), d.uEnd x = uT x := by
  classical
  set μ := cylMeasure a b T with hμ
  have hT := hp.time_pos
  have hq := hp.q_gt
  have hab := hp.box_nondeg
  have huT : Integrable uT (boxMeasure a b) := by
    have h1 : IntegrableOn uT (boxClosed a b) volume :=
      (hp.uT_c1.continuousOn).integrableOn_compact (isCompact_boxClosed a b)
    exact h1.mono_set (boxOpen_subset a b)
  -- the clipped minimizer
  obtain ⟨d, hd, hmin, hge⟩ := exists_clipped_minimizer hp hpos hHe hHold
  -- the barrier
  obtain ⟨ψ, hψt, hψ⟩ := exists_barrier hp C
  have hψa := C1Cyl.relaxedAdmissible hp ψ hψt
  have hHψ : Integrable (fun z => H z.2 ((relaxedDataOfC1 H ψ).g z)) μ :=
    H_integrable hp hψa.grad_mem
  have hdtψ : Integrable ψ.dt μ :=
    boxBV_integrable_cylinder_of_continuousOn a b T ψ.continuousOn_dt_Icc
  have hge' : ∀ᵐ z ∂μ, -(timeDerivAC (relaxedDataOfC1 H ψ).τ z) +
      H z.2 ((relaxedDataOfC1 H ψ).g z) ≤ d.α z := by
    filter_upwards [timeDerivAC_withDensityᵥ (a := a) (b := b) (T := T) hdtψ, hge,
      ae_restrict_mem (measurableSet_cylinder a b T)] with z h1 h2 hz
    have h3 := f_zero_ge hp (Ioo_subset_Icc_self hz.1) hz.2
    have h4 := hψ z hz
    change -(timeDerivAC ((cylMeasure a b T).withDensityᵥ ψ.dt) z) + H z.2 (ψ.grad z) ≤ d.α z
    rw [h1]
    linarith
  set ψd : RelaxedData (n + 1) := (relaxedDataOfC1 H ψ).withAlpha d.α with hψd
  have hψdA : ψd.IsAdmissible a b T H uT q r :=
    withAlpha_admissible hT hq hψa hHψ hd.alpha_mem hge' huT
  -- the maximum
  obtain ⟨dz, hdz, hαz, hvz, h0z⟩ :=
    exists_max_datum_paper hp hHe hHold hd hψdA (Filter.EventuallyEq.refl _ _)
  have hmin' : relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j dz : ℝ) : EReal) :=
    max_datum_minimal hp hpos (lateralTraceOrder hp.dim_pos hab) hd hdz hαz
      (fun z => by rw [hvz z]; exact le_max_left _ _)
      (fun x => by rw [h0z x]; exact le_max_left _ _) hmin
  refine ⟨dz, hdz, hmin', ?_⟩
  -- the terminal trace
  obtain ⟨τm, uLm, hB⟩ := HasBoxBV.exists_max hab hT hd.bv.toHasBoxBV hψdA.bv.toHasBoxBV
  have hdzv : dz.v = fun z => max (d.v z) (ψd.v z) := funext hvz
  have h' : IsAnisoBV a b T (fun z => max (d.v z) (ψd.v z)) dz.g dz.τ dz.u0 dz.uEnd dz.uLat := by
    rw [← hdzv]; exact hdz.bv
  have htr := h'.terminalTrace_unique hT (isAnisoBV_iff_hasBoxBV.2 hB)
  filter_upwards [htr, hd.terminal, ae_boxOpen a b] with x h1 h2 hx
  have hψx : ψd.uEnd x = uT x := hψt x (boxOpen_subset a b hx)
  rw [h1]
  change max (d.uEnd x) (ψd.uEnd x) = uT x
  rw [hψx]
  exact max_eq_right h2

end Main

/-- **The relaxed problem has a minimizer whose terminal trace equals `u_T`** (barrier argument of
Cardaliaguet, Prop. 3.4, (25)). The minimality is stated as in `exists_relaxed_minimizer`, so the
datum can replace the arbitrary minimizer of `exists_weak_solution_of_minimizer`. -/
theorem exists_relaxed_minimizer_terminal_eq {N : ℕ} {a b : Point N} {T : ℝ}
    {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ}
    {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
    (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r) :
    ∃ d : RelaxedData N, d.IsAdmissible a b T H uT q r ∧
      relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d : ℝ) : EReal) ∧
      ∀ᵐ x ∂(boxMeasure a b), d.uEnd x = uT x := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hp.dim_pos; omega⟩
  exact exists_relaxed_minimizer_terminal_eq_succ hp hpos hHe hHold

end GomesRicciardiChallenge
end
