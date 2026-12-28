/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceCompactBounds

/-!
# Compactness of the minimizing sequence (packet P9, paper 1933–1942, step E10)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition. The
only extra hypothesis is `LateralHolder` (proved by `lateralHolder`), through
`smooth_bounds_grad`.

`compact_limit`: a sequence `v_k ∈ 𝓘` with `𝓘(v_k) ≤ E` has a subsequence and a limit with the
box BV structure (`HasBoxBV`, with the traces) such that

* `v_k → v̄` in `L¹(Q_T)`;
* `∂ᵢ v_k ⇀ ∂ᵢ v̄` against every weight of `L^{r'}(Q_T)`;
* `∫ v̄(T) f ≤ ∫ u_T f` for every `C¹` function `f ≥ 0` on `Ω̄` (the terminal inequality in
  integrated form: the one-sided row of `hasBoxBV_compactness_defect` at `t = T`, from the lower
  bound `τ_k ≥ -(C + α_k)` of the time measures; no equality `v̄(T) = u_T` is used).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open AnalysisBase.BoundedVariation

namespace GomesRicciardiChallenge

section Compact

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C Cd : ℝ}

/-- **Compactness** (E10): the minimizing sequence has a subsequence converging to a BV limit. -/
theorem compact_limit (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hLH : LateralHolder a b T H uT q) (E : ℝ)
    {v : ℕ → C1Cyl a b T} (hv : ∀ k, v k ∈ termSet a b T uT)
    (hE : ∀ k, primalI f H m0 j (v k) ≤ E) :
    ∃ (φ : ℕ → ℕ) (vb : SpaceTime (n + 1) → ℝ) (g : SpaceTime (n + 1) → Point (n + 1))
      (τ : SignedMeasure (SpaceTime (n + 1))) (v0 vEnd : Point (n + 1) → ℝ)
      (vLat : SpaceTime (n + 1) → ℝ),
      StrictMono φ ∧ HasBoxBV a b T vb g τ v0 vEnd vLat ∧
      Tendsto (fun m => ∫ z, |(v (φ m)).val z - vb z| ∂(cylMeasure a b T)) atTop (𝓝 0) ∧
      (∀ (i : Fin (n + 1)) (w : SpaceTime (n + 1) → ℝ),
        MemLp w (ENNReal.conjExponent (ENNReal.ofReal r)) (cylMeasure a b T) →
        Tendsto (fun m => ∫ z, (v (φ m)).grad z i * w z ∂(cylMeasure a b T)) atTop
          (𝓝 (∫ z, g z i * w z ∂(cylMeasure a b T)))) ∧
      (∀ f' : Point (n + 1) → ℝ, ContDiff ℝ 1 f' → (∀ y ∈ Icc a b, 0 ≤ f' y) →
        (∫ x, vEnd x * f' x ∂(boxMeasure a b)) ≤ ∫ x, uT x * f' x ∂(boxMeasure a b)) := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  have hr := hp.r_gt
  obtain ⟨K, hK⟩ := smooth_bounds_grad hp hpos hLH E
  obtain ⟨K1, hK1⟩ := smooth_bounds hp hpos hLH E
  have hKv : ∀ k, (∫ z, vnorm ((v k).grad z) ^ r ∂(cylMeasure a b T)) ≤ K ∧
      (∫ z, |(v k).dt z| ∂(cylMeasure a b T)) ≤ K ∧
      (∫ z, |(v k).val z| ∂(cylMeasure a b T)) ≤ K := fun k => hK (v k) (hv k) (hE k)
  set p : ENNReal := ENNReal.ofReal r with hpdef
  have hp1 : 1 < p := by
    rw [hpdef]; exact (ENNReal.one_lt_ofReal).2 hr
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hBV : ∀ k, HasBoxBV a b T (v k).val (v k).grad
      ((cylMeasure a b T).withDensityᵥ (v k).dt) (fun x => (v k).val (0, x))
      (fun x => (v k).val (T, x)) (v k).val := fun k =>
    ((v k).isAnisoBV hab hT).toHasBoxBV
  have hdtI : ∀ k, Integrable (v k).dt (cylMeasure a b T) := fun k =>
    boxBV_integrable_cylinder_of_continuousOn a b T (v k).continuousOn_dt_Icc
  obtain ⟨k, vb, g, τ, v0, vEnd, vLat, σ, hk, hbv, hL1, hgw, -, -, -, -, -, -, -, hnegT, -⟩ :=
    hasBoxBV_compactness_defect (p := p) hp1 ENNReal.ofReal_ne_top hab hT
      (u := fun k => (v k).val) (g := fun k => (v k).grad)
      (τ := fun k => (cylMeasure a b T).withDensityᵥ (v k).dt)
      (u0 := fun k x => (v k).val (0, x)) (uEnd := fun k x => (v k).val (T, x))
      (uLat := fun k => (v k).val) hBV (M := K + K)
      (fun k => by
        rw [variation_toReal_withDensityᵥ (hdtI k)]
        exact add_le_add (hKv k).2.2 (hKv k).2.1)
      (fun k => memLp_grad_toLp (v k) r) (Mg := K ^ r⁻¹)
      (fun k => eLpNorm_grad_toLp_le hr (v k) (hKv k).1)
  refine ⟨k, vb, g, τ, v0, vEnd, vLat, hk, hbv, hL1, hgw, ?_⟩
  intro f' hf' hf'0
  -- the lower bound of the time measures near `t = T`
  have hneg : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∀ A : Set (SpaceTime (n + 1)),
      MeasurableSet A → A ⊆ Ioi (T - δ) ×ˢ (univ : Set (Point (n + 1))) →
      -ε ≤ ((cylMeasure a b T).withDensityᵥ (v i).dt) A := by
    intro ε hε
    have hK10 : 0 ≤ max K1 0 := le_max_right _ _
    obtain ⟨δ, hδ, hδA⟩ := tau_lower_bound hp hK10 hε
    refine ⟨δ, hδ, fun i A hA hAsub => hδA (v i) (clipSrc f H (v i)) (clipSrc_memLp hp (v i))
      ?_ (fun z _ => le_clipSrc (v i) z) A hA hAsub⟩
    exact ((hK1 (v i) (hv i) (hE i)).1).trans (le_max_left _ _)
  have hlim : Tendsto (fun m => ∫ x, (v (k m)).val (T, x) * f' x ∂(boxMeasure a b)) atTop
      (𝓝 (∫ x, uT x * f' x ∂(boxMeasure a b))) := by
    have : ∀ m, ∫ x, (v (k m)).val (T, x) * f' x ∂(boxMeasure a b) =
        ∫ x, uT x * f' x ∂(boxMeasure a b) := fun m => by
      refine integral_congr_ae ?_
      filter_upwards [ae_boxOpen a b] with x hx
      rw [hv (k m) x (boxOpen_subset a b hx)]
    simp only [this]
    exact tendsto_const_nhds
  exact hnegT hneg f' hf' hf'0 _ hlim

end Compact

end GomesRicciardiChallenge
end
