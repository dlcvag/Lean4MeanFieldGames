/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LocalEnergyCore

/-!
# Uniqueness of the value function, the ordered case (packet P16, paper 2247–2275)

Record: `docs/proposals/GR-UNIQUENESS.md`. No new definition.

The first part of the proof of `uniq_var3`: two minimizers `d`, `d'` of `𝒦` with the same source
`α` and the same density-flux pair `(m,w)`, ordered `d' ≤ d` (functions, initial traces, lateral
traces), agree on `{m > 0}`.

* From `dual_eq` for both (`∫ u0 m₀ + ∫∫ j u_Lat` is the same number, `tp + ∫ m α + ∫ ℓ`), and the
  ordering with `m₀, j ≥ 0`, both the initial and the lateral differences vanish (`2262–2268`);
  in particular `J(t) - J'(t) = 0` for every `t` (the lateral integrand is nonnegative).
* Subtracting the localized energy identities `gen_dual_eq` (a.e. `t`) gives
  `∫_Ω (u - u')(t) m(t) dx = 0`; the integrand is nonnegative, so `u(t) = u'(t)` on `{m(t) > 0}`
  (`2269–2275`).

`ordered_unique` has the localized identities as hypotheses (they are `local_energy_of_slice`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Ordered

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ}
  {q r C Cd : ℝ}

/-- A nonnegative integrable function has a nonnegative integral on a smaller measure, which is
at most the integral on the larger one. -/
theorem integral_nonneg_mono_measure {α : Type*} [MeasurableSpace α] {ν ν' : Measure α}
    (hν : ν ≤ ν') {F : α → ℝ} (hF : Integrable F ν') (hF0 : 0 ≤ᵐ[ν'] F) :
    0 ≤ ∫ z, F z ∂ν ∧ (∫ z, F z ∂ν) ≤ ∫ z, F z ∂ν' :=
  ⟨integral_nonneg_of_ae ((Measure.absolutelyContinuous_of_le hν).ae_le hF0),
    integral_mono_measure hν hF0 hF⟩

/-- On a slice: `m ≥ 0`, `u ≥ u'`, and `∫ m u = ∫ m u'` give `u = u'` where `m > 0`. -/
theorem slice_eq_of_integral_eq {μ : Measure (Point (n + 1))} {m u u' : Point (n + 1) → ℝ}
    (hm : ∀ᵐ x ∂μ, 0 ≤ m x) (hu : ∀ᵐ x ∂μ, u' x ≤ u x)
    (h1 : Integrable (fun x => m x * u x) μ) (h2 : Integrable (fun x => m x * u' x) μ)
    (h : ∫ x, m x * u x ∂μ = ∫ x, m x * u' x ∂μ) :
    ∀ᵐ x ∂μ, 0 < m x → u x = u' x := by
  have hg : Integrable (fun x => m x * u x - m x * u' x) μ := h1.sub h2
  have h0 : ∫ x, (m x * u x - m x * u' x) ∂μ = 0 := by
    rw [integral_sub h1 h2, h, sub_self]
  have hnn : 0 ≤ᵐ[μ] fun x => m x * u x - m x * u' x := by
    filter_upwards [hm, hu] with x hx hx'
    simp only [Pi.zero_apply]
    nlinarith
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hg).1 h0
  filter_upwards [hz] with x hx hmx
  have : m x * (u x - u' x) = 0 := by simpa [mul_sub] using hx
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hmx.ne'
  · linarith

/-- **The ordered case of `uniq_var3`** (2247–2275). -/
theorem ordered_unique (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd)
    {d d' : RelaxedData (n + 1)}
    (hbv : IsAnisoBV a b T d.v d.g d.τ d.u0 d.uEnd d.uLat)
    (hbv' : IsAnisoBV a b T d'.v d'.g d'.τ d'.u0 d'.uEnd d'.uLat)
    {m : SpaceTime (n + 1) → ℝ} {w : SpaceTime (n + 1) → Point (n + 1)}
    (hadm : IsAdmissible a b T m0 j m w) {ℓ : SpaceTime (n + 1) → ℝ}
    (hα : d.α =ᵐ[cylMeasure a b T] d'.α)
    (hloc : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
          ∫ z, j z * d.uLat z ∂(lateralMeasure a b t) =
        (∫ x, m (t, x) * d.v (t, x) ∂(boxMeasure a b)) +
          ∫ z, (ℓ z + m z * d.α z) ∂(cylMeasure a b t))
    (hloc' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∫ x, d'.u0 x * m0 x ∂(boxMeasure a b)) +
          ∫ z, j z * d'.uLat z ∂(lateralMeasure a b t) =
        (∫ x, m (t, x) * d'.v (t, x) ∂(boxMeasure a b)) +
          ∫ z, (ℓ z + m z * d'.α z) ∂(cylMeasure a b t))
    (hE : (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
          ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) =
        terminalPairing a b T m0 j uT w + (∫ z, m z * d.α z ∂(cylMeasure a b T))
          + ∫ z, ℓ z ∂(cylMeasure a b T))
    (hE' : (∫ x, d'.u0 x * m0 x ∂(boxMeasure a b)) +
          ∫ z, j z * d'.uLat z ∂(lateralMeasure a b T) =
        terminalPairing a b T m0 j uT w + (∫ z, m z * d'.α z ∂(cylMeasure a b T))
          + ∫ z, ℓ z ∂(cylMeasure a b T))
    (h0 : ∀ᵐ x ∂(boxMeasure a b), d'.u0 x ≤ d.u0 x)
    (hL : ∀ᵐ z ∂(lateralMeasure a b T), d'.uLat z ≤ d.uLat z)
    (hv : ∀ᵐ z ∂(cylMeasure a b T), d'.v z ≤ d.v z)
    (hint : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => m (t, x) * d.v (t, x)) (boxMeasure a b) ∧
        Integrable (fun x => m (t, x) * d'.v (t, x)) (boxMeasure a b)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ᵐ x ∂(boxMeasure a b), 0 < m (t, x) → d.v (t, x) = d'.v (t, x) := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  -- the weights `m₀`, `j`
  have hm0m : AEStronglyMeasurable m0 (boxMeasure a b) :=
    hp.m0_continuous.aestronglyMeasurable (measurableSet_boxOpen a b)
  have hm0b : ∀ᵐ x ∂(boxMeasure a b), ‖m0 x‖ ≤ Cd := by
    filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with x hx
    rw [Real.norm_of_nonneg (hp.m0_nonneg x hx)]
    exact (hpos.m0_bounds x hx).2
  have hm0nn : ∀ᵐ x ∂(boxMeasure a b), 0 ≤ m0 x := by
    filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with x hx
    exact hp.m0_nonneg x hx
  have hjm : AEStronglyMeasurable j (lateralMeasure a b T) :=
    (memLp_top_lateral hp hpos).aestronglyMeasurable
  have hjb : ∀ᵐ z ∂(lateralMeasure a b T), ‖j z‖ ≤ Cd := by
    filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
    rw [Real.norm_of_nonneg (hp.j_nonneg z hz)]
    exact (hpos.j_bounds z hz).2
  have hjnn : ∀ᵐ z ∂(lateralMeasure a b T), 0 ≤ j z := by
    filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
    exact hp.j_nonneg z hz
  -- the initial difference
  have hI0 : Integrable (fun x => d.u0 x * m0 x) (boxMeasure a b) :=
    hbv.integrable_u0.mul_bdd hm0m hm0b
  have hI0' : Integrable (fun x => d'.u0 x * m0 x) (boxMeasure a b) :=
    hbv'.integrable_u0.mul_bdd hm0m hm0b
  have hdI : 0 ≤ (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) -
      ∫ x, d'.u0 x * m0 x ∂(boxMeasure a b) := by
    rw [← integral_sub hI0 hI0']
    refine integral_nonneg_of_ae ?_
    filter_upwards [h0, hm0nn] with x h1 h2
    simp only [Pi.zero_apply]
    nlinarith
  -- the lateral differences
  have hJi : ∀ s, s ≤ T → Integrable (fun z => j z * d.uLat z) (lateralMeasure a b s) ∧
      Integrable (fun z => j z * d'.uLat z) (lateralMeasure a b s) := by
    intro s hs
    have hmono := lateralMeasure_mono a b hs
    have hjs : AEStronglyMeasurable j (lateralMeasure a b s) := hjm.mono_measure hmono
    have hjbs : ∀ᵐ z ∂(lateralMeasure a b s), ‖j z‖ ≤ Cd :=
      (Measure.absolutelyContinuous_of_le hmono).ae_le hjb
    exact ⟨(hbv.integrable_uLat.mono_measure hmono).bdd_mul hjs hjbs,
      (hbv'.integrable_uLat.mono_measure hmono).bdd_mul hjs hjbs⟩
  have hdiffJ : ∀ s, s ≤ T → (∫ z, j z * d.uLat z ∂(lateralMeasure a b s)) -
      (∫ z, j z * d'.uLat z ∂(lateralMeasure a b s)) =
      ∫ z, j z * (d.uLat z - d'.uLat z) ∂(lateralMeasure a b s) := by
    intro s hs
    rw [← integral_sub (hJi s hs).1 (hJi s hs).2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [mul_sub]
  have hFnn : 0 ≤ᵐ[lateralMeasure a b T] fun z => j z * (d.uLat z - d'.uLat z) := by
    filter_upwards [hjnn, hL] with z h1 h2
    simp only [Pi.zero_apply]
    exact mul_nonneg h1 (sub_nonneg.2 h2)
  have hFi : Integrable (fun z => j z * (d.uLat z - d'.uLat z)) (lateralMeasure a b T) := by
    refine ((hJi T le_rfl).1.sub (hJi T le_rfl).2).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, mul_sub]
  have hJmono : ∀ s, s ≤ T → 0 ≤ (∫ z, j z * (d.uLat z - d'.uLat z) ∂(lateralMeasure a b s)) ∧
      (∫ z, j z * (d.uLat z - d'.uLat z) ∂(lateralMeasure a b s)) ≤
        ∫ z, j z * (d.uLat z - d'.uLat z) ∂(lateralMeasure a b T) := fun s hs =>
    integral_nonneg_mono_measure (lateralMeasure_mono a b hs) hFi hFnn
  -- the two energy identities at `T` give `Δ_I + Δ_J(T) = 0`
  have hαint : (∫ z, m z * d.α z ∂(cylMeasure a b T)) =
      ∫ z, m z * d'.α z ∂(cylMeasure a b T) :=
    integral_congr_ae (hα.mono fun z hz => by simp only [hz])
  have hsumT : ((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) -
      ∫ x, d'.u0 x * m0 x ∂(boxMeasure a b)) +
      ((∫ z, j z * d.uLat z ∂(lateralMeasure a b T)) -
        ∫ z, j z * d'.uLat z ∂(lateralMeasure a b T)) = 0 := by
    rw [hαint] at hE
    linarith
  have hJT0 := hdiffJ T le_rfl
  have hJTnn := (hJmono T le_rfl).1
  have hJTz : (∫ z, j z * (d.uLat z - d'.uLat z) ∂(lateralMeasure a b T)) = 0 := by
    rw [← hJT0] at hJTnn
    linarith
  have hIz : (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) =
      ∫ x, d'.u0 x * m0 x ∂(boxMeasure a b) := by
    rw [hJT0] at hsumT
    linarith
  -- the slices
  have hm_nn : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(boxMeasure a b), 0 ≤ m (t, x) := by
    have := hadm.nonneg_m
    rw [cylMeasure_eq_volume_prod] at this
    exact Measure.ae_ae_of_ae_prod this
  have hv_slice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ᵐ x ∂(boxMeasure a b), d'.v (t, x) ≤ d.v (t, x) := by
    have := hv
    rw [cylMeasure_eq_volume_prod] at this
    exact Measure.ae_ae_of_ae_prod this
  filter_upwards [hloc, hloc', hint, hm_nn, hv_slice,
    ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := T))] with t h1 h2 h3 h4 h5 ht
  have htT : t ≤ T := ht.2.le
  have hEt : (∫ z, (ℓ z + m z * d.α z) ∂(cylMeasure a b t)) =
      ∫ z, (ℓ z + m z * d'.α z) ∂(cylMeasure a b t) :=
    integral_congr_ae ((Measure.absolutelyContinuous_of_le (cylMeasure_mono a b htT)).ae_le
      (hα.mono fun z hz => by simp only [hz]))
  have hJt := (hJmono t htT)
  have hJtz : (∫ z, j z * (d.uLat z - d'.uLat z) ∂(lateralMeasure a b t)) = 0 :=
    le_antisymm (hJt.2.trans hJTz.le) hJt.1
  have hJt0 := hdiffJ t htT
  refine slice_eq_of_integral_eq h4 h5 h3.1 h3.2 ?_
  linarith

end Ordered

end GomesRicciardiChallenge
end
