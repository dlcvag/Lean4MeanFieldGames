/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.UniquenessMaxData
import Papers.GomesRicciardi2026.UniquenessMajorant
import Papers.GomesRicciardi2026.UniquenessOrdered
import Papers.GomesRicciardi2026.LocalEnergy

/-!
# Uniqueness of the value function on `{m > 0}`: two minimizers (packet P16, `uniq_var3`)

Record: `docs/proposals/GR-UNIQUENESS.md`.

`minimizers_agree` is `uniq_var3` in the form the main theorem needs: two minimizers `d₁`, `d₂` of
`𝒦` **with the same source** `α` (a.e.) agree a.e. on `{m > 0}`, `(m,w)` the minimizer of `𝓜`
(2247–2325). Steps, in the paper's order: the maximum `z = max(u,v)` is admissible with the
same source (`exists_max_datum_paper`, `gap:maximum`), and minimal because its traces are `≥`
those of `u` (`LateralTraceOrder` for the lateral part, the maximum of the initial traces for
the initial part); the localized energy identity (`local_energy`) for `u`, `v`, `z`; the
ordered case (`ordered_unique`) for `(z,u)` and `(z,v)`.

* `slice_to_cyl`: "a.e. `t`, a.e. `x`" to "a.e. in `Q_T`" for a statement about functions that are
  measurable up to null sets.
* `local_energy_ell`: `local_energy` for any representative `ℓ` of the Lagrangian cost.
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
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ}
  {q r C Cd : ℝ}

/-- From "a.e. `t`, a.e. `x`" to "a.e. in the cylinder". -/
theorem slice_to_cyl {m u u' : SpaceTime (n + 1) → ℝ} (hm : Measurable m)
    (hu : AEStronglyMeasurable u (cylMeasure a b T))
    (hu' : AEStronglyMeasurable u' (cylMeasure a b T))
    (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ᵐ x ∂(boxMeasure a b), 0 < m (t, x) → u (t, x) = u' (t, x)) :
    ∀ᵐ z ∂(cylMeasure a b T), 0 < m z → u z = u' z := by
  obtain ⟨ū, hūm, hue⟩ : ∃ ū : SpaceTime (n + 1) → ℝ, Measurable ū ∧
      u =ᵐ[cylMeasure a b T] ū := ⟨hu.mk u, hu.stronglyMeasurable_mk.measurable, hu.ae_eq_mk⟩
  obtain ⟨ū', hū'm, hue'⟩ : ∃ ū' : SpaceTime (n + 1) → ℝ, Measurable ū' ∧
      u' =ᵐ[cylMeasure a b T] ū' :=
    ⟨hu'.mk u', hu'.stronglyMeasurable_mk.measurable, hu'.ae_eq_mk⟩
  have hs1 := ae_slice_congr (a := a) (b := b) (T := T) hue
  have hs2 := ae_slice_congr (a := a) (b := b) (T := T) hue'
  have hmeas : MeasurableSet {z : SpaceTime (n + 1) | ¬(0 < m z ∧ ū z ≠ ū' z)} :=
    (((measurableSet_lt measurable_const hm).inter
      (measurableSet_eq_fun hūm hū'm).compl)).compl
  have hP : ∀ᵐ z ∂(cylMeasure a b T), ¬(0 < m z ∧ ū z ≠ ū' z) := by
    rw [cylMeasure_eq_volume_prod, Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards [h, hs1, hs2] with t ht h1 h2
    filter_upwards [ht, h1, h2] with x hx e1 e2 ⟨hpos, hne⟩
    exact hne (by rw [← e1, ← e2]; exact hx hpos)
  filter_upwards [hP, hue, hue'] with z hz e1 e2 hpos
  by_contra hne
  exact hz ⟨hpos, fun h' => hne (by rw [e1, e2]; exact h')⟩

/-- **`local_energy` for a given representative `ℓ` of the Lagrangian cost.** -/
theorem local_energy_ell (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (hBH : BoundaryHolder a b T H uT q r)
    (hp4 : HypothesisUniqueness (n + 1) q r)
    {d : RelaxedData (n + 1)} (hd : d.IsAdmissible a b T H uT q r)
    {m : SpaceTime (n + 1) → ℝ} {w : SpaceTime (n + 1) → Point (n + 1)} (hmm : Measurable m)
    (hwm : Measurable w) (hadm : IsAdmissible a b T m0 j m w)
    (hfin : actionM a b T f H m0 j uT m w < ⊤)
    (hval : relaxedValue a b T f H m0 j uT q r = -(actionM a b T f H m0 j uT m w))
    (hmin : relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d : ℝ) : EReal))
    {ℓ' : SpaceTime (n + 1) → ℝ}
    (hℓ' : (fun z => perspective (LagE H z.2) (m z, toE (w z))) =ᵐ[cylMeasure a b T]
      fun z => ((ℓ' z : ℝ) : EReal)) :
    Integrable ℓ' (cylMeasure a b T) ∧
      ((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
          ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) =
        terminalPairing a b T m0 j uT w + (∫ z, m z * d.α z ∂(cylMeasure a b T))
          + ∫ z, ℓ' z ∂(cylMeasure a b T)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        Integrable (fun x => m (t, x) * d.v (t, x)) (boxMeasure a b)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
            ∫ z, j z * d.uLat z ∂(lateralMeasure a b t) =
          (∫ x, m (t, x) * d.v (t, x) ∂(boxMeasure a b)) +
            ∫ z, (ℓ' z + m z * d.α z) ∂(cylMeasure a b t) := by
  obtain ⟨ℓ, hℓI, hℓ, hE, hint, hloc⟩ := local_energy hp hpos hHe hHold hBH hp4 hd hmm hwm hadm
    hfin hval hmin
  have hee : ℓ =ᵐ[cylMeasure a b T] ℓ' := by
    filter_upwards [hℓ, hℓ'] with z h1 h2
    exact EReal.coe_eq_coe_iff.1 (h1.symm.trans h2)
  refine ⟨hℓI.congr hee, ?_, hint, ?_⟩
  · rw [hE, integral_congr_ae hee]
  · filter_upwards [hloc, ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := T))]
      with t ht htm
    rw [ht]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(Measure.absolutelyContinuous_of_le
      (cylMeasure_mono a b htm.2.le)).ae_le hee] with z hz
    simp only [hz]

/-- **The maximum is a minimizer** (2300–2310): with `LateralTraceOrder`, the maximum of two
admissible data with the same source, one of them a minimizer, is a minimizer. -/
theorem max_datum_minimal (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hLTO : LateralTraceOrder (n + 1) a b T)
    {d₁ dz : RelaxedData (n + 1)} (hd₁ : d₁.IsAdmissible a b T H uT q r)
    (hdz : dz.IsAdmissible a b T H uT q r) (hαz : dz.α = d₁.α)
    (hvz : ∀ z, d₁.v z ≤ dz.v z) (h0z : ∀ x, d₁.u0 x ≤ dz.u0 x)
    (hmin : relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d₁ : ℝ) : EReal)) :
    relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j dz : ℝ) : EReal) := by
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  have hle : relaxedK a b T f m0 j dz ≤ relaxedK a b T f m0 j d₁ := by
    -- the initial term
    have hm0m : AEStronglyMeasurable m0 (boxMeasure a b) :=
      hp.m0_continuous.aestronglyMeasurable (measurableSet_boxOpen a b)
    have hm0b : ∀ᵐ x ∂(boxMeasure a b), ‖m0 x‖ ≤ Cd := by
      filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with x hx
      rw [Real.norm_of_nonneg (hp.m0_nonneg x hx)]
      exact (hpos.m0_bounds x hx).2
    have hm0nn : ∀ᵐ x ∂(boxMeasure a b), 0 ≤ m0 x := by
      filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with x hx
      exact hp.m0_nonneg x hx
    have hI1 : Integrable (fun x => d₁.u0 x * m0 x) (boxMeasure a b) :=
      hd₁.bv.integrable_u0.mul_bdd hm0m hm0b
    have hIz : Integrable (fun x => dz.u0 x * m0 x) (boxMeasure a b) :=
      hdz.bv.integrable_u0.mul_bdd hm0m hm0b
    have hI : (∫ x, d₁.u0 x * m0 x ∂(boxMeasure a b)) ≤ ∫ x, dz.u0 x * m0 x ∂(boxMeasure a b) := by
      refine integral_mono_ae hI1 hIz ?_
      filter_upwards [hm0nn] with x hx
      exact mul_le_mul_of_nonneg_right (h0z x) hx
    -- the lateral term
    have hjm : AEStronglyMeasurable j (lateralMeasure a b T) :=
      (memLp_top_lateral hp hpos).aestronglyMeasurable
    have hjb : ∀ᵐ z ∂(lateralMeasure a b T), ‖j z‖ ≤ Cd := by
      filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
      rw [Real.norm_of_nonneg (hp.j_nonneg z hz)]
      exact (hpos.j_bounds z hz).2
    have hjnn : ∀ᵐ z ∂(lateralMeasure a b T), 0 ≤ j z := by
      filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
      exact hp.j_nonneg z hz
    have hdiff : IsAnisoBV a b T (fun z => dz.v z - d₁.v z) (fun z i => dz.g z i - d₁.g z i)
        (dz.τ - d₁.τ) (fun x => dz.u0 x - d₁.u0 x) (fun x => dz.uEnd x - d₁.uEnd x)
        (fun z => dz.uLat z - d₁.uLat z) :=
      isAnisoBV_iff_hasBoxBV.2 (HasBoxBV.sub (fun i => (hab i).le) hdz.bv.toHasBoxBV
        hd₁.bv.toHasBoxBV)
    have hLnn : ∀ᵐ z ∂(lateralMeasure a b T), 0 ≤ dz.uLat z - d₁.uLat z :=
      hLTO hdiff (Eventually.of_forall fun z => sub_nonneg.2 (hvz z))
    have hJ1 : Integrable (fun z => j z * d₁.uLat z) (lateralMeasure a b T) :=
      hd₁.bv.integrable_uLat.bdd_mul hjm hjb
    have hJz : Integrable (fun z => j z * dz.uLat z) (lateralMeasure a b T) :=
      hdz.bv.integrable_uLat.bdd_mul hjm hjb
    have hJ : (∫ z, j z * d₁.uLat z ∂(lateralMeasure a b T)) ≤
        ∫ z, j z * dz.uLat z ∂(lateralMeasure a b T) := by
      refine integral_mono_ae hJ1 hJz ?_
      filter_upwards [hjnn, hLnn] with z h1 h2
      exact mul_le_mul_of_nonneg_left (by linarith) h1
    unfold relaxedK
    rw [hαz]
    linarith
  have h1 := relaxedValue_le (f := f) (m0 := m0) (j := j) hdz
  refine le_antisymm h1 ?_
  rw [hmin]
  exact_mod_cast hle

/-- **`uniq_var3` for two minimizers with the same source** (2247–2325): see the file header.
The hypothesis `hLTO` is `LateralTraceOrder`, proved by `lateralTraceOrder`. -/
theorem minimizers_agree (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (hBH : BoundaryHolder a b T H uT q r)
    (hp4 : HypothesisUniqueness (n + 1) q r) (hLTO : LateralTraceOrder (n + 1) a b T)
    {d₁ d₂ : RelaxedData (n + 1)} (hd₁ : d₁.IsAdmissible a b T H uT q r)
    (hd₂ : d₂.IsAdmissible a b T H uT q r) (hα : d₁.α =ᵐ[cylMeasure a b T] d₂.α)
    {m : SpaceTime (n + 1) → ℝ} {w : SpaceTime (n + 1) → Point (n + 1)} (hmm : Measurable m)
    (hwm : Measurable w) (hadm : IsAdmissible a b T m0 j m w)
    (hfin : actionM a b T f H m0 j uT m w < ⊤)
    (hval : relaxedValue a b T f H m0 j uT q r = -(actionM a b T f H m0 j uT m w))
    (hmin₁ : relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d₁ : ℝ) : EReal))
    (hmin₂ : relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d₂ : ℝ) : EReal)) :
    ∀ᵐ z ∂(cylMeasure a b T), 0 < m z → d₁.v z = d₂.v z := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  -- the maximum
  obtain ⟨dz, hdz, hαz, hvz, h0z⟩ := exists_max_datum_paper hp hHe hHold hd₁ hd₂ hα
  have hv1z : ∀ z, d₁.v z ≤ dz.v z := fun z => by rw [hvz]; exact le_max_left _ _
  have hv2z : ∀ z, d₂.v z ≤ dz.v z := fun z => by rw [hvz]; exact le_max_right _ _
  have h01z : ∀ x, d₁.u0 x ≤ dz.u0 x := fun x => by rw [h0z]; exact le_max_left _ _
  have h02z : ∀ x, d₂.u0 x ≤ dz.u0 x := fun x => by rw [h0z]; exact le_max_right _ _
  have hminz := max_datum_minimal hp hpos hLTO hd₁ hdz hαz hv1z h01z hmin₁
  have hα2z : d₂.α =ᵐ[cylMeasure a b T] dz.α := by rw [hαz]; exact hα.symm
  -- the common representative of the Lagrangian cost
  obtain ⟨ℓ, hℓI, hℓ, -⟩ := local_energy hp hpos hHe hHold hBH hp4 hd₁ hmm hwm hadm hfin hval hmin₁
  obtain ⟨-, hE₁, hint₁, hloc₁⟩ := local_energy_ell hp hpos hHe hHold hBH hp4 hd₁ hmm hwm hadm
    hfin hval hmin₁ hℓ
  obtain ⟨-, hE₂, hint₂, hloc₂⟩ := local_energy_ell hp hpos hHe hHold hBH hp4 hd₂ hmm hwm hadm
    hfin hval hmin₂ hℓ
  obtain ⟨-, hEz, hintz, hlocz⟩ := local_energy_ell hp hpos hHe hHold hBH hp4 hdz hmm hwm hadm
    hfin hval hminz hℓ
  -- the lateral order of the traces
  have hLord : ∀ {e : RelaxedData (n + 1)}, e.IsAdmissible a b T H uT q r →
      (∀ z, e.v z ≤ dz.v z) → ∀ᵐ z ∂(lateralMeasure a b T), e.uLat z ≤ dz.uLat z := by
    intro e he hev
    have hdiff : IsAnisoBV a b T (fun z => dz.v z - e.v z) (fun z i => dz.g z i - e.g z i)
        (dz.τ - e.τ) (fun x => dz.u0 x - e.u0 x) (fun x => dz.uEnd x - e.uEnd x)
        (fun z => dz.uLat z - e.uLat z) :=
      isAnisoBV_iff_hasBoxBV.2 (HasBoxBV.sub (fun i => (hab i).le) hdz.bv.toHasBoxBV
        he.bv.toHasBoxBV)
    filter_upwards [hLTO hdiff (Eventually.of_forall fun z => sub_nonneg.2 (hev z))] with z hz
    linarith
  have hord₁ := ordered_unique hp hpos hdz.bv hd₁.bv hadm (ℓ := ℓ)
    (Eventually.of_forall fun z => by rw [hαz])
    hlocz hloc₁ hEz hE₁ (Eventually.of_forall h01z) (hLord hd₁ hv1z) (Eventually.of_forall hv1z)
    (by filter_upwards [hintz, hint₁] with t h1 h2 using ⟨h1, h2⟩)
  have hord₂ := ordered_unique hp hpos hdz.bv hd₂.bv hadm (ℓ := ℓ) hα2z.symm
    hlocz hloc₂ hEz hE₂ (Eventually.of_forall h02z) (hLord hd₂ hv2z) (Eventually.of_forall hv2z)
    (by filter_upwards [hintz, hint₂] with t h1 h2 using ⟨h1, h2⟩)
  have hslice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ᵐ x ∂(boxMeasure a b), 0 < m (t, x) → d₁.v (t, x) = d₂.v (t, x) := by
    filter_upwards [hord₁, hord₂] with t h1 h2
    filter_upwards [h1, h2] with x e1 e2 hpos
    rw [← e1 hpos, ← e2 hpos]
  exact slice_to_cyl hmm hd₁.bv.integrable_u.aestronglyMeasurable
    hd₂.bv.integrable_u.aestronglyMeasurable hslice

end Main

end GomesRicciardiChallenge
end
