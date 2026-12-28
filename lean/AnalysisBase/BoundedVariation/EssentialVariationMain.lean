/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.EssentialVariationUpper

/-!
# Evans–Gariepy Theorem 5.21: the variation of an interval is the essential variation

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015), Theorem 5.21
(p. 245). Statements are in `docs/proposals/EG-FINE-PROPERTIES-1.md`.

## Main results

* `AnalysisBase.BoundedVariation.testVariation_eq_essVariation`: for a function integrable on a
  bounded interval `(a, b)`, `‖Df‖(a, b) = ess V_a^b f`.
* `AnalysisBase.BoundedVariation.essVariation_congr_ae`: the essential variation does not change
  when `f` is changed on a null set.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- **Theorem 5.21** (Evans–Gariepy, p. 245) for a bounded interval: for `f` integrable on
`(a, b)`, the variation measure of the interval equals the essential variation. -/
theorem testVariation_eq_essVariation {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntegrableOn f (Ioo a b) volume) : testVariation f a b = essVariation f a b :=
  le_antisymm (testVariation_le_essVariation hf) (essVariation_le_testVariation hab hf)

/-- The variation of an interval depends only on the almost-everywhere class of `f`. -/
theorem testVariation_congr_ae {f f' : ℝ → ℝ} {a b : ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] f') : testVariation f a b = testVariation f' a b := by
  unfold testVariation
  refine iSup_congr fun φ => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- **Corollary of Theorem 5.21**: the essential variation of `f` on `(a, b)` does not change if
`f` is modified on a null set. -/
theorem essVariation_congr_ae {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntegrableOn f (Ioo a b) volume) (h : f =ᵐ[volume.restrict (Ioo a b)] f') :
    essVariation f a b = essVariation f' a b := by
  have hf' : IntegrableOn f' (Ioo a b) volume := hf.congr_fun_ae h
  rw [← testVariation_eq_essVariation hab hf, ← testVariation_eq_essVariation hab hf',
    testVariation_congr_ae h]

/-! ### Intervals with endpoints in `[-∞, ∞]` -/

/-- The open interval `(a, b) ⊆ ℝ` with endpoints `-∞ ≤ a`, `b ≤ ∞` in the extended reals. -/
def ioo (a b : EReal) : Set ℝ := {t | a < (t : EReal) ∧ (t : EReal) < b}

/-- For real endpoints `ioo` is the usual open interval. -/
theorem ioo_coe (a b : ℝ) : ioo a b = Ioo a b := by
  ext t
  simp [ioo, EReal.coe_lt_coe_iff]

/-- The interval `ioo a b` is open. -/
theorem isOpen_ioo (a b : EReal) : IsOpen (ioo a b) := by
  have : ioo a b = {t : ℝ | a < (t : EReal)} ∩ {t : ℝ | (t : EReal) < b} := rfl
  rw [this]
  exact (isOpen_lt continuous_const continuous_coe_real_ereal).inter
    (isOpen_lt continuous_coe_real_ereal continuous_const)

/-- **Essential variation** of `f` on `(a, b)` for `-∞ ≤ a < b ≤ ∞`: Evans–Gariepy,
Definition 5.11 (p. 245), with endpoints in the extended reals. -/
def essVariationE (f : ℝ → ℝ) (a b : EReal) : ℝ≥0∞ :=
  eVariationOn f (ioo a b ∩ {t | ApproxContinuousAtReal f t})

/-- **The variation `‖Df‖(a, b)`** for `-∞ ≤ a < b ≤ ∞` (Evans–Gariepy, Section 5.1). -/
def testVariationE (f : ℝ → ℝ) (a b : EReal) : ℝ≥0∞ :=
  ⨆ φ : {φ : ℝ → ℝ // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ioo a b ∧
      ∀ x, |φ x| ≤ 1}, ENNReal.ofReal (∫ x in ioo a b, f x * deriv φ.1 x)

/-- For real endpoints the extended-real essential variation is the real one. -/
theorem essVariationE_coe (f : ℝ → ℝ) (a b : ℝ) : essVariationE f a b = essVariation f a b := by
  simp only [essVariationE, essVariation, ioo_coe]

/-- For real endpoints the extended-real test-function variation is the real one. -/
theorem testVariationE_coe (f : ℝ → ℝ) (a b : ℝ) : testVariationE f a b = testVariation f a b := by
  have e := ioo_coe a b
  apply le_antisymm
  · refine iSup_le fun ⟨φ, h1, h2, h3, h4⟩ => le_iSup_of_le ⟨φ, h1, h2, by rwa [e] at h3, h4⟩ ?_
    exact le_of_eq (congrArg ENNReal.ofReal
      (congrArg (fun s => ∫ x in s, f x * deriv φ x) e))
  · refine iSup_le fun ⟨φ, h1, h2, h3, h4⟩ => le_iSup_of_le ⟨φ, h1, h2, by rwa [e], h4⟩ ?_
    exact le_of_eq (congrArg ENNReal.ofReal
      (congrArg (fun s => ∫ x in s, f x * deriv φ x) e.symm))

/-- The real pairs `(p, q)` with `a < p < q < b`: the bounded subintervals exhausting `(a, b)`. -/
abbrev SubInt (a b : EReal) : Type := {p : ℝ × ℝ // a < (p.1 : EReal) ∧ p.1 < p.2 ∧
  (p.2 : EReal) < b}

theorem Ioo_subset_ioo {a b : EReal} (p : SubInt a b) : Ioo p.1.1 p.1.2 ⊆ ioo a b := by
  intro x hx
  exact ⟨lt_trans p.2.1 (EReal.coe_lt_coe_iff.2 hx.1), lt_trans (EReal.coe_lt_coe_iff.2 hx.2)
    p.2.2.2⟩

theorem integral_set_eq_of_tsupport {f φ : ℝ → ℝ} {s t : Set ℝ} (ht : MeasurableSet t)
    (hts : s ⊆ t) (hs : tsupport φ ⊆ s) :
    ∫ x in t, f x * deriv φ x = ∫ x in s, f x * deriv φ x := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ht hts fun x hx => ?_
  have : x ∉ tsupport φ := fun h => hx.2 (hs h)
  have h2 : deriv φ x = 0 := by
    by_contra hne
    exact this (support_deriv_subset hne)
  rw [h2, mul_zero]

theorem testVariationE_eq_iSup (f : ℝ → ℝ) (a b : EReal) :
    testVariationE f a b = ⨆ p : SubInt a b, testVariation f p.1.1 p.1.2 := by
  apply le_antisymm
  · refine iSup_le fun ⟨φ, hφ, hc, hs, hb⟩ => ?_
    by_cases hK : (tsupport φ).Nonempty
    · have hKc : IsCompact (tsupport φ) := hc
      obtain ⟨c, hcK, hcmin⟩ := hKc.exists_isMinOn hK continuous_id.continuousOn
      obtain ⟨d, hdK, hdmax⟩ := hKc.exists_isMaxOn hK continuous_id.continuousOn
      obtain ⟨p1, hp1a, hp1c⟩ := EReal.lt_iff_exists_real_btwn.1 (hs hcK).1
      obtain ⟨p2, hp2d, hp2b⟩ := EReal.lt_iff_exists_real_btwn.1 (hs hdK).2
      have hp1 : p1 < c := EReal.coe_lt_coe_iff.1 hp1c
      have hp2 : d < p2 := EReal.coe_lt_coe_iff.1 hp2d
      have hcd : c ≤ d := hdmax hcK
      let p : SubInt a b := ⟨(p1, p2), hp1a, by simp only; linarith, hp2b⟩
      refine le_iSup_of_le p ?_
      have hsub : tsupport φ ⊆ Ioo p1 p2 := fun x hx =>
        ⟨lt_of_lt_of_le hp1 (hcmin hx), lt_of_le_of_lt (hdmax hx) hp2⟩
      refine le_iSup_of_le ⟨φ, hφ, hc, hsub, hb⟩ ?_
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      exact integral_set_eq_of_tsupport (isOpen_ioo a b).measurableSet (Ioo_subset_ioo p) hsub
    · have h0 : tsupport φ = ∅ := Set.not_nonempty_iff_eq_empty.1 hK
      have : φ = 0 := tsupport_eq_empty_iff.1 h0
      subst this
      simp
  · refine iSup_le fun p => iSup_le fun ⟨φ, hφ, hc, hs, hb⟩ => ?_
    refine le_iSup_of_le ⟨φ, hφ, hc, hs.trans (Ioo_subset_ioo p), hb⟩ ?_
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    exact (integral_set_eq_of_tsupport (isOpen_ioo a b).measurableSet (Ioo_subset_ioo p) hs).symm

theorem essVariationE_eq_iSup (f : ℝ → ℝ) (a b : EReal) :
    essVariationE f a b = ⨆ p : SubInt a b, essVariation f p.1.1 p.1.2 := by
  apply le_antisymm
  · unfold essVariationE eVariationOn
    refine iSup_le fun ⟨n, u, hu, hmem⟩ => ?_
    obtain ⟨p1, hp1a, hp1c⟩ := EReal.lt_iff_exists_real_btwn.1 (hmem 0).1.1
    obtain ⟨p2, hp2d, hp2b⟩ := EReal.lt_iff_exists_real_btwn.1 (hmem n).1.2
    have hp1 : p1 < u 0 := EReal.coe_lt_coe_iff.1 hp1c
    have hp2 : u n < p2 := EReal.coe_lt_coe_iff.1 hp2d
    let p : SubInt a b := ⟨(p1, p2), hp1a, by
      simp only; linarith [hu (Nat.zero_le n)], hp2b⟩
    refine le_iSup_of_le p ?_
    unfold essVariation
    refine eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _) fun i hi => ?_
    exact ⟨⟨lt_of_lt_of_le hp1 (hu (Nat.zero_le i)), lt_of_le_of_lt (hu hi) hp2⟩, (hmem i).2⟩
  · refine iSup_le fun p => ?_
    unfold essVariation essVariationE
    exact eVariationOn.mono f (inter_subset_inter_left _ (Ioo_subset_ioo p))

/-- **Theorem 5.21** (Evans–Gariepy, p. 245) for `-∞ ≤ a < b ≤ ∞`: for `f` locally integrable on
`(a, b)`, the variation measure of the interval equals the essential variation. -/
theorem testVariationE_eq_essVariationE {f : ℝ → ℝ} {a b : EReal}
    (hf : LocallyIntegrableOn f (ioo a b) volume) :
    testVariationE f a b = essVariationE f a b := by
  rw [testVariationE_eq_iSup, essVariationE_eq_iSup]
  refine iSup_congr fun p => ?_
  have hIcc : Icc p.1.1 p.1.2 ⊆ ioo a b := fun x hx =>
    ⟨lt_of_lt_of_le p.2.1 (EReal.coe_le_coe_iff.2 hx.1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hx.2) p.2.2.2⟩
  have hint : IntegrableOn f (Icc p.1.1 p.1.2) volume :=
    hf.integrableOn_compact_subset hIcc isCompact_Icc
  exact testVariation_eq_essVariation p.2.2.1 (hint.mono_set Ioo_subset_Icc_self)

/-- The essential variation of `f` on `(a, b)` does not change if `f` is modified on a null set
(for `-∞ ≤ a < b ≤ ∞` and `f` locally integrable on `(a, b)`). -/
theorem essVariationE_congr_ae {f f' : ℝ → ℝ} {a b : EReal}
    (hf : LocallyIntegrableOn f (ioo a b) volume) (h : f =ᵐ[volume.restrict (ioo a b)] f') :
    essVariationE f a b = essVariationE f' a b := by
  have hf' : LocallyIntegrableOn f' (ioo a b) volume := by
    rw [locallyIntegrableOn_iff (isOpen_ioo a b).isLocallyClosed]
    intro K hK hKc
    exact (hf.integrableOn_compact_subset hK hKc).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset hK h)
  rw [← testVariationE_eq_essVariationE hf, ← testVariationE_eq_essVariationE hf']
  unfold testVariationE
  refine iSup_congr fun φ => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- **BV in one variable, in the book's sense** (Evans–Gariepy, Section 5.1): `f` is integrable on
`(a, b)` and `‖Df‖(a, b) < ∞`. -/
def MemBVE (f : ℝ → ℝ) (a b : EReal) : Prop :=
  IntegrableOn f (ioo a b) volume ∧ testVariationE f a b < ⊤

/-- **The consequence of Theorem 5.21** (Evans–Gariepy, p. 245): `f ∈ BV(a, b)` if and only if
`f` is integrable on `(a, b)` and its essential variation is finite. -/
theorem memBVE_iff_essVariationE_lt_top {f : ℝ → ℝ} {a b : EReal} :
    MemBVE f a b ↔ IntegrableOn f (ioo a b) volume ∧ essVariationE f a b < ⊤ := by
  unfold MemBVE
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rwa [← testVariationE_eq_essVariationE h1.locallyIntegrableOn]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rwa [testVariationE_eq_essVariationE h1.locallyIntegrableOn]⟩

end

end AnalysisBase.BoundedVariation
