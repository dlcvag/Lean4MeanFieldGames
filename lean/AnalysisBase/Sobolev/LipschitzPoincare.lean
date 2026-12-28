/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary
import AnalysisBase.Interface.Sobolev.WholeSpace
import AnalysisBase.Lp.Lyapunov
import AnalysisBase.Sobolev.LipschitzExtension
import AnalysisBase.Sobolev.LipschitzPoincareAux
import AnalysisBase.Sobolev.LipschitzPoincareEmbedding
import AnalysisBase.Sobolev.LipschitzPoincareBase
import AnalysisBase.Sobolev.LipschitzPoincareTop
import AnalysisBase.Sobolev.LipschitzMorrey
import AnalysisBase.Sobolev.LipschitzMorreyCompact

/-!
# Poincaré–Sobolev inequalities on bounded connected Lipschitz domains

Let `Ω` be a bounded, connected open subset of `ℝ^(n+1)` with Lipschitz boundary. Following Evans,
*Partial Differential Equations*, 2nd ed., §5.8.1, Theorem 1 (p. 290), we prove:

* `exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary`: `‖u - ⨍_Ω u‖_{L^q} ≤ C ‖∇u‖_{L^p}`
  for `1 ≤ p ≤ ∞`, `q < ∞` and `1 / p ≤ 1 / q + 1 / (n + 1)`.
* `exists_eLpNorm_top_sub_setAverage_le_of_hasLipschitzBoundary`: the endpoint `q = ∞`, for
  `p > n + 1` (including `p = ∞`) and for every `p` in dimension one.
* `exists_eLpNorm_le_of_measure_zero_set_of_hasLipschitzBoundary` and its `q = ∞` version
  `exists_eLpNorm_top_le_of_measure_zero_set_of_hasLipschitzBoundary`: `‖u‖_{L^q} ≤ C ‖∇u‖_{L^p}`
  for functions vanishing on a set of measure at least `θ |Ω|`.
* `exists_eLpNorm_le_eps_mul_add_of_hasLipschitzBoundary`: Ehrling's inequality
  `‖u‖_{L^q} ≤ ε ‖∇u‖_{L^p} + C_ε ‖u‖_{L¹}` for `1 / p < 1 / q + 1 / (n + 1)`, with `q = ∞`
  allowed (which forces `p > n + 1`).
* `exists_enorm_le_of_hasLipschitzBoundary`: `‖u‖_{W^{1,p}} ≤ C (‖∇u‖_{L^p} + ‖u‖_{L¹})`.

The proof of the first inequality for `q = p < ∞` is the contradiction argument of Evans, based on
the Rellich–Kondrachov compactness and the fact that a Sobolev function with vanishing gradient on
a connected domain is constant (`LipschitzPoincareBase`). The case of a general finite `q` follows
from the Sobolev embedding `exists_eLpNorm_value_le_enorm`, and the case `q = ∞` from Morrey's
embedding (`LipschitzMorrey`, `LipschitzPoincareTop`). The exponent `p = ∞` is reduced to a finite
one on the bounded domain `Ω` by `TauCeti.W1p.ofExponentLE`. For Ehrling's inequality with `q < ∞`
and `p < ∞` we interpolate (Lyapunov's inequality) between `L¹` and a slightly larger `L^{q'}`
still controlled by the embedding; for `q = ∞` we apply the abstract Ehrling lemma to the compact
embedding `W^{1,p}(Ω) → L^∞(Ω)` for `n + 1 < p < ∞` (`LipschitzMorreyCompact`), and for `p = ∞` we
again lower the exponent.
-/

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-! ### Poincaré inequality with mean, `q = p` -/

/-- **Poincaré inequality with mean**, `q = p`, for every `1 ≤ p ≤ ∞`. -/
theorem exists_eLpNorm_sub_setAverage_le_self
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) p
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ C * ‖TauCeti.W1p.gradient u‖ₑ := by
  by_cases hpt : p = ⊤
  · subst hpt
    exact exists_eLpNorm_top_sub_setAverage_le_top hb hc hΩ
  · exact exists_eLpNorm_sub_setAverage_le_self_of_ne_top hb hc hΩ hpt

/-! ### Item 1: Poincaré–Sobolev with mean -/

/-- Poincaré–Sobolev inequality with mean value:
`‖u - ⨍_Ω u‖_{L^q(Ω)} ≤ C ‖∇u‖_{L^p(Ω)}`. -/
theorem exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq1 : 1 ≤ q) (hq : q ≠ ⊤)
    (hpq : p⁻¹ ≤ q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) q
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
        C * ‖TauCeti.W1p.gradient u‖ₑ := by
  have := isFiniteMeasure_restrict_of_isBounded hb
  obtain ⟨CA, hCA, hCAf⟩ := exists_eLpNorm_sub_setAverage_le_self hb hc hΩ (p := p)
  by_cases hpt : p = ⊤
  · -- `p = ∞`: the `L^q` norm is bounded by the `L^∞` norm on the finite measure space `Ω`
    subst hpt
    obtain ⟨K, hK, hKf⟩ := exists_eLpNorm_le_mul_eLpNorm_top
      (volume.restrict (Ω : Set (Ambient (n + 1)))) q (E := ℝ)
    refine ⟨K * CA, ENNReal.mul_ne_top hK hCA, fun u => ?_⟩
    calc _ ≤ K * eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
          hKf _ ((Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const)
      _ ≤ K * (CA * ‖TauCeti.W1p.gradient u‖ₑ) := by gcongr; exact hCAf u
      _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨CE, hCE, hCEf⟩ := exists_eLpNorm_value_le_enorm hb hΩ hpt hq1 hq hpq
  refine ⟨CE * (CA + 1), ENNReal.mul_ne_top hCE (ENNReal.add_ne_top.2 ⟨hCA, ENNReal.one_ne_top⟩),
    fun u => ?_⟩
  obtain ⟨v, hv, hgv⟩ := exists_sub_const hb u (⨍ y in (Ω : Set (Ambient (n + 1))),
    TauCeti.W1p.value u y)
  have h1 : eLpNorm (TauCeti.W1p.value v : Ambient (n + 1) → ℝ) p
      (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ CA * ‖TauCeti.W1p.gradient u‖ₑ := by
    rw [eLpNorm_congr_ae hv]
    exact hCAf u
  calc eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) q
          (volume.restrict (Ω : Set (Ambient (n + 1))))
      = eLpNorm (TauCeti.W1p.value v : Ambient (n + 1) → ℝ) q
          (volume.restrict (Ω : Set (Ambient (n + 1)))) := (eLpNorm_congr_ae hv).symm
    _ ≤ CE * ‖v‖ₑ := hCEf v
    _ ≤ CE * (eLpNorm (TauCeti.W1p.value v : Ambient (n + 1) → ℝ) p
          (volume.restrict (Ω : Set (Ambient (n + 1)))) + ‖TauCeti.W1p.gradient v‖ₑ) := by
        gcongr
        exact enorm_le_add v
    _ ≤ CE * (CA * ‖TauCeti.W1p.gradient u‖ₑ + ‖TauCeti.W1p.gradient u‖ₑ) := by
        rw [hgv]
        gcongr
    _ = CE * (CA + 1) * ‖TauCeti.W1p.gradient u‖ₑ := by ring

/-- Poincaré–Sobolev inequality with mean value at `q = ∞`, for `p > n + 1`, and for every `p` in
dimension one: `‖u - ⨍_Ω u‖_{L^∞(Ω)} ≤ C ‖∇u‖_{L^p(Ω)}`. -/
theorem exists_eLpNorm_top_sub_setAverage_le_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p ∨ n = 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
        C * ‖TauCeti.W1p.gradient u‖ₑ := by
  by_cases hpt : p = ⊤
  · subst hpt
    exact exists_eLpNorm_top_sub_setAverage_le_top hb hc hΩ
  · exact exists_eLpNorm_top_sub_setAverage_le_of_ne_top hb hc hΩ hpt hp

/-! ### Item 2: functions vanishing on a set of proportional measure -/

/-- Poincaré–Sobolev inequality for functions vanishing on a fixed fraction `θ > 0` of `Ω`. -/
theorem exists_eLpNorm_le_of_measure_zero_set_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq1 : 1 ≤ q) (hq : q ≠ ⊤)
    (hpq : p⁻¹ ≤ q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      θ * volume (Ω : Set (Ambient (n + 1))) ≤
          volume {x ∈ (Ω : Set (Ambient (n + 1))) | TauCeti.W1p.value u x = 0} →
        eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q
            (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
          C * ‖TauCeti.W1p.gradient u‖ₑ := by
  have := isFiniteMeasure_restrict_of_isBounded hb
  obtain ⟨C1, hC1, hC1f⟩ := exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary hb hc hΩ
    hq1 hq hpq
  have hq0 : q ≠ 0 := (lt_of_lt_of_le one_pos hq1).ne'
  have hr0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  set A : ℝ≥0∞ := volume (Ω : Set (Ambient (n + 1))) with hA
  have hA0 : A ≠ 0 := by
    obtain ⟨x, hx⟩ := hc.nonempty
    exact (Ω.isOpen.measure_pos volume ⟨x, hx⟩).ne'
  have hAt : A ≠ ⊤ := hb.measure_lt_top.ne
  set κ : ℝ≥0∞ := θ ^ q.toReal⁻¹ with hκ
  have hκ0 : κ ≠ 0 := (ENNReal.rpow_pos_of_nonneg hθ (inv_nonneg.2 hr0.le)).ne'
  refine ⟨(1 + κ⁻¹) * C1, ENNReal.mul_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 hκ0⟩) hC1, fun u hZ => ?_⟩
  set f : Ambient (n + 1) → ℝ := (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) with hf
  set m : ℝ := ⨍ y in (Ω : Set (Ambient (n + 1))), f y with hm
  have hfm : AEStronglyMeasurable f (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
    Lp.aestronglyMeasurable _
  have hgm : AEStronglyMeasurable (fun x => f x - m)
      (volume.restrict (Ω : Set (Ambient (n + 1)))) := hfm.sub aestronglyMeasurable_const
  have hZsub : {x ∈ (Ω : Set (Ambient (n + 1))) | f x = 0} ⊆ (Ω : Set (Ambient (n + 1))) :=
    fun x hx => hx.1
  have hθt : θ ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_mul hA0] at hZ
    exact hAt (top_le_iff.1 (hZ.trans (measure_mono hZsub)))
  have hκt : κ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hr0.le) hθt
  -- Chebyshev's inequality on the set where `u` vanishes
  have hcheb := mul_meas_ge_le_pow_eLpNorm' (volume.restrict (Ω : Set (Ambient (n + 1)))) hq0 hq
    (f := fun x => f x - m) ‖m‖ₑ
  have hsub : {x ∈ (Ω : Set (Ambient (n + 1))) | f x = 0} ⊆ {x | ‖m‖ₑ ≤ ‖f x - m‖ₑ} := by
    intro x hx
    have h : ‖f x - m‖ₑ = ‖m‖ₑ := by rw [hx.2, zero_sub, enorm_neg]
    exact h.ge
  have hmeas : θ * A ≤ (volume.restrict (Ω : Set (Ambient (n + 1)))) {x | ‖m‖ₑ ≤ ‖f x - m‖ₑ} := by
    calc θ * A ≤ volume {x ∈ (Ω : Set (Ambient (n + 1))) | f x = 0} := hZ
      _ = (volume.restrict (Ω : Set (Ambient (n + 1))))
            {x ∈ (Ω : Set (Ambient (n + 1))) | f x = 0} := by
          rw [Measure.restrict_apply' Ω.isOpen.measurableSet, Set.inter_eq_left.2 hZsub]
      _ ≤ _ := measure_mono hsub
  have h1 : ‖m‖ₑ ^ q.toReal * (θ * A) ≤
      eLpNorm (fun x => f x - m) q (volume.restrict (Ω : Set (Ambient (n + 1)))) ^ q.toReal :=
    le_trans (by gcongr) hcheb
  have h2 : ‖m‖ₑ * (θ * A) ^ q.toReal⁻¹ ≤
      eLpNorm (fun x => f x - m) q (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
    have := ENNReal.rpow_le_rpow h1 (inv_nonneg.2 hr0.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne'] at this
    simpa only [ENNReal.rpow_one] using this
  have h3 : ‖m‖ₑ * A ^ q.toReal⁻¹ * κ ≤
      eLpNorm (fun x => f x - m) q (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
    calc ‖m‖ₑ * A ^ q.toReal⁻¹ * κ = ‖m‖ₑ * (θ * A) ^ q.toReal⁻¹ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le), hκ]
          ring
      _ ≤ _ := h2
  have h4 : ‖m‖ₑ * A ^ q.toReal⁻¹ ≤
      κ⁻¹ * eLpNorm (fun x => f x - m) q (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
    calc ‖m‖ₑ * A ^ q.toReal⁻¹ = (‖m‖ₑ * A ^ q.toReal⁻¹ * κ) * κ⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hκ0 hκt, mul_one]
      _ ≤ eLpNorm (fun x => f x - m) q (volume.restrict (Ω : Set (Ambient (n + 1)))) * κ⁻¹ := by
          gcongr
      _ = _ := mul_comm _ _
  -- the constant has `L^q` norm `‖m‖ₑ |Ω|^{1/q}`
  have hconst : eLpNorm (fun _ : Ambient (n + 1) => m) q
      (volume.restrict (Ω : Set (Ambient (n + 1)))) = ‖m‖ₑ * A ^ q.toReal⁻¹ := by
    have hμ0 : volume.restrict (Ω : Set (Ambient (n + 1))) ≠ 0 := fun h =>
      hA0 (Measure.restrict_eq_zero.1 h)
    rw [eLpNorm_const m hq0 hμ0, Measure.restrict_apply_univ, one_div]
  have hsplit : eLpNorm f q (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
      eLpNorm (fun x => f x - m) q (volume.restrict (Ω : Set (Ambient (n + 1)))) +
        ‖m‖ₑ * A ^ q.toReal⁻¹ := by
    have h := eLpNorm_add_le (μ := volume.restrict (Ω : Set (Ambient (n + 1))))
      (f := fun x => f x - m) (g := fun _ : Ambient (n + 1) => m) hq1
    have e : ((fun x => f x - m) + fun _ => m) = f := by
      funext x
      simp
    rw [e, hconst] at h
    exact h
  calc eLpNorm f q (volume.restrict (Ω : Set (Ambient (n + 1))))
      ≤ eLpNorm (fun x => f x - m) q (volume.restrict (Ω : Set (Ambient (n + 1)))) +
        κ⁻¹ * eLpNorm (fun x => f x - m) q
          (volume.restrict (Ω : Set (Ambient (n + 1)))) := hsplit.trans (by gcongr)
    _ = (1 + κ⁻¹) * eLpNorm (fun x => f x - m) q
          (volume.restrict (Ω : Set (Ambient (n + 1)))) := by ring
    _ ≤ (1 + κ⁻¹) * (C1 * ‖TauCeti.W1p.gradient u‖ₑ) := by gcongr; exact hC1f u
    _ = _ := by rw [mul_assoc]

/-- Poincaré–Sobolev inequality at `q = ∞` for functions vanishing on a fixed fraction `θ > 0` of
`Ω`, for `p > n + 1`, and for every `p` in dimension one. -/
theorem exists_eLpNorm_top_le_of_measure_zero_set_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p ∨ n = 0)
    {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      θ * volume (Ω : Set (Ambient (n + 1))) ≤
          volume {x ∈ (Ω : Set (Ambient (n + 1))) | TauCeti.W1p.value u x = 0} →
        eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) ⊤
            (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
          C * ‖TauCeti.W1p.gradient u‖ₑ := by
  obtain ⟨C1, hC1, hC1f⟩ := exists_eLpNorm_top_sub_setAverage_le_of_hasLipschitzBoundary hb hc hΩ hp
  have hA0 : volume (Ω : Set (Ambient (n + 1))) ≠ 0 := by
    obtain ⟨x, hx⟩ := hc.nonempty
    exact (Ω.isOpen.measure_pos volume ⟨x, hx⟩).ne'
  refine ⟨2 * C1, ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC1, fun u hZ => ?_⟩
  set f : Ambient (n + 1) → ℝ := (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) with hf
  set m : ℝ := ⨍ y in (Ω : Set (Ambient (n + 1))), f y with hm
  set μ : Measure (Ambient (n + 1)) := volume.restrict (Ω : Set (Ambient (n + 1))) with hμ
  have hZsub : {x ∈ (Ω : Set (Ambient (n + 1))) | f x = 0} ⊆ (Ω : Set (Ambient (n + 1))) :=
    fun x hx => hx.1
  have hZpos : μ {x ∈ (Ω : Set (Ambient (n + 1))) | f x = 0} ≠ 0 := by
    rw [hμ, Measure.restrict_apply' Ω.isOpen.measurableSet, Set.inter_eq_left.2 hZsub]
    exact (lt_of_lt_of_le (ENNReal.mul_pos hθ.ne' hA0) hZ).ne'
  -- the mean is bounded by the sup norm of `f - m`, since `f` vanishes on a set of positive measure
  have hgm : AEStronglyMeasurable (fun x => f x - m) μ :=
    (Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const
  have hmbd : ‖m‖ₑ ≤ eLpNorm (fun x => f x - m) ⊤ μ := by
    by_contra hlt
    push Not at hlt
    rw [eLpNorm_exponent_top hgm] at hlt
    have hnull : μ {y | eLpNormEssSup (fun x => f x - m) μ < ‖f y - m‖ₑ} = 0 :=
      meas_eLpNormEssSup_lt
    have hsub : {x ∈ (Ω : Set (Ambient (n + 1))) | f x = 0} ⊆
        {y | eLpNormEssSup (fun x => f x - m) μ < ‖f y - m‖ₑ} := fun x hx => by
      change eLpNormEssSup (fun x => f x - m) μ < ‖f x - m‖ₑ
      rw [hx.2, zero_sub, enorm_neg]
      exact hlt
    exact hZpos (measure_mono_null hsub hnull)
  have hconst : eLpNorm (fun _ : Ambient (n + 1) => m) ⊤ μ = ‖m‖ₑ := by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const,
      eLpNormEssSup_const _ (fun h => hA0 (Measure.restrict_eq_zero.1 h))]
  have hsplit : eLpNorm f ⊤ μ ≤ eLpNorm (fun x => f x - m) ⊤ μ + ‖m‖ₑ := by
    have h := eLpNorm_add_le (μ := μ) (f := fun x => f x - m) (g := fun _ : Ambient (n + 1) => m)
      (p := ⊤) le_top
    have e : ((fun x => f x - m) + fun _ => m) = f := by
      funext x
      simp
    rw [e, hconst] at h
    exact h
  calc eLpNorm f ⊤ μ ≤ eLpNorm (fun x => f x - m) ⊤ μ + ‖m‖ₑ := hsplit
    _ ≤ eLpNorm (fun x => f x - m) ⊤ μ + eLpNorm (fun x => f x - m) ⊤ μ := by gcongr
    _ = 2 * eLpNorm (fun x => f x - m) ⊤ μ := (two_mul _).symm
    _ ≤ 2 * (C1 * ‖TauCeti.W1p.gradient u‖ₑ) := by gcongr; exact hC1f u
    _ = _ := (mul_assoc _ _ _).symm

/-! ### Item 4: the equivalent norm -/

/-- The mean of an `L^p` function controls the constant: `‖m‖ₑ |Ω| ≤ ‖f‖_{L¹}`. -/
theorem enorm_setAverage_mul_measure_le
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hA0 : volume (Ω : Set (Ambient (n + 1))) ≠ 0) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p volume Ω p) :
    ‖⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y‖ₑ *
        volume (Ω : Set (Ambient (n + 1))) ≤
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
        (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
  have hAt : volume (Ω : Set (Ambient (n + 1))) ≠ ⊤ := hb.measure_lt_top.ne
  have hApos : 0 < (volume : Measure (Ambient (n + 1))).real (Ω : Set (Ambient (n + 1))) :=
    ENNReal.toReal_pos hA0 hAt
  have hav : ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y =
      ((volume : Measure (Ambient (n + 1))).real (Ω : Set (Ambient (n + 1))))⁻¹ •
        ∫ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y := by
    rw [average_eq, Measure.real, Measure.restrict_apply_univ]
    rfl
  have e : ‖⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y‖ *
      (volume : Measure (Ambient (n + 1))).real (Ω : Set (Ambient (n + 1))) =
      ‖∫ y in (Ω : Set (Ambient (n + 1))), (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) y‖ := by
    rw [hav, norm_smul, norm_inv, Real.norm_of_nonneg hApos.le]
    field_simp
  have h1 : ‖⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y‖ₑ *
      volume (Ω : Set (Ambient (n + 1))) =
      ‖∫ y in (Ω : Set (Ambient (n + 1))), (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) y‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← e, ENNReal.ofReal_mul (norm_nonneg _),
      Measure.real, ENNReal.ofReal_toReal hAt]
  rw [h1]
  calc ‖∫ y in (Ω : Set (Ambient (n + 1))), (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) y‖ₑ
      ≤ ∫⁻ y in (Ω : Set (Ambient (n + 1))), ‖(TauCeti.W1p.value u : Ambient (n + 1) → ℝ) y‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ = _ := (eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)).symm

/-- The constant function equal to the mean of `u` has `L^p` norm at most `D ‖u‖_{L¹}`. -/
theorem exists_eLpNorm_setAverage_const_le
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hA0 : volume (Ω : Set (Ambient (n + 1))) ≠ 0) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (fun _ : Ambient (n + 1) =>
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) p
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
        D * eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
          (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos (Fact.out : 1 ≤ p)).ne'
  have hAt : volume (Ω : Set (Ambient (n + 1))) ≠ ⊤ := hb.measure_lt_top.ne
  have hDt : volume (Ω : Set (Ambient (n + 1))) ^ (1 / p.toReal - 1) ≠ ⊤ := by
    rw [Ne, ENNReal.rpow_eq_top_iff]
    simp [hA0, hAt]
  refine ⟨volume (Ω : Set (Ambient (n + 1))) ^ (1 / p.toReal - 1), hDt, fun u => ?_⟩
  have hμ0 : volume.restrict (Ω : Set (Ambient (n + 1))) ≠ 0 := fun h =>
    hA0 (Measure.restrict_eq_zero.1 h)
  have hAp : volume (Ω : Set (Ambient (n + 1))) ^ (1 / p.toReal) =
      volume (Ω : Set (Ambient (n + 1))) *
        volume (Ω : Set (Ambient (n + 1))) ^ (1 / p.toReal - 1) := by
    calc volume (Ω : Set (Ambient (n + 1))) ^ (1 / p.toReal)
        = volume (Ω : Set (Ambient (n + 1))) ^ ((1 : ℝ) + (1 / p.toReal - 1)) := by
          congr 1
          ring
      _ = _ := by rw [ENNReal.rpow_add _ _ hA0 hAt, ENNReal.rpow_one]
  have hmA := enorm_setAverage_mul_measure_le hb hA0 u
  rw [eLpNorm_const _ hp0 hμ0, Measure.restrict_apply_univ, hAp]
  calc _ = (‖⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y‖ₑ *
        volume (Ω : Set (Ambient (n + 1)))) *
          volume (Ω : Set (Ambient (n + 1))) ^ (1 / p.toReal - 1) := by ring
    _ ≤ eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
          (volume.restrict (Ω : Set (Ambient (n + 1)))) *
            volume (Ω : Set (Ambient (n + 1))) ^ (1 / p.toReal - 1) :=
        mul_le_mul' hmA le_rfl
    _ = _ := mul_comm _ _

/-- The norm of `W^{1,p}(Ω)` is equivalent to `‖∇u‖_{L^p(Ω)} + ‖u‖_{L¹(Ω)}`. -/
theorem exists_enorm_le_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      ‖u‖ₑ ≤ C * (‖TauCeti.W1p.gradient u‖ₑ +
        eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
          (volume.restrict (Ω : Set (Ambient (n + 1))))) := by
  obtain ⟨CA, hCA, hCAf⟩ := exists_eLpNorm_sub_setAverage_le_self hb hc hΩ (p := p)
  have hA0 : volume (Ω : Set (Ambient (n + 1))) ≠ 0 := by
    obtain ⟨x, hx⟩ := hc.nonempty
    exact (Ω.isOpen.measure_pos volume ⟨x, hx⟩).ne'
  obtain ⟨D, hD, hDf⟩ := exists_eLpNorm_setAverage_const_le hb hA0 (p := p)
  refine ⟨1 + CA + D, ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCA⟩, hD⟩,
    fun u => ?_⟩
  have hsplit : eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) p
      (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
      eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) p
          (volume.restrict (Ω : Set (Ambient (n + 1)))) +
        eLpNorm (fun _ : Ambient (n + 1) =>
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) p
          (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
    have h := eLpNorm_add_le (μ := volume.restrict (Ω : Set (Ambient (n + 1))))
      (f := fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y)
      (g := fun _ : Ambient (n + 1) =>
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) (Fact.out : 1 ≤ p)
    have e : ((fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) +
        fun _ : Ambient (n + 1) =>
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) =
        (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) := by
      funext x
      simp
    rwa [e] at h
  have e2 : ‖u‖ₑ ≤ ‖TauCeti.W1p.gradient u‖ₑ + CA * ‖TauCeti.W1p.gradient u‖ₑ +
      D * eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
        (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
    calc ‖u‖ₑ ≤ eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) p
          (volume.restrict (Ω : Set (Ambient (n + 1)))) + ‖TauCeti.W1p.gradient u‖ₑ :=
          enorm_le_add u
      _ ≤ (CA * ‖TauCeti.W1p.gradient u‖ₑ + D * eLpNorm
          (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
            (volume.restrict (Ω : Set (Ambient (n + 1))))) + ‖TauCeti.W1p.gradient u‖ₑ :=
          add_le_add (hsplit.trans (add_le_add (hCAf u) (hDf u))) le_rfl
      _ = _ := by ring
  refine e2.trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · calc ‖TauCeti.W1p.gradient u‖ₑ + CA * ‖TauCeti.W1p.gradient u‖ₑ
        = (1 + CA) * ‖TauCeti.W1p.gradient u‖ₑ := by ring
      _ ≤ (1 + CA + D) * ‖TauCeti.W1p.gradient u‖ₑ :=
          mul_le_mul' le_self_add le_rfl
  · exact mul_le_mul' le_add_self le_rfl

/-! ### Item 3: Ehrling's inequality -/

/-- If `1 / p < 1 / q + δ` with `q < ∞`, there is `q' > q`, still finite, with
`1 / p ≤ 1 / q' + δ`. -/
theorem exists_exponent_between {p q d : ℝ≥0∞} (hq : q ≠ ⊤) (hpq : p⁻¹ < q⁻¹ + d⁻¹) :
    ∃ q' : ℝ≥0∞, q < q' ∧ q' ≠ ⊤ ∧ p⁻¹ ≤ q'⁻¹ + d⁻¹ := by
  have hlt : p⁻¹ - d⁻¹ < q⁻¹ := by
    by_cases h : d⁻¹ ≤ p⁻¹
    · exact ENNReal.sub_lt_of_lt_add h hpq
    · push Not at h
      rw [tsub_eq_zero_of_le h.le]
      exact ENNReal.inv_pos.2 hq
  obtain ⟨t, h1, h2⟩ := exists_between hlt
  have ht0 : t ≠ 0 := (lt_of_le_of_lt zero_le h1).ne'
  refine ⟨t⁻¹, ?_, ENNReal.inv_ne_top.2 ht0, ?_⟩
  · have := ENNReal.inv_lt_inv.2 h2
    rwa [inv_inv] at this
  · rw [inv_inv]
    exact tsub_le_iff_right.1 h1.le

/-- The interpolation parameter: for `1 ≤ q < q' < ∞` there is `θ ∈ [0, 1)` with
`1 / q = (1 - θ) / 1 + θ / q'`. -/
theorem exists_lyapunov_exponent {q q' : ℝ≥0∞} (hq1 : 1 ≤ q) (hqq' : q < q') :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      q⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * q'⁻¹ := by
  have hq'1 : 1 ≤ q' := hq1.trans hqq'.le
  have hqinv_ne : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (lt_of_lt_of_le one_pos hq1).ne'
  have hq'inv_ne : q'⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (lt_of_lt_of_le one_pos hq'1).ne'
  have hba : (q'⁻¹).toReal < (q⁻¹).toReal :=
    (ENNReal.toReal_lt_toReal hq'inv_ne hqinv_ne).2 (ENNReal.inv_lt_inv.2 hqq')
  have ha1 : (q⁻¹).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 hq1)
    simpa using this
  have hb0 : 0 ≤ (q'⁻¹).toReal := ENNReal.toReal_nonneg
  have h1b : 0 < 1 - (q'⁻¹).toReal := by linarith
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (1 - (q⁻¹).toReal) / (1 - (q'⁻¹).toReal) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθdef]
    exact div_nonneg (by linarith) h1b.le
  have hθ1 : θ < 1 := by
    rw [hθdef]
    exact (div_lt_one h1b).2 (by linarith)
  have hθeq : θ * (1 - (q'⁻¹).toReal) = 1 - (q⁻¹).toReal := by
    rw [hθdef]
    exact div_mul_cancel₀ _ h1b.ne'
  refine ⟨θ, hθ0, hθ1, ?_⟩
  rw [inv_one, mul_one]
  conv_lhs => rw [← ENNReal.ofReal_toReal hqinv_ne]
  conv_rhs => rw [← ENNReal.ofReal_toReal hq'inv_ne]
  rw [← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_add (by linarith) (mul_nonneg hθ0 hb0)]
  congr 1
  linarith

/-- A Young-type bound: `K ^ θ * a ^ (1 - θ) * (g + a) ^ θ ≤ ε * g + C * a`. -/
theorem exists_mul_rpow_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {K ε : ℝ≥0∞} (hK : K ≠ ⊤)
    (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g a : ℝ≥0∞,
      K ^ θ * (a ^ (1 - θ) * (g + a) ^ θ) ≤ ε * g + C * a := by
  have hε'0 : min ε 1 ≠ 0 := (lt_min hε one_pos).ne'
  have hε't : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hKθt : K ^ θ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hθ0 hK
  have hK1t : K ^ θ + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hKθt, ENNReal.one_ne_top⟩
  have hK10 : K ^ θ + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one le_add_self)
  have hδ0 : 0 < (K ^ θ + 1)⁻¹ * min ε 1 :=
    ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hK1t) hε'0
  have hδt : (K ^ θ + 1)⁻¹ * min ε 1 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hK10) hε't
  obtain ⟨Cy, hCy, hCyf⟩ := exists_rpow_mul_rpow_le hθ0 hθ1 hδ0 hδt
  have hKδ : K ^ θ * ((K ^ θ + 1)⁻¹ * min ε 1) ≤ min ε 1 := by
    calc K ^ θ * ((K ^ θ + 1)⁻¹ * min ε 1)
        ≤ (K ^ θ + 1) * ((K ^ θ + 1)⁻¹ * min ε 1) := by
          gcongr
          exact le_self_add
      _ = min ε 1 := by rw [← mul_assoc, ENNReal.mul_inv_cancel hK10 hK1t, one_mul]
  refine ⟨min ε 1 + K ^ θ * Cy, ENNReal.add_ne_top.2 ⟨hε't, ENNReal.mul_ne_top hKθt hCy⟩,
    fun g a => ?_⟩
  calc K ^ θ * (a ^ (1 - θ) * (g + a) ^ θ)
      ≤ K ^ θ * ((K ^ θ + 1)⁻¹ * min ε 1 * (g + a) + Cy * a) :=
        mul_le_mul' le_rfl (hCyf a (g + a))
    _ = (K ^ θ * ((K ^ θ + 1)⁻¹ * min ε 1)) * (g + a) + K ^ θ * Cy * a := by ring
    _ ≤ min ε 1 * (g + a) + K ^ θ * Cy * a := by gcongr
    _ = min ε 1 * g + (min ε 1 + K ^ θ * Cy) * a := by ring
    _ ≤ ε * g + (min ε 1 + K ^ θ * Cy) * a := by
        gcongr
        exact min_le_left _ _

set_option maxHeartbeats 1000000 in
-- the statement and proof involve large instance unification problems
/-- **Ehrling's inequality at `q = ∞`**, for `n + 1 < p < ∞`: the abstract Ehrling lemma applied to
the compact embedding `W^{1,p}(Ω) → L^∞(Ω)`, together with the equivalence of norms. -/
theorem exists_eLpNorm_top_le_eps_mul_add_of_ne_top
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
        ε * ‖TauCeti.W1p.gradient u‖ₑ +
          C * eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
            (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
  have := isFiniteMeasure_restrict_of_isBounded hb
  obtain ⟨C4, hC4, hC4f⟩ := exists_enorm_le_of_hasLipschitzBoundary hb hc hΩ (p := p)
  obtain ⟨T, hTc, hT⟩ := exists_isCompactOperator_valueTop_of_hasLipschitzBoundary hb hΩ hp
  obtain ⟨J, hJinj, hJ⟩ := exists_LpTopToOne (volume.restrict (Ω : Set (Ambient (n + 1))))
  have hε₀0 : 0 < min ε 1 := lt_min hε one_pos
  have hε₀t : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set ε' : ℝ := (min ε 1).toReal / (C4.toReal + 1) with hε'
  have hε'pos : 0 < ε' := div_pos (ENNReal.toReal_pos hε₀0.ne' hε₀t) (by positivity)
  obtain ⟨c, hc0, hcf⟩ := exists_norm_le_eps_mul_add_of_isCompactOperator hTc hJinj hε'pos
  have hle : ENNReal.ofReal ε' * C4 ≤ ε := by
    have h1 : ε' * C4.toReal ≤ (min ε 1).toReal := by
      rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [ENNReal.toReal_nonneg (a := min ε 1)]
    calc ENNReal.ofReal ε' * C4 = ENNReal.ofReal (ε' * C4.toReal) := by
          rw [ENNReal.ofReal_mul hε'pos.le, ENNReal.ofReal_toReal hC4]
      _ ≤ ENNReal.ofReal (min ε 1).toReal := ENNReal.ofReal_le_ofReal h1
      _ = min ε 1 := ENNReal.ofReal_toReal hε₀t
      _ ≤ ε := min_le_left _ _
  refine ⟨ENNReal.ofReal ε' * C4 + ENNReal.ofReal c,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC4, ENNReal.ofReal_ne_top⟩,
    fun u => ?_⟩
  have h2 : ‖T u‖ₑ ≤ ENNReal.ofReal ε' * ‖u‖ₑ + ENNReal.ofReal c * ‖J (T u)‖ₑ := by
    exact enorm_le_add_mul_of_norm_le hε'pos.le hc0 (hcf u)
  have hTu : ‖T u‖ₑ = eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) ⊤
      (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (hT u)
  have hJu : ‖J (T u)‖ₑ = eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
      (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae ((hJ (T u)).trans (hT u))
  rw [hTu, hJu] at h2
  calc _ ≤ _ := h2
    _ ≤ ENNReal.ofReal ε' * (C4 * (‖TauCeti.W1p.gradient u‖ₑ +
          eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
            (volume.restrict (Ω : Set (Ambient (n + 1)))))) +
        ENNReal.ofReal c * eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
            (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
        gcongr
        exact hC4f u
    _ = (ENNReal.ofReal ε' * C4) * ‖TauCeti.W1p.gradient u‖ₑ +
        (ENNReal.ofReal ε' * C4 + ENNReal.ofReal c) *
          eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
            (volume.restrict (Ω : Set (Ambient (n + 1)))) := by ring
    _ ≤ _ := by gcongr

/-- **Ehrling's inequality at `q = ∞` and `p = ∞`**, by lowering the exponent to `n + 2`. -/
theorem exists_eLpNorm_top_le_eps_mul_add_of_eq_top
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω ⊤,
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
        ε * ‖TauCeti.W1p.gradient u‖ₑ +
          C * eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
            (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
  have := isFiniteMeasure_restrict_of_isBounded hb
  set r : ℝ≥0∞ := ((n + 2 : ℕ) : ℝ≥0∞) with hr
  have : Fact (1 ≤ r) := ⟨by rw [hr]; exact_mod_cast (by omega : 1 ≤ n + 2)⟩
  have hrt : r ≠ ⊤ := ENNReal.natCast_ne_top _
  have hrn : ((n + 1 : ℕ) : ℝ≥0∞) < r := by
    rw [hr]
    exact_mod_cast (by omega : n + 1 < n + 2)
  obtain ⟨K, hK, hKf⟩ := exists_enorm_gradient_ofExponentLE_le hb (r := r)
  have hε' : 0 < ε * K⁻¹ := ENNReal.mul_pos hε.ne' (ENNReal.inv_ne_zero.2 hK)
  obtain ⟨C, hC, hCf⟩ := exists_eLpNorm_top_le_eps_mul_add_of_ne_top hb hc hΩ hrt hrn hε'
  refine ⟨C, hC, fun u => ?_⟩
  have hv := TauCeti.W1p.value_ofExponentLE_ae (le_top : r ≤ ⊤) u
  rw [← eLpNorm_congr_ae hv, ← eLpNorm_congr_ae (p := 1) hv]
  calc _ ≤ _ := hCf (TauCeti.W1p.ofExponentLE (le_top : r ≤ ⊤) u)
    _ ≤ ε * K⁻¹ * (K * ‖TauCeti.W1p.gradient u‖ₑ) +
        C * eLpNorm (TauCeti.W1p.value (TauCeti.W1p.ofExponentLE (le_top : r ≤ ⊤) u) :
          Ambient (n + 1) → ℝ) 1 (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
        gcongr
        exact hKf u
    _ = (ε * K⁻¹ * K) * ‖TauCeti.W1p.gradient u‖ₑ +
        C * eLpNorm (TauCeti.W1p.value (TauCeti.W1p.ofExponentLE (le_top : r ≤ ⊤) u) :
          Ambient (n + 1) → ℝ) 1 (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
        ring
    _ ≤ _ := by
        gcongr
        exact mul_inv_mul_le_self ε hK

/-- Ehrling's inequality below the critical exponent: for `1 / p < 1 / q + 1 / (n + 1)` (with
`q = ∞` allowed, which needs `p > n + 1`) and every `ε > 0`,
`‖u‖_{L^q(Ω)} ≤ ε ‖∇u‖_{L^p(Ω)} + C_ε ‖u‖_{L¹(Ω)}`. -/
theorem exists_eLpNorm_le_eps_mul_add_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq1 : 1 ≤ q)
    (hpq : p⁻¹ < q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
        ε * ‖TauCeti.W1p.gradient u‖ₑ +
          C * eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
            (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
  by_cases hpt : p = ⊤
  · -- `p = ∞`
    subst hpt
    by_cases hq : q = ⊤
    · subst hq
      exact exists_eLpNorm_top_le_eps_mul_add_of_eq_top hb hc hΩ hε
    · have := isFiniteMeasure_restrict_of_isBounded hb
      obtain ⟨M, hM, hMf⟩ := exists_eLpNorm_le_mul_eLpNorm_top
        (volume.restrict (Ω : Set (Ambient (n + 1)))) q (E := ℝ)
      have hε' : 0 < ε * M⁻¹ := ENNReal.mul_pos hε.ne' (ENNReal.inv_ne_zero.2 hM)
      obtain ⟨C, hC, hCf⟩ := exists_eLpNorm_top_le_eps_mul_add_of_eq_top hb hc hΩ hε'
      refine ⟨M * C, ENNReal.mul_ne_top hM hC, fun u => ?_⟩
      calc _ ≤ M * eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) ⊤
            (volume.restrict (Ω : Set (Ambient (n + 1)))) := hMf _ (Lp.aestronglyMeasurable _)
        _ ≤ M * (ε * M⁻¹ * ‖TauCeti.W1p.gradient u‖ₑ +
            C * eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
              (volume.restrict (Ω : Set (Ambient (n + 1))))) := by gcongr; exact hCf u
        _ = (ε * M⁻¹ * M) * ‖TauCeti.W1p.gradient u‖ₑ +
            M * C * eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
              (volume.restrict (Ω : Set (Ambient (n + 1)))) := by ring
        _ ≤ _ := by gcongr; exact mul_inv_mul_le_self ε hM
  by_cases hq : q = ⊤
  · -- `q = ∞`, which forces `p > n + 1`
    subst hq
    have hp : ((n + 1 : ℕ) : ℝ≥0∞) < p := by
      rw [ENNReal.inv_top, zero_add] at hpq
      exact ENNReal.inv_lt_inv.1 hpq
    exact exists_eLpNorm_top_le_eps_mul_add_of_ne_top hb hc hΩ hpt hp hε
  obtain ⟨q', hqq', hq't, hpq'⟩ := exists_exponent_between hq hpq
  have hq'1 : 1 ≤ q' := hq1.trans hqq'.le
  obtain ⟨CE, hCE, hCEf⟩ := exists_eLpNorm_value_le_enorm hb hΩ hpt hq'1 hq't hpq'
  obtain ⟨C4, hC4, hC4f⟩ := exists_enorm_le_of_hasLipschitzBoundary hb hc hΩ (p := p)
  obtain ⟨θ, hθ0, hθ1, hrel⟩ := exists_lyapunov_exponent hq1 hqq'
  obtain ⟨C, hC, hCf⟩ := exists_mul_rpow_le hθ0 hθ1 (ENNReal.mul_ne_top hCE hC4) hε
  refine ⟨C, hC, fun u => ?_⟩
  have hl : eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
        eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
            (volume.restrict (Ω : Set (Ambient (n + 1)))) ^ (1 - θ) *
          eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q'
            (volume.restrict (Ω : Set (Ambient (n + 1)))) ^ θ :=
    AnalysisBase.Lp.eLpNorm_lyapunov (p₀ := 1) (p₁ := q') (p_θ := q) one_ne_zero
      (lt_of_lt_of_le one_pos hq'1).ne' hθ0 hθ1.le hrel (Lp.aestronglyMeasurable _)
  have hq'bd : eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q'
      (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
      (CE * C4) * (‖TauCeti.W1p.gradient u‖ₑ +
        eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
          (volume.restrict (Ω : Set (Ambient (n + 1))))) := by
    calc _ ≤ CE * ‖u‖ₑ := hCEf u
      _ ≤ CE * (C4 * (‖TauCeti.W1p.gradient u‖ₑ +
        eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
          (volume.restrict (Ω : Set (Ambient (n + 1)))))) := mul_le_mul' le_rfl (hC4f u)
      _ = _ := (mul_assoc _ _ _).symm
  calc eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q
        (volume.restrict (Ω : Set (Ambient (n + 1))))
      ≤ _ := hl
    _ ≤ eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
            (volume.restrict (Ω : Set (Ambient (n + 1)))) ^ (1 - θ) *
        ((CE * C4) * (‖TauCeti.W1p.gradient u‖ₑ +
          eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
            (volume.restrict (Ω : Set (Ambient (n + 1)))))) ^ θ :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hq'bd hθ0)
    _ = (CE * C4) ^ θ * (eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
            (volume.restrict (Ω : Set (Ambient (n + 1)))) ^ (1 - θ) *
        (‖TauCeti.W1p.gradient u‖ₑ + eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
          (volume.restrict (Ω : Set (Ambient (n + 1))))) ^ θ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0]
        ring
    _ ≤ _ := hCf _ _

end AnalysisBase.Sobolev
