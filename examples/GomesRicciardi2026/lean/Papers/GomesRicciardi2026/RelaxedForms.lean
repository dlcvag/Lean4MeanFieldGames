/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedClass
import Papers.GomesRicciardi2026.RelaxedPositivity
import Papers.GomesRicciardi2026.DualityUnique
import AnalysisBase.BoundedVariation.BoxBVUnique
import AnalysisBase.BoundedVariation.CylinderBVMaxOrder
import AnalysisBase.Lp.WithDensityNonneg

/-!
# Equivalent forms of the Hamilton–Jacobi inequality (packet P5, step 2)

Record: `docs/proposals/GR-RELAX-1.md`. For `d` with the BV structure of
the challenge (`IsAnisoBV`), `α ∈ L¹` and `H(x,∇v) ∈ L¹`, the distributional inequality
`eq:distribution` (tests `C^{1,0}_c((0,T] × Ω̄)`, with the terminal term) gives, in the paper's
order:

1. `interior_smooth_of_hj`: the inequality for `C¹` tests with compact support in the open cylinder
   (no terminal term): `∫∫ (v φ_t + H(x,∇v) φ) ≤ ∫∫ α φ`.
2. `measure_form_of_hj`: the same as an order between signed measures,
   `(H(x,∇v) - α) dz ≤ v_t` (this is where the positivity lemma of `RelaxedPositivity` is used).
3. `ae_form_of_hj`: the pointwise form the paper uses (item 2 of `defmfg`, `gap:measure-order`):
   `-u_t^{ac} + H(x,∇v) ≤ α` almost everywhere, and the singular part of `v_t` is nonnegative.
4. `terminal_of_hj`: the terminal inequality `v(T) ≤ u_T` for the trace is a consequence of
   `eq:distribution`: test against `ψ(x) χ_k(t)` with `χ_k ↑ 1` at `T`.

`hH` (integrability of `H(x,∇v)`) is a tacit hypothesis here; under `item2` it follows from
`∇v ∈ L^r` (`H ≤ C(|p|^r + 1)`) together with the measurability of `x ↦ H(x,∇v)`, which is not
proved in this file (see the proposal, section "tacit hypotheses").
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ} {uT : Point N → ℝ}
  {q r : ℝ}

/-- A smooth function with compact support in the open cylinder vanishes near `t = 0` and at
`t = T`. -/
theorem vanish_of_tsupport_subset {ψ : SpaceTime N → ℝ} (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ cylinder a b T) :
    (∃ δ > 0, ∀ t ≤ δ, ∀ x, ψ (t, x) = 0) ∧ ∀ x, ψ (T, x) = 0 := by
  refine ⟨?_, fun x => ?_⟩
  · by_cases hne : (tsupport ψ).Nonempty
    · obtain ⟨z0, hz0, hmin⟩ := hc.isCompact.exists_isMinOn hne continuous_fst.continuousOn
      have hpos : 0 < z0.1 := (hs hz0).1.1
      refine ⟨z0.1 / 2, half_pos hpos, fun t ht x => ?_⟩
      refine image_eq_zero_of_notMem_tsupport fun hx => ?_
      have := hmin hx
      simp only [mem_ofPred_eq] at this
      linarith
    · refine ⟨1, one_pos, fun t _ x => image_eq_zero_of_notMem_tsupport fun hx => hne ⟨_, hx⟩⟩
  · refine image_eq_zero_of_notMem_tsupport fun hx => ?_
    have := (hs hx).1.2
    exact lt_irrefl _ this

section Forms

variable {d : RelaxedData N}

/-- `α ∈ L^{q'}` is integrable on the (finite-measure) cylinder. -/
theorem RelaxedData.IsAdmissible.integrable_alpha (hq : 1 < q)
    (hd : d.IsAdmissible a b T H uT q r) : Integrable d.α (cylMeasure a b T) :=
  hd.alpha_mem.integrable (by
    have := one_lt_conjExp hq
    exact ENNReal.one_le_ofReal.mpr this.le)

/-- **Step 1.** The inequality for `C¹` tests with compact support in the open cylinder. -/
theorem interior_smooth_of_hj (hd : d.IsAdmissible a b T H uT q r) {ψ : SpaceTime N → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ cylinder a b T)
    (hψ0 : ∀ z, 0 ≤ ψ z) :
    Integrable (fun z => H z.2 (d.g z) * ψ z) (cylMeasure a b T) ∧
    (∫ z, (d.v z * fderiv ℝ ψ z (1, 0) + H z.2 (d.g z) * ψ z) ∂(cylMeasure a b T)) ≤
      ∫ z, d.α z * ψ z ∂(cylMeasure a b T) := by
  obtain ⟨hvan, hT⟩ := vanish_of_tsupport_subset hc hs
  have h := hd.hj (TestTimeC1.ofContDiff ψ hψ hvan) hψ0
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  simp only [TestTimeC1.ofContDiff, hT, mul_zero, integral_zero, add_zero] at h2
  exact h2

/-- **Step 2.** The inequality as an order between signed measures: `(H(x,∇v) - α) dz ≤ v_t`. -/
theorem measure_form_of_hj (hT : 0 < T) (hq : 1 < q) (hd : d.IsAdmissible a b T H uT q r)
    (hH : Integrable (fun z => H z.2 (d.g z)) (cylMeasure a b T)) :
    (cylMeasure a b T).withDensityᵥ (fun z => H z.2 (d.g z) - d.α z) ≤ d.τ := by
  have hbv := hd.bv.toHasBoxBV
  have hb : Integrable (fun z => H z.2 (d.g z) - d.α z) (cylMeasure a b T) :=
    hH.sub (hd.integrable_alpha hq)
  set ν : SignedMeasure (SpaceTime N) :=
    d.τ - (cylMeasure a b T).withDensityᵥ (fun z => H z.2 (d.g z) - d.α z) with hν
  have hνvar : ν.variation (cylinder a b T)ᶜ = 0 :=
    AnalysisBase.BoundedVariation.boxBV_variation_eq_zero_of_forall ν
      (measurableSet_cylinder a b T).compl fun A hA hAS => by
        have hAd : Disjoint A (cylinder a b T) := disjoint_compl_left.mono_left hAS
        have h1 : (cylMeasure a b T) A = 0 := by
          rw [Measure.restrict_apply hA, Set.disjoint_iff_inter_eq_empty.mp hAd]
          exact measure_empty
        simp [hν, hd.bv.carried A hA hAd, withDensityᵥ_apply hb hA,
          Measure.restrict_eq_zero.mpr h1]
  have hpos := signed_nonneg_of_smooth_tests (isOpen_cylinder a b T) hνvar
    (fun ψ hψ hc hs hψ0 => by
      have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
      have hint := interior_smooth_of_hj hd hψ1 hc hs hψ0
      obtain ⟨hvan, hT0⟩ := vanish_of_tsupport_subset hc hs
      have hgreen : (∫ z, d.v z * fderiv ℝ ψ z (1, 0) ∂(cylMeasure a b T)) =
          -(∫ᵛ z, ψ z ∂•d.τ) := hbv.time_weak hψ1 (fun x => hvan.choose_spec.2 _ (by
        have := hvan.choose_spec.1; exact this.le) x) hT0
      have e1 : ∫ᵛ x, ψ x ∂•ν =
          (∫ᵛ x, ψ x ∂•d.τ) - ∫ x, ψ x * (H x.2 (d.g x) - d.α x) ∂(cylMeasure a b T) := by
        rw [hν, VectorMeasure.integral_sub_vectorMeasure
          (hψ.continuous.integrable_of_hasCompactSupport hc)
          (hψ.continuous.integrable_of_hasCompactSupport hc)]
        congr 1
        obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ.continuous
        exact AnalysisBase.BoundedVariation.boxBV_integral_withDensityᵥ_bounded hb
          hψ.continuous.aestronglyMeasurable (C := C) (Eventually.of_forall hC)
      rw [e1]
      have e2 : (∫ z, (d.v z * fderiv ℝ ψ z (1, 0) + H z.2 (d.g z) * ψ z)
          ∂(cylMeasure a b T)) = (∫ z, d.v z * fderiv ℝ ψ z (1, 0) ∂(cylMeasure a b T)) +
            ∫ z, H z.2 (d.g z) * ψ z ∂(cylMeasure a b T) :=
        integral_add (hbv.integrable_u_mul_fderiv hψ1 (1, 0)) hint.1
      have e3 : (∫ z, ψ z * (H z.2 (d.g z) - d.α z) ∂(cylMeasure a b T)) =
          (∫ z, H z.2 (d.g z) * ψ z ∂(cylMeasure a b T)) -
            ∫ z, d.α z * ψ z ∂(cylMeasure a b T) := by
        rw [← integral_sub hint.1 ?_]
        · exact integral_congr_ae (Eventually.of_forall fun z => by ring)
        · obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ.continuous
          exact (hd.integrable_alpha hq).mul_bdd hψ.continuous.aestronglyMeasurable
            (Eventually.of_forall hC) |>.congr (Eventually.of_forall fun z => by ring)
      have := hint.2
      rw [e2, hgreen] at this
      linarith)
  refine VectorMeasure.le_iff.mpr fun A hA => ?_
  have := hpos A hA
  simp only [hν, sub_apply] at this
  linarith

/-- **Step 3.** The pointwise form of the paper (item 2 of `defmfg`; `gap:measure-order`): almost
everywhere in the cylinder `-u_t^{ac} + H(x,∇v) ≤ α`, and the singular part of `v_t` with respect
to Lebesgue measure is nonnegative. -/
theorem ae_form_of_hj (hT : 0 < T) (hq : 1 < q) (hd : d.IsAdmissible a b T H uT q r)
    (hH : Integrable (fun z => H z.2 (d.g z)) (cylMeasure a b T)) :
    (∀ A, MeasurableSet A → 0 ≤ d.τ.singularPart (volume : Measure (SpaceTime N)) A) ∧
    ∀ᵐ z ∂(cylMeasure a b T), -(timeDerivAC d.τ z) + H z.2 (d.g z) ≤ d.α z := by
  have hmeas := measure_form_of_hj hT hq hd hH
  have hb : Integrable (fun z => H z.2 (d.g z) - d.α z) (cylMeasure a b T) :=
    hH.sub (hd.integrable_alpha hq)
  have hcyl := measurableSet_cylinder a b T
  set b' : SpaceTime N → ℝ := (cylinder a b T).indicator
    (fun z => H z.2 (d.g z) - d.α z) with hb'
  have hb'i : Integrable b' (volume : Measure (SpaceTime N)) :=
    (integrable_indicator_iff hcyl).mpr hb
  have hle : (volume : Measure (SpaceTime N)).withDensityᵥ b' ≤ d.τ := by
    refine VectorMeasure.le_iff.mpr fun A hA => ?_
    have h1 := VectorMeasure.le_iff.mp hmeas A hA
    rw [withDensityᵥ_apply hb hA] at h1
    rw [withDensityᵥ_apply hb'i hA, hb', setIntegral_indicator hcyl]
    rw [Measure.restrict_restrict hA] at h1
    exact h1
  obtain ⟨hsing, hae⟩ := AnalysisBase.BoundedVariation.singularPart_nonneg_and_le_rnDeriv
    d.τ hb'i hle
  refine ⟨hsing, ?_⟩
  filter_upwards [ae_restrict_mem hcyl, ae_restrict_of_ae hae] with z hz hz2
  rw [hb', indicator_of_mem hz] at hz2
  unfold timeDerivAC
  linarith

/-! ### Step 4: the terminal inequality is a consequence of `eq:distribution` -/

/-- The ramp `χ_k(t) = θ(k(t - T) + 1)`, `θ` the smooth transition: `0` for `t ≤ T - 1/k`, `1` at
`t = T`. -/
def termRamp (T : ℝ) (k : ℕ) (t : ℝ) : ℝ := Real.smoothTransition ((k : ℝ) * (t - T) + 1)

theorem contDiff_termRamp (T : ℝ) (k : ℕ) : ContDiff ℝ 1 (termRamp T k) := by
  unfold termRamp
  exact (Real.smoothTransition.contDiff.of_le (by exact_mod_cast le_top)).comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)

theorem termRamp_nonneg (T : ℝ) (k : ℕ) (t : ℝ) : 0 ≤ termRamp T k t :=
  Real.smoothTransition.nonneg _

theorem termRamp_le_one (T : ℝ) (k : ℕ) (t : ℝ) : termRamp T k t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem termRamp_self (T : ℝ) (k : ℕ) (hk : 1 ≤ k) : termRamp T k T = 1 := by
  unfold termRamp
  simp only [sub_self, mul_zero, zero_add]
  exact Real.smoothTransition.one_of_one_le le_rfl

theorem termRamp_eq_zero {T : ℝ} {k : ℕ} {t : ℝ} (h : (k : ℝ) * (t - T) + 1 ≤ 0) :
    termRamp T k t = 0 :=
  Real.smoothTransition.zero_of_nonpos h

theorem tendsto_termRamp {T t : ℝ} (ht : t < T) :
    Tendsto (fun k : ℕ => termRamp T k t) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have : ∀ᶠ k : ℕ in atTop, 1 / (T - t) < k := by
    exact (tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / (T - t)))
  filter_upwards [this] with k hk
  symm
  refine termRamp_eq_zero ?_
  have h1 : 0 < T - t := sub_pos.mpr ht
  rw [div_lt_iff₀ h1] at hk
  nlinarith

/-- The pairing with a finite signed measure carried by the cylinder tends to `0` along uniformly
bounded continuous functions that tend to `0` at every point of the cylinder. -/
theorem tendsto_integral_signed_of_cyl {τ : SignedMeasure (SpaceTime N)}
    (hτ : τ.variation (cylinder a b T)ᶜ = 0) {φ : ℕ → SpaceTime N → ℝ}
    (hcont : ∀ k, Continuous (φ k)) {C : ℝ} (hbd : ∀ k z, |φ k z| ≤ C)
    (hlim : ∀ z ∈ cylinder a b T, Tendsto (fun k => φ k z) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ᵛ z, φ k z ∂•τ) atTop (𝓝 0) := by
  set j := τ.toJordanDecomposition with hj
  have hvar : τ.variation = j.posPart + j.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  have hP : j.posPart (cylinder a b T)ᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_right le_rfl) _).trans (by rw [← hvar, hτ])) bot_le
  have hM : j.negPart (cylinder a b T)ᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_left le_rfl) _).trans (by rw [← hvar, hτ])) bot_le
  have hint : ∀ k, Integrable (φ k) τ.variation := fun k =>
    Integrable.of_bound (hcont k).aestronglyMeasurable C (Eventually.of_forall fun z => by
      simpa [Real.norm_eq_abs] using hbd k z)
  have key : ∀ ν : Measure (SpaceTime N), [IsFiniteMeasure ν] → ν (cylinder a b T)ᶜ = 0 →
      Tendsto (fun k => ∫ z, φ k z ∂ν) atTop (𝓝 0) := by
    intro ν _ hν
    have := tendsto_integral_of_dominated_convergence (μ := ν) (F := φ) (f := fun _ => (0 : ℝ))
      (fun _ => C) (fun k => (hcont k).aestronglyMeasurable) (integrable_const C)
      (fun k => Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hbd k z)
      (by
        have hae : ∀ᵐ z ∂ν, z ∈ cylinder a b T := by rw [ae_iff]; exact hν
        filter_upwards [hae] with z hz using hlim z hz)
    simpa using this
  have e : ∀ k, ∫ᵛ z, φ k z ∂•τ = (∫ z, φ k z ∂j.posPart) - ∫ z, φ k z ∂j.negPart :=
    fun k => AnalysisBase.BoundedVariation.integral_signed_eq_jordan τ (hint k)
  simp_rw [e]
  simpa using (key _ hP).sub (key _ hM)

/-- **Step 4.** The terminal inequality `v(T) ≤ u_T` for the trace follows from `eq:distribution`
(and the BV structure): test against `ψ(x) χ_k(t)` with `χ_k ↑ 1` at `t = T`, let `k → ∞`, and use
the fundamental lemma for the sign. The hypotheses are those of the class `𝒦`, minus its last
clause; `u_T` is integrable on the box (it is `C¹` on the closed box in `Hypothesis`). -/
theorem terminal_of_hj (hT : 0 < T) (hq : 1 < q)
    (hv : IsAnisoBV a b T d.v d.g d.τ d.u0 d.uEnd d.uLat)
    (hα : Integrable d.α (cylMeasure a b T))
    (hH : Integrable (fun z => H z.2 (d.g z)) (cylMeasure a b T))
    (huT : Integrable uT (boxMeasure a b))
    (hj : ∀ φ : TestTimeC1 N, (∀ z, 0 ≤ φ.toFun z) →
      Integrable (fun z => H z.2 (d.g z) * φ.toFun z) (cylMeasure a b T) ∧
      (∫ z, (d.v z * φ.dt z + H z.2 (d.g z) * φ.toFun z) ∂(cylMeasure a b T)) ≤
        (∫ z, d.α z * φ.toFun z ∂(cylMeasure a b T))
          + ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b)) :
    ∀ᵐ x ∂(boxMeasure a b), d.uEnd x ≤ uT x := by
  have hbv := hv.toHasBoxBV
  have hτvar : d.τ.variation (cylinder a b T)ᶜ = 0 := hbv.variation_compl_eq_zero
  -- the key inequality for each smooth nonnegative `ψ` with compact support in the open box
  have key : ∀ ψ : Point N → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ boxOpen a b → (∀ x, 0 ≤ ψ x) →
      (∫ x, d.uEnd x * ψ x ∂(boxMeasure a b)) ≤ ∫ x, uT x * ψ x ∂(boxMeasure a b) := by
    intro ψ hψ hc hs hψ0
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    obtain ⟨Cψ, hCψ⟩ := hc.exists_bound_of_continuous hψ.continuous
    set φ : ℕ → SpaceTime N → ℝ := fun k z => termRamp T k z.1 * ψ z.2 with hφ
    have hφd : ∀ k, ContDiff ℝ 1 (φ k) := fun k =>
      ((contDiff_termRamp T k).comp contDiff_fst).mul (hψ1.comp contDiff_snd)
    have hφb : ∀ k z, |φ k z| ≤ Cψ := by
      intro k z
      simp only [hφ, abs_mul]
      have h1 : |termRamp T k z.1| ≤ 1 := by
        rw [abs_of_nonneg (termRamp_nonneg _ _ _)]; exact termRamp_le_one _ _ _
      have h2 : |ψ z.2| ≤ Cψ := by simpa [Real.norm_eq_abs] using hCψ z.2
      calc |termRamp T k z.1| * |ψ z.2| ≤ 1 * Cψ := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = Cψ := one_mul _
    have hlim : ∀ z ∈ cylinder a b T, Tendsto (fun k => φ k z) atTop (𝓝 0) := by
      intro z hz
      simpa [hφ] using (tendsto_termRamp (T := T) (t := z.1) hz.1.2).mul_const (ψ z.2)
    -- the three error terms tend to 0
    have hA := tendsto_integral_signed_of_cyl hτvar (fun k => (hφd k).continuous) hφb hlim
    have hdom : ∀ w : SpaceTime N → ℝ, Integrable w (cylMeasure a b T) →
        Tendsto (fun k => ∫ z, w z * φ k z ∂(cylMeasure a b T)) atTop (𝓝 0) := by
      intro w hw
      have := tendsto_integral_of_dominated_convergence (μ := cylMeasure a b T)
        (F := fun k z => w z * φ k z) (f := fun _ => (0 : ℝ)) (fun z => ‖w z‖ * Cψ)
        (fun k => hw.aestronglyMeasurable.mul (hφd k).continuous.aestronglyMeasurable)
        (hw.norm.mul_const _)
        (fun k => Eventually.of_forall fun z => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hφb k z)
            (norm_nonneg _))
        (by
          have hae : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
            ae_restrict_mem (measurableSet_cylinder a b T)
          filter_upwards [hae] with z hz
          simpa using (hlim z hz).const_mul (w z))
      simpa using this
    have hB := hdom _ hH
    have hC := hdom _ hα
    -- for large `k` the inequality holds with the errors
    have hineq : ∀ᶠ k : ℕ in atTop,
        (∫ x, d.uEnd x * ψ x ∂(boxMeasure a b)) - ∫ x, uT x * ψ x ∂(boxMeasure a b) ≤
          (∫ᵛ z, φ k z ∂•d.τ) - (∫ z, H z.2 (d.g z) * φ k z ∂(cylMeasure a b T)) +
            ∫ z, d.α z * φ k z ∂(cylMeasure a b T) := by
      have hk0 : ∀ᶠ k : ℕ in atTop, 2 / T < k :=
        tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / T)
      filter_upwards [hk0, eventually_ge_atTop 1] with k hk hk1
      have hkT : 2 < k * T := by rwa [div_lt_iff₀ hT] at hk
      have hvan : ∃ δ > 0, ∀ t ≤ δ, ∀ x, φ k (t, x) = 0 := by
        refine ⟨T / 2, half_pos hT, fun t ht x => ?_⟩
        simp only [hφ]
        rw [termRamp_eq_zero, zero_mul]
        nlinarith
      have hφ0 : ∀ z, 0 ≤ φ k z := fun z => mul_nonneg (termRamp_nonneg _ _ _) (hψ0 _)
      have h := hj (TestTimeC1.ofContDiff (φ k) (hφd k) hvan) hφ0
      have e0 : ∀ x, φ k (0, x) = 0 := fun x => hvan.choose_spec.2 _
        (by have := hvan.choose_spec.1; exact this.le) x
      have eT : ∀ x, φ k (T, x) = ψ x := fun x => by
        simp [hφ, termRamp_self T k hk1]
      have hgreen : (∫ z, d.v z * fderiv ℝ (φ k) z (1, 0) ∂(cylMeasure a b T)) =
          -(∫ᵛ z, φ k z ∂•d.τ) + (∫ x, d.uEnd x * ψ x ∂(boxMeasure a b)) := by
        have := hbv.green_time (φ k) (hφd k)
        simp only [e0, eT, mul_zero, integral_zero, sub_zero] at this
        exact this
      have h2 : (∫ z, (d.v z * fderiv ℝ (φ k) z (1, 0) + H z.2 (d.g z) * φ k z)
          ∂(cylMeasure a b T)) ≤ (∫ z, d.α z * φ k z ∂(cylMeasure a b T)) +
            ∫ x, uT x * ψ x ∂(boxMeasure a b) := by
        have := h.2
        simpa only [TestTimeC1.ofContDiff, eT] using this
      have e2 : (∫ z, (d.v z * fderiv ℝ (φ k) z (1, 0) + H z.2 (d.g z) * φ k z)
          ∂(cylMeasure a b T)) = (∫ z, d.v z * fderiv ℝ (φ k) z (1, 0) ∂(cylMeasure a b T)) +
            ∫ z, H z.2 (d.g z) * φ k z ∂(cylMeasure a b T) :=
        integral_add (hbv.integrable_u_mul_fderiv (hφd k) (1, 0)) h.1
      rw [e2, hgreen] at h2
      linarith
    have hlimit : Tendsto (fun k : ℕ => (∫ᵛ z, φ k z ∂•d.τ) -
        (∫ z, H z.2 (d.g z) * φ k z ∂(cylMeasure a b T)) +
          ∫ z, d.α z * φ k z ∂(cylMeasure a b T)) atTop (𝓝 0) := by
      simpa using (hA.sub hB).add hC
    have := ge_of_tendsto hlimit hineq
    linarith
  -- fundamental lemma: the sign of `u_T - u_end`
  set f : Point N → ℝ := fun x => uT x - d.uEnd x with hf
  have hfi : Integrable f (boxMeasure a b) := huT.sub hv.integrable_uEnd
  have hnn' : ∀ A, MeasurableSet A → 0 ≤ (boxMeasure a b).withDensityᵥ f A := by
    refine signed_nonneg_of_smooth_tests (U := boxOpen a b)
      (AnalysisBase.Domains.isOpen_boxOpen a b)
      (ν := (boxMeasure a b).withDensityᵥ f) ?_ ?_
    · refine AnalysisBase.BoundedVariation.boxBV_variation_eq_zero_of_forall _
        (AnalysisBase.Domains.measurableSet_boxOpen a b).compl fun A hA hAS => ?_
      have h1 : (boxMeasure a b) A = 0 := by
        rw [Measure.restrict_apply hA]
        have : A ∩ boxOpen a b = ∅ := Set.disjoint_iff_inter_eq_empty.mp
          (disjoint_compl_left.mono_left hAS)
        rw [this]; exact measure_empty
      rw [withDensityᵥ_apply hfi hA, Measure.restrict_eq_zero.mpr h1]
      simp
    · intro ψ hψ hc hs hψ0
      obtain ⟨Cψ, hCψ⟩ := hc.exists_bound_of_continuous hψ.continuous
      rw [AnalysisBase.BoundedVariation.boxBV_integral_withDensityᵥ_bounded hfi
        hψ.continuous.aestronglyMeasurable (C := Cψ) (Eventually.of_forall hCψ)]
      have h1 := key ψ hψ hc hs hψ0
      have i1 : Integrable (fun x => d.uEnd x * ψ x) (boxMeasure a b) :=
        hv.integrable_uEnd.mul_bdd hψ.continuous.aestronglyMeasurable (Eventually.of_forall hCψ)
      have i2 : Integrable (fun x => uT x * ψ x) (boxMeasure a b) :=
        huT.mul_bdd hψ.continuous.aestronglyMeasurable (Eventually.of_forall hCψ)
      have e : (∫ x, ψ x * f x ∂(boxMeasure a b)) =
          (∫ x, uT x * ψ x ∂(boxMeasure a b)) - ∫ x, d.uEnd x * ψ x ∂(boxMeasure a b) := by
        rw [← integral_sub i2 i1]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hf]; ring)
      rw [e]; linarith
  have hnn : 0 ≤ (boxMeasure a b).withDensityᵥ f :=
    VectorMeasure.le_iff.mpr fun A hA => by simpa using hnn' A hA
  have := AnalysisBase.Lp.TestPositivity.ae_nonneg_of_withDensityᵥ_nonneg hfi hnn
  filter_upwards [this] with x hx
  simp only [hf] at hx
  linarith

end Forms

end GomesRicciardiChallenge
end
