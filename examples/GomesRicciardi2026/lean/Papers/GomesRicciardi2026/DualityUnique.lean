/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityPair

/-!
# `dualityB`: uniqueness of the minimizer of `𝓜` (paper 1270–1288)

Record: `docs/proposals/GR-DUALITY-2.md`. The paper's proof is the strict convexity of the
combined action along a segment of admissible pairs. Steps, in the paper's order:

* `isAdmissible_combo`: `𝓜` (the set `IsAdmissible`) is convex (1272: "`(m^s,w^s) ∈ 𝓜`");
* `Fcut_strictConvexOn`, `Lcut_strictConvexOn`: strict convexity of `F` on `[0,∞)` and of
  `L(x,·)` (`rem21`, `lem:strictHstar`);
* `action_lower_bound`: a constant lower bound of the action density (needed by the library's
  strict-convexity theorem, and missing in the paper);
* `terminalPairing_combo`: the term with `u_T` is affine (1273: "the linearity of the terms
  involving `u_T`");
* `dualityB`: two minimizers of `𝓜` of finite value coincide almost everywhere.

The theorem is *independent* of the duality (it uses only `Hypothesis`): it does not need `m₀`
bounded.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

instance (a b : Point N) (T : ℝ) : IsFiniteMeasure (cylMeasure a b T) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (cylinder_subset_closedCylinder a b T))
      (isCompact_closedCylinder a b T).measure_lt_top⟩

/-! ### Lipschitz tests have bounded gradient -/

theorem TestLip.exists_bound (ξ : TestLip N a b T) :
    ∃ K : ℝ, ∀ z ∈ cylinder a b T, ‖fderiv ℝ ξ.toFun z‖ ≤ K := by
  obtain ⟨K, hK⟩ := ξ.lipschitz
  refine ⟨K, fun z hz => ?_⟩
  have hn : closedCylinder a b T ∈ 𝓝 z := by
    refine mem_of_superset ((isOpen_cylinder a b T).mem_nhds hz)
      (cylinder_subset_closedCylinder a b T)
  exact norm_fderiv_le_of_lipschitzOn ℝ hn hK

theorem TestLip.integrable_pairing (ξ : TestLip N a b T) {m : SpaceTime N → ℝ}
    {w : SpaceTime N → Point N} (hmI : Integrable m (cylMeasure a b T))
    (hwI : ∀ i, Integrable (fun z => w z i) (cylMeasure a b T)) :
    Integrable (fun z => m z * ξ.timeDeriv z + w z ⬝ ξ.spaceGrad z) (cylMeasure a b T) := by
  obtain ⟨K, hK⟩ := ξ.exists_bound
  have hae : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_cylinder a b T)
  refine Integrable.add ?_ ?_
  · refine hmI.mul_bdd (c := K)
      ((measurable_fderiv_apply_const ℝ ξ.toFun (1, 0)).aestronglyMeasurable) ?_
    filter_upwards [hae] with z hz
    calc ‖ξ.timeDeriv z‖ ≤ ‖fderiv ℝ ξ.toFun z‖ * ‖((1 : ℝ), (0 : Point N))‖ :=
          (fderiv ℝ ξ.toFun z).le_opNorm _
      _ ≤ K * 1 := mul_le_mul (hK z hz) norm_unit_time_le (norm_nonneg _)
          ((norm_nonneg _).trans (hK z hz))
      _ = K := mul_one _
  · unfold dotProduct
    refine integrable_finsetSum _ fun i _ => ?_
    refine (hwI i).mul_bdd (c := K)
      ((measurable_fderiv_apply_const ℝ ξ.toFun (0, Pi.single i 1)).aestronglyMeasurable) ?_
    filter_upwards [hae] with z hz
    calc ‖ξ.spaceGrad z i‖ ≤ ‖fderiv ℝ ξ.toFun z‖ * ‖((0 : ℝ), (Pi.single i 1 : Point N))‖ :=
          (fderiv ℝ ξ.toFun z).le_opNorm _
      _ ≤ K * 1 := mul_le_mul (hK z hz) (norm_unit_space_le i) (norm_nonneg _)
          ((norm_nonneg _).trans (hK z hz))
      _ = K := mul_one _

/-! ### Convexity of `𝓜` -/

theorem isAdmissible_combo {m₀' m₁ : SpaceTime N → ℝ} {w₀ w₁ : SpaceTime N → Point N}
    (h0 : IsAdmissible a b T m0 j m₀' w₀) (h1 : IsAdmissible a b T m0 j m₁ w₁) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsAdmissible a b T m0 j (fun z => (1 - t) * m₀' z + t * m₁ z)
      (fun z => (1 - t) • w₀ z + t • w₁ z) := by
  have hm : Integrable (fun z => (1 - t) * m₀' z + t * m₁ z) (cylMeasure a b T) :=
    (h0.integrable_m.const_mul _).add (h1.integrable_m.const_mul _)
  have hw : ∀ i, Integrable (fun z => ((1 - t) • w₀ z + t • w₁ z) i) (cylMeasure a b T) :=
    fun i => by
      have := ((h0.integrable_w i).const_mul (1 - t)).add ((h1.integrable_w i).const_mul t)
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp
  refine ⟨hm, hw, ?_, fun ξ => ?_⟩
  · filter_upwards [h0.nonneg_m, h1.nonneg_m] with z a1 a2
    have : 0 ≤ 1 - t := by linarith
    positivity
  · have e0 := h0.equation ξ
    have e1 := h1.equation ξ
    have i0 := ξ.integrable_pairing h0.integrable_m h0.integrable_w
    have i1 := ξ.integrable_pairing h1.integrable_m h1.integrable_w
    have hpt : ∀ z, ((1 - t) * m₀' z + t * m₁ z) * ξ.timeDeriv z +
        ((1 - t) • w₀ z + t • w₁ z) ⬝ ξ.spaceGrad z =
        (1 - t) * (m₀' z * ξ.timeDeriv z + w₀ z ⬝ ξ.spaceGrad z) +
          t * (m₁ z * ξ.timeDeriv z + w₁ z ⬝ ξ.spaceGrad z) := by
      intro z
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hpt]
    rw [integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
    linear_combination (1 - t) * e0 + t * e1

/-! ### Strict convexity -/

section Strict

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)

include hp

theorem Fcut_strictConvexOn {z : SpaceTime N} (hz : z ∈ cylinder a b T) :
    StrictConvexOn ℝ (Ici 0) (Fcut a b T f z) := by
  obtain ⟨K, hK, hKb⟩ := Fprim_growth hp
  have h := (hKb z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2).1
  refine h.congr fun s hs => ?_
  simp [Fcut, hz, max_eq_left (mem_Ici.mp hs)]

theorem Lcut_strictConvexOn {z : SpaceTime N} (hz : z ∈ cylinder a b T) :
    StrictConvexOn ℝ univ (Lcut a b H z) := by
  have h := Hstar_strictConvexOn hp hz.2
  let e : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] Point N :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).trans (LinearEquiv.neg ℝ)
  have := strictConvexOn_comp_linearEquiv e h
  convert this using 1
  funext v
  simp [Lcut, LagE, hz.2, e]

/-- A constant lower bound of the action density: `F(m) + m L(w/m) ≥ -K` (what the library's
strict-convexity theorem needs; the paper does not state it). -/
theorem action_lower_bound : ∃ K : ℝ, ∀ᵐ z ∂(cylMeasure a b T), ∀ y : ℝ × EuclideanSpace ℝ (Fin N),
    ((-K : ℝ) : EReal) ≤ (Fcut a b T f z y.1 : EReal) + perspective (Lcut a b H z) y := by
  obtain ⟨K1, hK1, hK1b⟩ := Fprim_growth hp
  obtain ⟨K2, hK2, hK2b⟩ := Hstar_growth_bddAbove hp
  have hKc : 0 < max K1 K2 := lt_max_of_lt_left hK1
  obtain ⟨K, hK0, hK⟩ := action_pointwise_lower_bound (E := EuclideanSpace ℝ (Fin N))
    (C := max K1 K2) (q := q) (ρ := conjExp r) hKc hp.q_gt
  refine ⟨K, ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz y
  have hF : ∀ s : ℝ, 0 ≤ s → (max K1 K2)⁻¹ * s ^ q - max K1 K2 ≤ Fcut a b T f z s := by
    intro s hs
    have h := ((hK1b z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2).2 s hs).2.1
    have h1 : (max K1 K2)⁻¹ ≤ K1⁻¹ := inv_anti₀ hK1 (le_max_left _ _)
    have h2 : 0 ≤ s ^ q := Real.rpow_nonneg hs q
    have := mul_le_mul_of_nonneg_right h1 h2
    have e : Fcut a b T f z s = Fprim f z.1 z.2 s := by simp [Fcut, hz, max_eq_left hs]
    rw [e]
    linarith [le_max_left K1 K2]
  have hL : ∀ v : EuclideanSpace ℝ (Fin N),
      (max K1 K2)⁻¹ * ‖v‖ ^ conjExp r - max K1 K2 ≤ Lcut a b H z v := by
    intro v
    have h := (hK2b z.2 hz.2 (-(WithLp.ofLp v))).2.1
    have hn : vnorm (-(WithLp.ofLp v)) = ‖v‖ := by
      rw [vnorm_eq_norm]
      have : toE (-(WithLp.ofLp v)) = -v := by ext; simp [toE]
      rw [this, norm_neg]
    rw [hn] at h
    have h1 : (max K1 K2)⁻¹ ≤ K2⁻¹ := inv_anti₀ hK2 (le_max_right _ _)
    have h2 : 0 ≤ ‖v‖ ^ conjExp r := Real.rpow_nonneg (norm_nonneg _) _
    have := mul_le_mul_of_nonneg_right h1 h2
    simp only [Lcut, hz.2, ite_true, LagE]
    linarith [le_max_right K1 K2]
  by_cases hfin : perspective (Lcut a b H z) y < ⊤
  · have hy := (perspective_lt_top_iff _ y).mp hfin
    have hy' : 0 ≤ y.1 ∧ (y.1 = 0 → y.2 = 0) := by
      rcases hy with h | h
      · exact ⟨h.le, fun h' => absurd h' h.ne'⟩
      · exact ⟨by simp [h], fun _ => by simp [h]⟩
    have := hK (Fcut a b T f z) (Lcut a b H z) hF hL y.1 y.2 hy'.1 hy'.2
    refine le_trans ?_ this
    rw [EReal.coe_le_coe_iff]
    have h1 : 0 ≤ (1 / (2 * max K1 K2)) * y.1 ^ q := by
      have := Real.rpow_nonneg hy'.1 q
      positivity
    have h2 : 0 ≤ (max K1 K2)⁻¹ * (if 0 < y.1 then ‖y.2‖ ^ conjExp r / y.1 ^ (conjExp r - 1)
        else 0) := by
      split_ifs with hpos
      · have := Real.rpow_nonneg (norm_nonneg y.2) (conjExp r)
        have := Real.rpow_nonneg hy'.1 (conjExp r - 1)
        positivity
      · simp
    linarith
  · have : perspective (Lcut a b H z) y = ⊤ := not_lt_top_iff.mp hfin
    rw [this]
    simp

theorem erealIntegral_actionDens_eq_cut {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z) :
    erealIntegral (cylMeasure a b T) (fun z => actionDens f H z (m z) (w z)) =
      erealIntegral (cylMeasure a b T) (fun z =>
        (Fcut a b T f z (m z) : EReal) + perspective (Lcut a b H z) (m z, toE (w z))) := by
  refine erealIntegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T), hm0] with z hz hmz
  have h1 : Fcut a b T f z (m z) = Fprim f z.1 z.2 (m z) := by
    simp [Fcut, hz, max_eq_left hmz]
  have h2 : Lcut a b H z = LagE H z.2 := by
    funext v; simp [Lcut, hz.2]
  simp only [actionDens, h1, h2]

theorem integrable_dot_grad {w : SpaceTime N → Point N}
    (hwI : ∀ i, Integrable (fun z => w z i) (cylMeasure a b T)) :
    Integrable (fun z => w z ⬝ gradField uT z.2) (cylMeasure a b T) := by
  obtain ⟨x₀, -, -, hg⟩ := exists_terminalDatum hp
  have := integrable_pairing (m := fun _ => (0 : ℝ)) (integrable_zero _ _ _) hwI x₀
  refine this.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
  simp [hg z hz]

/-- The term of `𝓜` with `u_T` is affine in `w` (paper 1273). -/
theorem terminalPairing_combo {w₀ w₁ : SpaceTime N → Point N}
    (h0 : ∀ i, Integrable (fun z => w₀ z i) (cylMeasure a b T))
    (h1 : ∀ i, Integrable (fun z => w₁ z i) (cylMeasure a b T)) (t : ℝ) :
    terminalPairing a b T m0 j uT (fun z => (1 - t) • w₀ z + t • w₁ z) =
      (1 - t) * terminalPairing a b T m0 j uT w₀ + t * terminalPairing a b T m0 j uT w₁ := by
  have I0 := integrable_dot_grad hp h0
  have I1 := integrable_dot_grad hp h1
  unfold terminalPairing
  have e : (∫ z, ((1 - t) • w₀ z + t • w₁ z) ⬝ gradField uT z.2 ∂(cylMeasure a b T)) =
      (1 - t) * ∫ z, w₀ z ⬝ gradField uT z.2 ∂(cylMeasure a b T) +
        t * ∫ z, w₁ z ⬝ gradField uT z.2 ∂(cylMeasure a b T) := by
    simp_rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [integral_add (I0.const_mul _) (I1.const_mul _), integral_const_mul, integral_const_mul]
  rw [e]
  ring

omit hp in
theorem aestronglyMeasurable_toE {w : SpaceTime N → Point N}
    (hwI : ∀ i, Integrable (fun z => w z i) (cylMeasure a b T)) :
    AEStronglyMeasurable (fun z => toE (w z)) (cylMeasure a b T) := by
  have : AEMeasurable w (cylMeasure a b T) :=
    aemeasurable_pi_iff.mpr fun i => (hwI i).aemeasurable
  exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable this.aestronglyMeasurable

/-- **`dualityB`** (paper 1270–1288): two minimizers of `𝓜` over `𝓜` of finite value are equal
almost everywhere. The proof is the paper's: `𝓜` is convex, the action is strictly convex along
the segment (the library's `action_strict_integral`), so the midpoint would beat the minimum. -/
theorem dualityB {m₀' m₁ : SpaceTime N → ℝ} {w₀ w₁ : SpaceTime N → Point N}
    (h0 : IsAdmissible a b T m0 j m₀' w₀) (h1 : IsAdmissible a b T m0 j m₁ w₁)
    (hmin0 : ∀ m w, IsAdmissible a b T m0 j m w →
      actionM a b T f H m0 j uT m₀' w₀ ≤ actionM a b T f H m0 j uT m w)
    (hmin1 : ∀ m w, IsAdmissible a b T m0 j m w →
      actionM a b T f H m0 j uT m₁ w₁ ≤ actionM a b T f H m0 j uT m w)
    (hfin : actionM a b T f H m0 j uT m₀' w₀ < ⊤) :
    m₀' =ᵐ[cylMeasure a b T] m₁ ∧ ∀ᵐ z ∂(cylMeasure a b T), w₀ z = w₁ z := by
  classical
  by_contra hne
  set μ := cylMeasure a b T with hμ
  have hval : actionM a b T f H m0 j uT m₀' w₀ = actionM a b T f H m0 j uT m₁ w₁ :=
    le_antisymm (hmin0 _ _ h1) (hmin1 _ _ h0)
  obtain ⟨K, hK⟩ := action_lower_bound hp (T := T)
  let D : (SpaceTime N → ℝ) → (SpaceTime N → Point N) → EReal := fun m w =>
    erealIntegral μ (fun z => (Fcut a b T f z (m z) : EReal) +
      perspective (Lcut a b H z) (m z, toE (w z)))
  have hD : ∀ m w, IsAdmissible a b T m0 j m w →
      actionM a b T f H m0 j uT m w = D m w + ((terminalPairing a b T m0 j uT w : ℝ) : EReal) := by
    intro m w hm
    unfold actionM
    rw [erealIntegral_actionDens_eq_cut hp hm.nonneg_m]
  have hDbot : ∀ m w, D m w ≠ ⊥ := by
    intro m w
    have hle : erealIntegral μ (fun _ => ((-K : ℝ) : EReal)) ≤ D m w :=
      erealIntegral_mono_ae (hK.mono fun z hz => hz (m z, toE (w z)))
    rw [erealIntegral_coe_eq _ (integrable_const _)] at hle
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
  have hDtop : ∀ m w, IsAdmissible a b T m0 j m w →
      actionM a b T f H m0 j uT m w < ⊤ → D m w < ⊤ := by
    intro m w hm hlt
    rw [hD m w hm] at hlt
    by_contra hcon
    have : D m w = ⊤ := not_lt_top_iff.mp hcon
    rw [this] at hlt
    simp at hlt
  have hfin1 : actionM a b T f H m0 j uT m₁ w₁ < ⊤ := hval ▸ hfin
  have hD0 := hDtop _ _ h0 hfin
  have hD1 := hDtop _ _ h1 hfin1
  obtain ⟨d₀, hd₀⟩ : ∃ d : ℝ, D m₀' w₀ = (d : EReal) :=
    ⟨_, (EReal.coe_toReal hD0.ne (hDbot _ _)).symm⟩
  obtain ⟨d₁, hd₁⟩ : ∃ d : ℝ, D m₁ w₁ = (d : EReal) :=
    ⟨_, (EReal.coe_toReal hD1.ne (hDbot _ _)).symm⟩
  have hhalf0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hmid := isAdmissible_combo h0 h1 hhalf0 hhalf1
  have hne' : ¬ ∀ᵐ x ∂μ, m₀' x = m₁ x ∧ toE (w₀ x) = toE (w₁ x) := by
    intro h
    apply hne
    refine ⟨h.mono fun x hx => hx.1, h.mono fun x hx => toE_injective hx.2⟩
  have hstrict := action_strict_integral μ (Fcut a b T f) (Lcut a b H) (Fcut_measurable hp)
    (Lcut_measurable hp)
    ((ae_restrict_mem (measurableSet_cylinder a b T)).mono fun z hz => Fcut_strictConvexOn hp hz)
    ((ae_restrict_mem (measurableSet_cylinder a b T)).mono fun z hz => Lcut_strictConvexOn hp hz)
    (fun _ => -K) (integrable_const _) hK m₀' m₁ (fun z => toE (w₀ z)) (fun z => toE (w₁ z))
    h0.integrable_m.aestronglyMeasurable h1.integrable_m.aestronglyMeasurable
    (aestronglyMeasurable_toE h0.integrable_w) (aestronglyMeasurable_toE h1.integrable_w)
    (by simpa [D] using hD0) (by simpa [D] using hD1) hne' (1 / 2) (by norm_num) (by norm_num)
  have hcomb : ∀ z, toE ((1 - (1 / 2 : ℝ)) • w₀ z + (1 / 2 : ℝ) • w₁ z) =
      (1 - (1 / 2 : ℝ)) • toE (w₀ z) + (1 / 2 : ℝ) • toE (w₁ z) := fun z => by
    ext; simp [toE]
  have hDmid : D (fun z => (1 - (1 / 2 : ℝ)) * m₀' z + (1 / 2 : ℝ) * m₁ z)
      (fun z => (1 - (1 / 2 : ℝ)) • w₀ z + (1 / 2 : ℝ) • w₁ z) <
      (((1 - (1 / 2 : ℝ)) * d₀ + (1 / 2 : ℝ) * d₁ : ℝ) : EReal) := by
    have e : D (fun z => (1 - (1 / 2 : ℝ)) * m₀' z + (1 / 2 : ℝ) * m₁ z)
        (fun z => (1 - (1 / 2 : ℝ)) • w₀ z + (1 / 2 : ℝ) • w₁ z) =
        erealIntegral μ (fun x => (Fcut a b T f x ((1 - (1 / 2 : ℝ)) * m₀' x + (1 / 2 : ℝ) * m₁ x) :
          EReal) + perspective (Lcut a b H x) ((1 - (1 / 2 : ℝ)) * m₀' x + (1 / 2 : ℝ) * m₁ x,
          (1 - (1 / 2 : ℝ)) • toE (w₀ x) + (1 / 2 : ℝ) • toE (w₁ x))) := by
      simp only [D, hcomb]
    have e0 : (erealIntegral μ (fun x => (Fcut a b T f x (m₀' x) : EReal) +
        perspective (Lcut a b H x) (m₀' x, toE (w₀ x)))).toReal = d₀ := by
      have : D m₀' w₀ = (d₀ : EReal) := hd₀
      simp only [D] at this
      rw [this, EReal.toReal_coe]
    have e1 : (erealIntegral μ (fun x => (Fcut a b T f x (m₁ x) : EReal) +
        perspective (Lcut a b H x) (m₁ x, toE (w₁ x)))).toReal = d₁ := by
      have : D m₁ w₁ = (d₁ : EReal) := hd₁
      simp only [D] at this
      rw [this, EReal.toReal_coe]
    beta_reduce at hstrict
    rw [e0, e1] at hstrict
    rw [e]
    exact hstrict
  have hTP := terminalPairing_combo hp h0.integrable_w h1.integrable_w (1 / 2)
  have hv0 := hD _ _ h0
  have hv1 := hD _ _ h1
  rw [hd₀] at hv0
  rw [hd₁] at hv1
  have hreal : d₀ + terminalPairing a b T m0 j uT w₀ = d₁ + terminalPairing a b T m0 j uT w₁ := by
    rw [hv0, hv1, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hval
    exact hval
  have hlt : actionM a b T f H m0 j uT (fun z => (1 - (1 / 2 : ℝ)) * m₀' z + (1 / 2 : ℝ) * m₁ z)
      (fun z => (1 - (1 / 2 : ℝ)) • w₀ z + (1 / 2 : ℝ) • w₁ z) <
      ((d₀ + terminalPairing a b T m0 j uT w₀ : ℝ) : EReal) := by
    rw [hD _ _ hmid, hTP]
    have := EReal.add_lt_add_right_coe hDmid
      ((1 - (1 / 2 : ℝ)) * terminalPairing a b T m0 j uT w₀ +
        (1 / 2 : ℝ) * terminalPairing a b T m0 j uT w₁)
    refine lt_of_lt_of_eq this ?_
    rw [← EReal.coe_add]
    congr 1
    linarith
  have hge := hmin0 _ _ hmid
  rw [hv0, ← EReal.coe_add] at hge
  exact absurd (lt_of_le_of_lt hge hlt) (lt_irrefl _)

end Strict

end GomesRicciardiChallenge
end
