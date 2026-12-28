/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Nemytskii
import Papers.AlmadehBakaryanGomesUcer2026.Existence.OperatorBounds

/-!
# Hemicontinuity of the regularized operator `A_ε`

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, Proposition 3.16
(`hemicontinuity`, lines 1173-1181): `A_ε` is hemicontinuous on `M₀⁺`.

## Statement

For `hH : HypothesisH H DpH`, `hdata : HypothesisData m₀ mT`, `hg : HypothesisLGrowth H`,
`hq : hg.l + 1 ≤ q` and `ε > 0`, for every set `D ⊆ W` (in particular `D = M₀⁺`),
`isHemicontinuousOperator_regOperator` says `IsHemicontinuousOperator D (regOperator … ε)` in the
sense of `AnalysisBase.Monotone`; `isHemicontinuousOperator_regOperator_admissibleSet` is the case
`D = M₀⁺ = admissibleSet T hT (ENNReal.ofReal q) m₀ mT`.

## Proof

`A_ε = 𝒜_F̃ + 𝒜_g + 𝒜_reg` (`Split_operator`).
* The regularizing part is `RectW1p0.isHemicontinuousOperator_regularizer`.
* The ranking part and the perspective part: for every `ζ ∈ W` the maps
  `w ↦ ∫ F̃_j(·, w_t, w_x + ε) ζ_t`, `w ↦ ∫ F̃_m(·, w_t, w_x + ε) ζ_x` and `w ↦ ∫ (w + φ⁰) ζ_x` are
  continuous on all of `W` (`hemi_continuous_Gj_pairing`, `hemi_continuous_Gm_pairing`,
  `hemi_continuous_rank_pairing`). The first two follow from Krasnosel'skii's theorem
  `AnalysisBase.Lp.tendsto_nemytskii` for the Carathéodory functions `G_j`, `G_m`, which grow like
  `K + C ‖(a, b)‖^{q-1}` (`hemi_growth`, from the growth bounds `abs_Gj_le`, `abs_Gm_le`
  of `Existence.OperatorBounds`) with `q - 1 = q / q'`.
  Composing with the continuous segment `t ↦ (1 - t) u + t v` gives the claim.

The paper argues by dominated convergence along each segment, with the dominating function from
the bounds applied to `|w_t| + |z_t|`; here the same bounds feed the library's Nemytskii theorem,
which proves convergence along every norm-convergent sequence in `W`, a stronger statement.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev
open scoped ENNReal

namespace RankingMFPChallenge.Existence

/-! ## 1. Convergence of pairings -/

/-- If `g_n → g₀` in `L^{q'}` (in the sense of `eLpNorm`), then `∫ g_n f → ∫ g₀ f` for every
`f ∈ L^q`. -/
theorem hemi_tendsto_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q) {g : ℕ → α → ℝ} {g₀ : α → ℝ}
    (hg : ∀ n, MemLp (g n) (ENNReal.ofReal (Real.conjExponent q)) μ)
    (hg₀ : MemLp g₀ (ENNReal.ofReal (Real.conjExponent q)) μ)
    (hlim : Tendsto (fun n => eLpNorm (g n - g₀) (ENNReal.ofReal (Real.conjExponent q)) μ)
      atTop (𝓝 0))
    (f : Lp ℝ (ENNReal.ofReal q) μ) :
    Tendsto (fun n => ∫ x, g n x * f x ∂μ) atTop (𝓝 (∫ x, g₀ x * f x ∂μ)) := by
  have hpq := Real.HolderConjugate.conjExponent hq
  letI : Fact (1 ≤ ENNReal.ofReal (Real.conjExponent q)) :=
    ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  letI : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent q)) (ENNReal.ofReal q) :=
    hpq.symm.ennrealOfReal
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop) (fun n => g n) hg g₀ hg₀).mpr hlim
  have hpair : ∀ h : α → ℝ, ∀ hh : MemLp h (ENNReal.ofReal (Real.conjExponent q)) μ,
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.ofReal (Real.conjExponent q))
        (ENNReal.ofReal q) (hh.toLp h) f = ∫ x, h x * f x ∂μ := by
    intro h hh
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hh.coeFn_toLp] with x hx
    simp [hx]
  have hcont : Continuous (fun u : Lp ℝ (ENNReal.ofReal (Real.conjExponent q)) μ =>
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.ofReal (Real.conjExponent q))
        (ENNReal.ofReal q) u f) :=
    ((ContinuousLinearMap.apply ℝ ℝ f).comp
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.ofReal (Real.conjExponent q))
        (ENNReal.ofReal q))).continuous
  have h2 := (hcont.tendsto _).comp h1
  rw [← hpair g₀ hg₀]
  exact h2.congr (fun n => hpair _ (hg n))

/-! ## 2. Growth of the coefficients -/

/-- The elementary estimate behind the growth bound:
`c ((|a| + M)/ε)^p + c ≤ K + C y^{q-1}` for `|a| ≤ y`, when `0 ≤ p ≤ q - 1`. -/
theorem hemi_growth_real {c p q ε M a y : ℝ} (hc : 0 ≤ c) (hp0 : 0 ≤ p) (hpq : p ≤ q - 1)
    (hε : 0 < ε) (hM : 0 ≤ M) (hay : |a| ≤ y) :
    c * ((|a| + M) / ε) ^ p + c ≤
      (c * 2 ^ p / ε ^ p + c * 2 ^ p * (M / ε) ^ p + c) + (c * 2 ^ p / ε ^ p) * y ^ (q - 1) := by
  have hq0 : 0 ≤ q - 1 := le_trans hp0 hpq
  have h4 : |a| ^ p ≤ 1 + y ^ (q - 1) :=
    (rpow_le_one_add_rpow (abs_nonneg a) hp0 hpq).trans
      (by linarith [Real.rpow_le_rpow (abs_nonneg a) hay hq0])
  have h2 := rpow_add_le (x := |a| / ε) (y := M / ε) (p := p) (by positivity) (by positivity) hp0
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  have h3 : ((|a| + M) / ε) ^ p ≤ 2 ^ p * ((1 + y ^ (q - 1)) / ε ^ p + (M / ε) ^ p) := by
    rw [add_div]
    refine h2.trans ?_
    rw [Real.div_rpow (abs_nonneg a) hε.le]
    have h5 : |a| ^ p / ε ^ p ≤ (1 + y ^ (q - 1)) / ε ^ p :=
      div_le_div_of_nonneg_right h4 hεp.le
    have h6 : (0 : ℝ) ≤ 2 ^ p := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h6
  have h7 := mul_le_mul_of_nonneg_left h3 hc
  calc c * ((|a| + M) / ε) ^ p + c ≤ c * (2 ^ p * ((1 + y ^ (q - 1)) / ε ^ p + (M / ε) ^ p)) + c :=
        by linarith
    _ = _ := by ring

/-- **Growth of the coefficients.** If `|G(z, a, b)| ≤ c (|a + φ⁰_t(z)|/ε)^p + c` on `Ω̄` with
`0 ≤ p ≤ q - 1`, then `|G(z, v₁, v₂)| ≤ K + C ‖v‖^{q-1}` for almost every `z ∈ Ω` and all
`v ∈ ℝ²`, with `φ⁰_t` bounded on `Ω̄`. -/
theorem hemi_growth {m₀ mT : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hdata : HypothesisData m₀ mT)
    {G : SpaceTime → ℝ → ℝ → ℝ} {c p q ε : ℝ} (hc : 0 ≤ c) (hp0 : 0 ≤ p) (hpq : p ≤ q - 1)
    (hε : 0 < ε)
    (hG : ∀ z : SpaceTime, z.2 ∈ Icc (0 : ℝ) 1 → ∀ a b : ℝ,
      |G z a b| ≤ c * (|a + partialT T (phi0 T m₀ mT) z| / ε) ^ p + c) :
    ∃ K C : ℝ, ∀ᵐ z ∂(rectMeasure 0 T 0 1), ∀ v : ℝ × ℝ,
      |G z v.1 v.2| ≤ K + C * ‖v‖ ^ (q - 1) := by
  have hcomp : IsCompact (closedRect T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn (continuousOn_partialT_phi0 hT hdata)
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : openRect T ⊆ closedRect T := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  refine ⟨c * 2 ^ p / ε ^ p + c * 2 ^ p * (|M₀| / ε) ^ p + c, c * 2 ^ p / ε ^ p, ?_⟩
  refine ae_restrict_of_forall_mem hopen fun z hz v => ?_
  have h1 := hG z (Ioo_subset_Icc_self hz.2) v.1 v.2
  have h2 : |v.1 + partialT T (phi0 T m₀ mT) z| ≤ |v.1| + |M₀| := by
    have h3 : |partialT T (phi0 T m₀ mT) z| ≤ |M₀| := by
      have := hM₀ z (hsub hz)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    calc |v.1 + partialT T (phi0 T m₀ mT) z| ≤ |v.1| + |partialT T (phi0 T m₀ mT) z| :=
          abs_add_le _ _
      _ ≤ |v.1| + |M₀| := by linarith
  have h4 : c * (|v.1 + partialT T (phi0 T m₀ mT) z| / ε) ^ p ≤
      c * ((|v.1| + |M₀|) / ε) ^ p :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right h2 hε.le) hp0) hc
  have h5 := hemi_growth_real (c := c) (p := p) (q := q) (ε := ε) (M := |M₀|) (a := v.1)
    (y := ‖v‖) hc hp0 hpq hε (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_fst_le v)
  linarith

/-! ## 3. Convergence of the coefficients in `L^{q'}` -/

section Nemytskii

variable {T : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- `(w_t, w_x) ∈ L^q(Ω; ℝ²)`. -/
theorem hemi_memLp_pair (hT : 0 < T) (w : W hT (ENNReal.ofReal q)) :
    MemLp (fun z => (Wt hT q w z, Wx hT q w z)) (ENNReal.ofReal q) (rectMeasure 0 T 0 1) := by
  have h1 := (Lp.memLp (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1)
    (ENNReal.ofReal q) w)).norm
  have h2 := (Lp.memLp (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1)
    (ENNReal.ofReal q) w)).norm
  refine (h1.add h2).mono' ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _))
    (Eventually.of_forall fun z => ?_)
  show ‖((Wt hT q w z, Wx hT q w z) : ℝ × ℝ)‖ ≤ ‖Wt hT q w z‖ + ‖Wx hT q w z‖
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- If `w_n → w` in `W`, then `(∂_t w_n, ∂_x w_n) → (∂_t w, ∂_x w)` in `L^q(Ω; ℝ²)`. -/
theorem hemi_tendsto_pair (hT : 0 < T) {wn : ℕ → W hT (ENNReal.ofReal q)}
    {w : W hT (ENNReal.ofReal q)} (hw : Tendsto wn atTop (𝓝 w)) :
    Tendsto (fun n => eLpNorm ((fun z => (Wt hT q (wn n) z, Wx hT q (wn n) z)) -
      (fun z => (Wt hT q w z, Wx hT q w z))) (ENNReal.ofReal q) (rectMeasure 0 T 0 1))
      atTop (𝓝 0) := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := Fact.out
  have h1 : Tendsto (fun n => eLpNorm (⇑(RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1)
        (ENNReal.ofReal q) (wn n)) - ⇑(RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1)
        (ENNReal.ofReal q) w)) (ENNReal.ofReal q) (rectMeasure 0 T 0 1)) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => RectW1p0.derivFstMap hT
      (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) (wn n))
      (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w)).mp
      (((RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1)
        (ENNReal.ofReal q)).continuous.tendsto w).comp hw)
  have h2 : Tendsto (fun n => eLpNorm (⇑(RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1)
        (ENNReal.ofReal q) (wn n)) - ⇑(RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1)
        (ENNReal.ofReal q) w)) (ENNReal.ofReal q) (rectMeasure 0 T 0 1)) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => RectW1p0.derivSndMap hT
      (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) (wn n))
      (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w)).mp
      (((RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1)
        (ENNReal.ofReal q)).continuous.tendsto w).comp hw)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => zero_le) (fun n => ?_)
  have hA := ((Lp.aestronglyMeasurable (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1)
    (ENNReal.ofReal q) (wn n))).sub (Lp.aestronglyMeasurable (RectW1p0.derivFstMap hT
    (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w)))
  have hB := ((Lp.aestronglyMeasurable (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1)
    (ENNReal.ofReal q) (wn n))).sub (Lp.aestronglyMeasurable (RectW1p0.derivSndMap hT
    (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w)))
  have hU : AEStronglyMeasurable ((fun z => (Wt hT q (wn n) z, Wx hT q (wn n) z)) -
      (fun z => (Wt hT q w z, Wx hT q w z))) (rectMeasure 0 T 0 1) :=
    (((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _)).sub
      ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _)))
  calc eLpNorm ((fun z => (Wt hT q (wn n) z, Wx hT q (wn n) z)) -
        (fun z => (Wt hT q w z, Wx hT q w z))) (ENNReal.ofReal q) (rectMeasure 0 T 0 1)
      ≤ eLpNorm (fun z => ‖Wt hT q (wn n) z - Wt hT q w z‖ + ‖Wx hT q (wn n) z - Wx hT q w z‖)
        (ENNReal.ofReal q) (rectMeasure 0 T 0 1) := by
        refine eLpNorm_mono_real hU (fun z => ?_)
        show ‖((Wt hT q (wn n) z - Wt hT q w z, Wx hT q (wn n) z - Wx hT q w z) : ℝ × ℝ)‖ ≤
          ‖Wt hT q (wn n) z - Wt hT q w z‖ + ‖Wx hT q (wn n) z - Wx hT q w z‖
        rw [Prod.norm_def]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))
    _ ≤ eLpNorm (fun z => ‖Wt hT q (wn n) z - Wt hT q w z‖) (ENNReal.ofReal q)
          (rectMeasure 0 T 0 1) +
        eLpNorm (fun z => ‖Wx hT q (wn n) z - Wx hT q w z‖) (ENNReal.ofReal q)
          (rectMeasure 0 T 0 1) :=
        eLpNorm_add_le (f := fun z => ‖Wt hT q (wn n) z - Wt hT q w z‖)
          (g := fun z => ‖Wx hT q (wn n) z - Wx hT q w z‖) hq1
    _ = _ := by
        rw [eLpNorm_norm (fun z => Wt hT q (wn n) z - Wt hT q w z) hA,
          eLpNorm_norm (fun z => Wx hT q (wn n) z - Wx hT q w z) hB]
        try rfl

/-- **Convergence of a Nemytskii coefficient.** If `G` is a Carathéodory function of `(a, b)` with
growth `K + C ‖(a, b)‖^{q-1}`, and `w_n → w` in `W`, then
`G(·, ∂_t w_n, ∂_x w_n) → G(·, ∂_t w, ∂_x w)` in `L^{q'}(Ω)`
(`AnalysisBase.Lp.tendsto_nemytskii` with `r = q`, `s = q'`, `r / s = q - 1`). -/
theorem hemi_tendsto_nemytskii (hT : 0 < T) (hq : 1 < q) {G : SpaceTime → ℝ → ℝ → ℝ}
    (hmeas : ∀ a b : ℝ, AEStronglyMeasurable (fun z => G z a b) (rectMeasure 0 T 0 1))
    (hcont : ∀ᵐ z ∂(rectMeasure 0 T 0 1), Continuous (fun v : ℝ × ℝ => G z v.1 v.2))
    {K C : ℝ} (hgr : ∀ᵐ z ∂(rectMeasure 0 T 0 1), ∀ v : ℝ × ℝ,
      |G z v.1 v.2| ≤ K + C * ‖v‖ ^ (q - 1))
    {wn : ℕ → W hT (ENNReal.ofReal q)} {w : W hT (ENNReal.ofReal q)}
    (hw : Tendsto wn atTop (𝓝 w)) :
    Tendsto (fun n => eLpNorm (fun z => G z (Wt hT q (wn n) z) (Wx hT q (wn n) z) -
      G z (Wt hT q w z) (Wx hT q w z)) (ENNReal.ofReal (Real.conjExponent q))
      (rectMeasure 0 T 0 1)) atTop (𝓝 0) := by
  have hpq := Real.HolderConjugate.conjExponent hq
  have hs : 1 ≤ Real.conjExponent q := hpq.symm.lt.le
  have hrs : q / Real.conjExponent q = q - 1 := by
    have e : Real.conjExponent q = q / (q - 1) := rfl
    have h1 : q - 1 ≠ 0 := by linarith
    have h2 : q ≠ 0 := by linarith
    rw [e]
    field_simp
  have hgr' : ∀ᵐ z ∂(rectMeasure 0 T 0 1), ∀ v : ℝ × ℝ,
      |G z v.1 v.2| ≤ K + C * ‖v‖ ^ (q / Real.conjExponent q) := by
    rw [hrs]
    exact hgr
  have h := AnalysisBase.Lp.tendsto_nemytskii (H := fun z (v : ℝ × ℝ) => G z v.1 v.2)
    (fun v => hmeas v.1 v.2) hcont hq.le hs (a := fun _ => K) (memLp_const K) hgr'
    (u := fun n z => (Wt hT q (wn n) z, Wx hT q (wn n) z))
    (u₀ := fun z => (Wt hT q w z, Wx hT q w z)) (fun n => hemi_memLp_pair hT (wn n))
    (hemi_memLp_pair hT w) (hemi_tendsto_pair hT hw)
  exact h

end Nemytskii

/-! ## 4. Continuity of the pairings -/

section Pairings

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T ε : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- `w ↦ ∫ F̃_j(·, w_t, w_x + ε) ζ_t` is continuous on `W`. -/
theorem hemi_continuous_Gj_pairing (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε)
    (ζ : W hT (ENNReal.ofReal q)) :
    Continuous (fun w : W hT (ENNReal.ofReal q) =>
      ∫ z, Gj H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z) * Wt hT q ζ z ∂(rectMeasure 0 T 0 1)) := by
  have hq1 := one_lt_of_growth hg hq
  have hl := hg.one_lt_l
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  obtain ⟨K, C, hgr⟩ := hemi_growth (G := fun z a b => Gj H T m₀ mT ε z a b) (c := hg.c)
    (p := hg.l - 1) (q := q) (ε := ε) hT hdata hg.c_pos.le (by linarith) (by linarith) hε
    (fun z hz a b => abs_Gj_le hg hε hz a b)
  have hcont : ∀ᵐ z ∂(rectMeasure 0 T 0 1),
      Continuous (fun v : ℝ × ℝ => Gj H T m₀ mT ε z v.1 v.2) :=
    ae_restrict_of_forall_mem hopen fun z hz =>
      continuous_Gj_v hH hε (Ioo_subset_Icc_self hz.2)
  have hmeas : ∀ a b : ℝ,
      AEStronglyMeasurable (fun z => Gj H T m₀ mT ε z a b) (rectMeasure 0 T 0 1) :=
    fun a b => aestronglyMeasurable_of_continuousOn (continuousOn_Gj hH hT hdata hε a b)
  refine continuous_iff_seqContinuous.mpr ?_
  intro wn w hw
  exact hemi_tendsto_integral_mul hq1 (fun n => memLp_Gj hH hdata hg hT hq hε (wn n))
    (memLp_Gj hH hdata hg hT hq hε w)
    (hemi_tendsto_nemytskii hT hq1 hmeas hcont hgr hw)
    (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ)

/-- `w ↦ ∫ F̃_m(·, w_t, w_x + ε) ζ_x` is continuous on `W`. -/
theorem hemi_continuous_Gm_pairing (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε)
    (ζ : W hT (ENNReal.ofReal q)) :
    Continuous (fun w : W hT (ENNReal.ofReal q) =>
      ∫ z, Gm H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z) * Wx hT q ζ z ∂(rectMeasure 0 T 0 1)) := by
  have hq1 := one_lt_of_growth hg hq
  have hl := hg.one_lt_l
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  obtain ⟨C₀, hC₀, hGm⟩ := abs_Gm_le hH hg
  obtain ⟨K, C, hgr⟩ := hemi_growth (G := fun z a b => Gm H T m₀ mT ε z a b) (c := C₀)
    (p := hg.l) (q := q) (ε := ε) hT hdata hC₀.le (by linarith) (by linarith) hε
    (fun z hz a b => hGm T m₀ mT ε hε z hz a b)
  have hcont : ∀ᵐ z ∂(rectMeasure 0 T 0 1),
      Continuous (fun v : ℝ × ℝ => Gm H T m₀ mT ε z v.1 v.2) :=
    ae_restrict_of_forall_mem hopen fun z hz =>
      continuous_Gm_v hH hε (Ioo_subset_Icc_self hz.2)
  have hmeas : ∀ a b : ℝ,
      AEStronglyMeasurable (fun z => Gm H T m₀ mT ε z a b) (rectMeasure 0 T 0 1) :=
    fun a b => aestronglyMeasurable_of_continuousOn (continuousOn_Gm hH hT hdata hε a b)
  refine continuous_iff_seqContinuous.mpr ?_
  intro wn w hw
  exact hemi_tendsto_integral_mul hq1 (fun n => memLp_Gm hH hdata hg hT hq hε (wn n))
    (memLp_Gm hH hdata hg hT hq hε w)
    (hemi_tendsto_nemytskii hT hq1 hmeas hcont hgr hw)
    (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ)

/-- `w ↦ ∫ (w + φ⁰) ζ_x` is continuous on `W` (the ranking part `𝒜_g`). -/
theorem hemi_continuous_rank_pairing (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q)
    (ζ : W hT (ENNReal.ofReal q)) :
    Continuous (fun w : W hT (ENNReal.ofReal q) =>
      ∫ z, (Wv hT q w z + phi0 T m₀ mT z) * Wx hT q ζ z ∂(rectMeasure 0 T 0 1)) := by
  have hq1 := one_lt_of_growth hg hq
  have hq2 := two_le_of_growth hg hq
  have hpq := Real.HolderConjugate.conjExponent hq1
  have hs : 1 < Real.conjExponent q := hpq.symm.lt
  have hle : ENNReal.ofReal (Real.conjExponent q) ≤ ENNReal.ofReal q :=
    ENNReal.ofReal_le_ofReal (conj_le_self hq2)
  have hr0 : 0 ≤ 1 / (ENNReal.ofReal (Real.conjExponent q)).toReal -
      1 / (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal (show 0 ≤ Real.conjExponent q by linarith),
      ENNReal.toReal_ofReal (show (0 : ℝ) ≤ q by linarith)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (conj_le_self hq2))
  have hfin : (rectMeasure 0 T 0 1) Set.univ ^ (1 / (ENNReal.ofReal (Real.conjExponent q)).toReal -
      1 / (ENNReal.ofReal q).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hr0 (measure_ne_top _ _)
  refine continuous_iff_seqContinuous.mpr ?_
  intro wn w hw
  have hv : Tendsto (fun n => eLpNorm (⇑(RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1)
        (ENNReal.ofReal q) (wn n)) - ⇑(RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1)
        (ENNReal.ofReal q) w)) (ENNReal.ofReal q) (rectMeasure 0 T 0 1)) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => RectW1p0.valueMap hT
      (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) (wn n))
      (RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w)).mp
      (((RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1)
        (ENNReal.ofReal q)).continuous.tendsto w).comp hw)
  have hv' := ENNReal.Tendsto.mul_const hv (Or.inr hfin)
  rw [zero_mul] at hv'
  refine hemi_tendsto_integral_mul hq1 (fun n => memLp_rank hdata hg hT hq (wn n))
    (memLp_rank hdata hg hT hq w) ?_
    (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv'
    (fun n => zero_le) (fun n => ?_)
  have hmem := (memLp_rank hdata hg hT hq (wn n)).sub (memLp_rank hdata hg hT hq w)
  have hfun : (fun z => Wv hT q (wn n) z + phi0 T m₀ mT z) -
      (fun z => Wv hT q w z + phi0 T m₀ mT z) =
      ⇑(RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) (wn n)) -
        ⇑(RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w) := by
    funext z
    simp only [Pi.sub_apply]
    exact add_sub_add_right_eq_sub _ _ _
  have hmem' : MemLp ((fun z => Wv hT q (wn n) z + phi0 T m₀ mT z) -
      (fun z => Wv hT q w z + phi0 T m₀ mT z)) (ENNReal.ofReal q) (rectMeasure 0 T 0 1) := by
    rw [hfun]
    exact (Lp.memLp _).sub (Lp.memLp _)
  have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := rectMeasure 0 T 0 1) hle
    hmem'.aestronglyMeasurable
  have key : eLpNorm ((fun z => Wv hT q (wn n) z + phi0 T m₀ mT z) -
      (fun z => Wv hT q w z + phi0 T m₀ mT z)) (ENNReal.ofReal (Real.conjExponent q))
      (rectMeasure 0 T 0 1) ≤
      eLpNorm (⇑(RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) (wn n)) -
        ⇑(RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w))
        (ENNReal.ofReal q) (rectMeasure 0 T 0 1) *
      (rectMeasure 0 T 0 1) Set.univ ^ (1 / (ENNReal.ofReal (Real.conjExponent q)).toReal -
        1 / (ENNReal.ofReal q).toReal) := by
    rw [← hfun]
    exact this
  exact key

end Pairings

/-! ## 5. Proposition 3.16 -/

section Main

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T ε : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- **Proposition 3.16** (`hemicontinuity`, lines 1173-1181). The regularized operator `A_ε` is
hemicontinuous on every set `D ⊆ W^{1,q}_0(Ω)`, in particular on `M₀⁺`: for `u, v ∈ D` and
`ζ ∈ W`, `t ↦ ⟨A_ε((1 - t) u + t v), ζ⟩` is continuous on `[0, 1]`. -/
theorem isHemicontinuousOperator_regOperator (hH : HypothesisH H DpH)
    (hdata : HypothesisData m₀ mT) (hg : HypothesisLGrowth H) (hT : 0 < T)
    (hq : hg.l + 1 ≤ q) (hε : 0 < ε) (D : Set (W hT (ENNReal.ofReal q))) :
    AnalysisBase.Monotone.IsHemicontinuousOperator D
      (regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε) := by
  intro u hu v hv ζ
  have hq1 := one_lt_of_growth hg hq
  have hseg : Continuous (fun t : ℝ => (1 - t) • u + t • v) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hform : (fun t : ℝ => regOperator H hT m₀ mT hq1 ε ((1 - t) • u + t • v) ζ) =
      fun t : ℝ =>
        ((∫ z, Gj H T m₀ mT ε z (Wt hT q ((1 - t) • u + t • v) z)
              (Wx hT q ((1 - t) • u + t • v) z) * Wt hT q ζ z ∂(rectMeasure 0 T 0 1)) +
          (∫ z, Gm H T m₀ mT ε z (Wt hT q ((1 - t) • u + t • v) z)
              (Wx hT q ((1 - t) • u + t • v) z) * Wx hT q ζ z ∂(rectMeasure 0 T 0 1)) +
          (∫ z, (Wv hT q ((1 - t) • u + t • v) z + phi0 T m₀ mT z) * Wx hT q ζ z
              ∂(rectMeasure 0 T 0 1))) +
        ε * RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq1
          ((1 - t) • u + t • v) ζ := by
    funext t
    exact regOperator_apply hH hdata hg hT hq hε _ ζ
  have hreg := RectW1p0.isHemicontinuousOperator_regularizer (hab := hT)
    (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq1 D hu hv ζ
  have hpers : Continuous (fun t : ℝ =>
      (∫ z, Gj H T m₀ mT ε z (Wt hT q ((1 - t) • u + t • v) z)
            (Wx hT q ((1 - t) • u + t • v) z) * Wt hT q ζ z ∂(rectMeasure 0 T 0 1)) +
        (∫ z, Gm H T m₀ mT ε z (Wt hT q ((1 - t) • u + t • v) z)
            (Wx hT q ((1 - t) • u + t • v) z) * Wx hT q ζ z ∂(rectMeasure 0 T 0 1)) +
        (∫ z, (Wv hT q ((1 - t) • u + t • v) z + phi0 T m₀ mT z) * Wx hT q ζ z
            ∂(rectMeasure 0 T 0 1))) :=
    (((hemi_continuous_Gj_pairing hH hdata hg hT hq hε ζ).comp hseg).add
      ((hemi_continuous_Gm_pairing hH hdata hg hT hq hε ζ).comp hseg)).add
      ((hemi_continuous_rank_pairing hdata hg hT hq ζ).comp hseg)
  rw [hform]
  exact hpers.continuousOn.add (continuousOn_const.mul hreg)

/-- **Proposition 3.16 on `M₀⁺`**: `A_ε` is hemicontinuous on the admissible set
`M₀⁺ = {w ∈ W^{1,q}_0(Ω) : w_x + φ⁰_x ≥ 0 a.e.}`. -/
theorem isHemicontinuousOperator_regOperator_admissibleSet (hH : HypothesisH H DpH)
    (hdata : HypothesisData m₀ mT) (hg : HypothesisLGrowth H) (hT : 0 < T)
    (hq : hg.l + 1 ≤ q) (hε : 0 < ε) :
    AnalysisBase.Monotone.IsHemicontinuousOperator
      (admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
      (regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε) :=
  isHemicontinuousOperator_regOperator hH hdata hg hT hq hε _

end Main

end RankingMFPChallenge.Existence
end
