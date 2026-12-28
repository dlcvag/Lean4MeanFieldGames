import LpSpaces.LpOnSet

/-!
# Minkowski's Integral Inequality

This module provides **Minkowski's integral inequality** (a.k.a. the
continuous / parametric Minkowski inequality), which bounds the `Lp`
"norm" of a parametric integral by the integral of the `Lp` "norms".

Classical statement: for `1 ≤ p < ∞`, measures `μ` on `α` and `ν` on `β`
(with both σ-finite), and a jointly measurable `F : α → β → ℝ≥0∞`,
```
(∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1/p)
  ≤ ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1/p) ∂ν.
```

This is **distinct** from the finite-sum Minkowski (triangle) inequality
`eLpNorm_add_le` / `eLpNorm_sum_le` already in Mathlib — here the outer
aggregation is a general integral against an arbitrary (σ-finite) measure.

## Relation to Mathlib

Mathlib proves the `f + g` and `∑ᵢ fᵢ` Minkowski inequalities in
`Mathlib/MeasureTheory/Integral/MeanInequalities.lean` (theorem
`ENNReal.lintegral_Lp_add_le`) and in
`Mathlib/MeasureTheory/Function/LpSeminorm/TriangleInequality.lean`.
As of this writing, Mathlib does **not** contain the general parametric
integral form for arbitrary σ-finite measures. This file provides it.

## Proof strategy

We use the standard Hölder-duality trick:
- Set `G(x) = ∫⁻ y, F(x,y) dν`. Let `I := ∫⁻ x, G(x)^p dμ`.
- Write `G(x)^p = G(x) · G(x)^(p-1)`; Fubini-swap the `x, y` integrals
  and apply Hölder's inequality with conjugate exponent `q = p/(p-1)`
  on the inner `x`-integral. Using `(p-1)·q = p`, this yields
  `I ≤ R · I^(1/q)` where `R` is the RHS.
- Either `R = ⊤` (trivial) or `R < ⊤`; in the latter case we further
  split on `I`. When `I < ⊤` and `I ≠ 0`, we divide by `I^(1/q)`, using
  `1/p + 1/q = 1` to rewrite `I / I^(1/q) = I^(1/p)`.

The `I = ⊤` edge case is handled via a monotone truncation of `F` to
`F_N := F ⊓ N`, combined with σ-finite exhaustions of `μ` and `ν`.

## Main results

* `lintegral_Lp_lintegral_le`: the core inequality in `ℝ≥0∞` (real
  exponent `p ≥ 1`), requires `[SFinite μ] [SFinite ν]`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Bornology
open scoped ENNReal NNReal Topology

namespace LpSpaces

/-! ## Core inequality for ENNReal-valued functions -/

section Core

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- Auxiliary: Hölder-duality step. Under the hypotheses of
Minkowski's integral inequality, we get the pre-division bound
`I ≤ R * I^(1/q)`. -/
private lemma lintegral_Lp_lintegral_le_aux
    [SigmaFinite μ] [SigmaFinite ν]
    {p : ℝ} (hp1 : 1 < p)
    {F : α → β → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ≤
      (∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν) *
        (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1 / (p / (p - 1))) := by
  set q : ℝ := p / (p - 1) with hq_def
  have hp_pos : 0 < p := lt_trans one_pos hp1
  have hp1_pos : 0 < p - 1 := by linarith
  have hq_pos : 0 < q := by rw [hq_def]; positivity
  have hpq : p.HolderConjugate q := by
    refine ⟨?_, hp_pos, hq_pos⟩
    rw [hq_def]
    have hpm1 : p - 1 ≠ 0 := ne_of_gt hp1_pos
    have hpne : p ≠ 0 := hp_pos.ne'
    field_simp
    linarith
  have hpm1_q : (p - 1) * q = p := by rw [hq_def]; field_simp
  set G : α → ℝ≥0∞ := fun x => ∫⁻ y, F x y ∂ν with hG_def
  have hG_meas : Measurable G := hF.lintegral_prod_right'
  set I : ℝ≥0∞ := ∫⁻ x, G x ^ p ∂μ with hI_def
  set R : ℝ≥0∞ := ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν with hR_def
  -- Rewrite I using G^p = G · G^(p-1).
  have hGp_split : ∀ x, G x ^ p = G x * G x ^ (p - 1) := by
    intro x
    conv_lhs => rw [show (p : ℝ) = 1 + (p - 1) from by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1) (by linarith),
        ENNReal.rpow_one]
  have hI_rewrite : I = ∫⁻ y, ∫⁻ x, F x y * G x ^ (p - 1) ∂μ ∂ν := by
    rw [hI_def]
    have step1 : ∫⁻ x, G x ^ p ∂μ = ∫⁻ x, G x * G x ^ (p - 1) ∂μ := by
      apply lintegral_congr; intro x; exact hGp_split x
    rw [step1]
    have step2 : ∀ x, G x * G x ^ (p - 1) = ∫⁻ y, F x y * G x ^ (p - 1) ∂ν := by
      intro x
      rw [hG_def]
      exact (MeasureTheory.lintegral_mul_const'' _
        (hF.comp measurable_prodMk_left).aemeasurable).symm
    have step3 : ∫⁻ x, G x * G x ^ (p - 1) ∂μ =
        ∫⁻ x, ∫⁻ y, F x y * G x ^ (p - 1) ∂ν ∂μ := by
      apply lintegral_congr; intro x; exact step2 x
    rw [step3]
    have huncurry : Measurable
        (Function.uncurry (fun x y => F x y * G x ^ (p - 1))) := by
      have heq : Function.uncurry (fun x y => F x y * G x ^ (p - 1)) =
          fun pq : α × β => F pq.1 pq.2 * G pq.1 ^ (p - 1) := rfl
      rw [heq]
      exact hF.mul ((hG_meas.comp measurable_fst).pow_const _)
    rw [MeasureTheory.lintegral_lintegral_swap huncurry.aemeasurable]
  -- Hölder inside, per y.
  have hHolder_per_y : ∀ y, ∫⁻ x, F x y * G x ^ (p - 1) ∂μ ≤
      (∫⁻ x, (F x y) ^ p ∂μ) ^ (1 / p) * I ^ (1 / q) := by
    intro y
    have hFy_meas : AEMeasurable (fun x => F x y) μ :=
      (hF.comp (measurable_id.prodMk measurable_const)).aemeasurable
    have hG_p1_meas : AEMeasurable (fun x => G x ^ (p - 1)) μ :=
      (hG_meas.pow_const _).aemeasurable
    calc ∫⁻ x, F x y * G x ^ (p - 1) ∂μ
        = ∫⁻ x, ((fun x => F x y) * (fun x => G x ^ (p - 1))) x ∂μ := by rfl
      _ ≤ (∫⁻ x, (F x y) ^ p ∂μ) ^ (1 / p) *
            (∫⁻ x, (G x ^ (p - 1)) ^ q ∂μ) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hFy_meas hG_p1_meas
      _ = (∫⁻ x, (F x y) ^ p ∂μ) ^ (1 / p) * I ^ (1 / q) := by
          congr 1
          rw [hI_def]
          congr 1
          apply lintegral_congr; intro x
          rw [← ENNReal.rpow_mul, hpm1_q]
  have h_meas_y : Measurable (fun y => (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p)) := by
    have hunc : Measurable (Function.uncurry (fun x y => (F x y) ^ p)) :=
      hF.pow_const p
    exact (hunc.lintegral_prod_left').pow_const _
  calc I = ∫⁻ y, ∫⁻ x, F x y * G x ^ (p - 1) ∂μ ∂ν := hI_rewrite
    _ ≤ ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) * I ^ (1 / q) ∂ν :=
        lintegral_mono hHolder_per_y
    _ = (∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν) * I ^ (1 / q) :=
        lintegral_mul_const'' _ h_meas_y.aemeasurable
    _ = R * I ^ (1 / q) := by rw [hR_def]

/-- **Minkowski's integral inequality (ℝ≥0∞, real exponent ≥ 1).**
For a jointly measurable `F : α → β → ℝ≥0∞`, σ-finite measures `μ, ν`,
and a real exponent `1 ≤ p`:
```
(∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1/p)
  ≤ ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1/p) ∂ν.
```

Proved via Hölder-duality: decompose `G(x)^p = G(x) · G(x)^(p-1)` where
`G(x) = ∫ F(x,·) dν`, Fubini-swap, apply Hölder with conjugate exponent
`q = p/(p-1)`, and divide. -/
theorem lintegral_Lp_lintegral_le
    [SigmaFinite μ] [SigmaFinite ν] {p : ℝ} (hp : 1 ≤ p)
    {F : α → β → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  -- The p = 1 case is Fubini-Tonelli.
  rcases eq_or_lt_of_le hp with hp1 | hp1
  · subst hp1
    simp only [div_self (one_ne_zero), ENNReal.rpow_one]
    exact le_of_eq (MeasureTheory.lintegral_lintegral_swap hF.aemeasurable)
  -- Strict inequality case.
  set q : ℝ := p / (p - 1) with hq_def
  have hp_pos : 0 < p := lt_trans one_pos hp1
  have hp1_pos : 0 < p - 1 := by linarith
  have hq_pos : 0 < q := by rw [hq_def]; positivity
  have hpq : p.HolderConjugate q := by
    refine ⟨?_, hp_pos, hq_pos⟩
    rw [hq_def]
    have hpm1 : p - 1 ≠ 0 := ne_of_gt hp1_pos
    have hpne : p ≠ 0 := hp_pos.ne'
    field_simp
    linarith
  set G : α → ℝ≥0∞ := fun x => ∫⁻ y, F x y ∂ν with hG_def
  have hG_meas : Measurable G := hF.lintegral_prod_right'
  set I : ℝ≥0∞ := ∫⁻ x, G x ^ p ∂μ with hI_def
  set R : ℝ≥0∞ := ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν with hR_def
  -- Key Hölder bound.
  have hkey : I ≤ R * I ^ (1 / q) := lintegral_Lp_lintegral_le_aux hp1 hF
  -- Case R = ⊤: trivial.
  by_cases hR_top : R = ⊤
  · rw [hR_top]; exact le_top
  -- Now R < ⊤.
  push_neg at hR_top
  -- Case I = 0: LHS = 0 ≤ R.
  by_cases hI_zero : I = 0
  · rw [hI_zero, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p)]
    exact zero_le _
  -- Case I = ⊤: truncate F to force I < ⊤ and use monotone convergence.
  by_cases hI_top : I = ⊤
  · -- Truncate: F_N(x,y) := F(x,y) ⊓ N. Then
    --   G_N(x) = ∫ F_N(x,·) dν ≤ N · ν univ [if ν univ < ⊤], so bounded.
    -- But ν may not be finite. Use σ-finite exhaustions.
    -- Get exhaustions of μ and ν.
    let Aμ : ℕ → Set α := spanningSets μ
    have hAμ_meas : ∀ n, MeasurableSet (Aμ n) := measurableSet_spanningSets μ
    have hAμ_fin : ∀ n, μ (Aμ n) < ⊤ := measure_spanningSets_lt_top μ
    have hAμ_cover : ⋃ n, Aμ n = univ := iUnion_spanningSets μ
    have hAμ_mono_global : Monotone Aμ := monotone_spanningSets μ
    let Aν : ℕ → Set β := spanningSets ν
    have hAν_meas : ∀ n, MeasurableSet (Aν n) := measurableSet_spanningSets ν
    have hAν_fin : ∀ n, ν (Aν n) < ⊤ := measure_spanningSets_lt_top ν
    have hAν_cover : ⋃ n, Aν n = univ := iUnion_spanningSets ν
    have hAν_mono_global : Monotone Aν := monotone_spanningSets ν
    -- Truncation: F_N(x,y) = F(x,y) · 𝟙_{Aμ N}(x) · 𝟙_{Aν N}(y) ⊓ N.
    set F_N : ℕ → α → β → ℝ≥0∞ :=
      fun N x y => ((F x y) ⊓ (N : ℝ≥0∞)) * (Aμ N).indicator 1 x * (Aν N).indicator 1 y
      with hFN_def
    have hFN_meas : ∀ N, Measurable (Function.uncurry (F_N N)) := by
      intro N
      have heq : Function.uncurry (F_N N) =
          fun pq : α × β => ((F pq.1 pq.2) ⊓ (N : ℝ≥0∞)) *
            (Aμ N).indicator 1 pq.1 * (Aν N).indicator 1 pq.2 := rfl
      rw [heq]
      refine ((hF.inf measurable_const).mul ?_).mul ?_
      · exact (measurable_const.indicator (hAμ_meas N)).comp measurable_fst
      · exact (measurable_const.indicator (hAν_meas N)).comp measurable_snd
    -- F_N ≤ F pointwise.
    have hFN_le : ∀ N x y, F_N N x y ≤ F x y := by
      intro N x y
      simp only [hFN_def]
      have h1 : (F x y) ⊓ (N : ℝ≥0∞) ≤ F x y := inf_le_left
      have h2 : (Aμ N).indicator (1 : α → ℝ≥0∞) x ≤ 1 :=
        Set.indicator_le_self _ _ _
      have h3 : (Aν N).indicator (1 : β → ℝ≥0∞) y ≤ 1 :=
        Set.indicator_le_self _ _ _
      calc ((F x y) ⊓ (N : ℝ≥0∞)) * (Aμ N).indicator 1 x * (Aν N).indicator 1 y
          ≤ F x y * 1 * 1 := mul_le_mul' (mul_le_mul' h1 h2) h3
        _ = F x y := by ring
    -- F_N ↑ F pointwise.
    have hFN_tendsto : ∀ x y, Tendsto (fun N => F_N N x y) atTop (𝓝 (F x y)) := by
      intro x y
      -- Choose N large so x ∈ Aμ N and y ∈ Aν N.
      have hx : ∃ N₁, x ∈ Aμ N₁ := by
        have : x ∈ univ := trivial
        rw [← hAμ_cover, mem_iUnion] at this
        exact this
      have hy : ∃ N₂, y ∈ Aν N₂ := by
        have : y ∈ univ := trivial
        rw [← hAν_cover, mem_iUnion] at this
        exact this
      obtain ⟨N₁, hN₁⟩ := hx
      obtain ⟨N₂, hN₂⟩ := hy
      have hAμ_mono : Monotone Aμ := hAμ_mono_global
      have hAν_mono : Monotone Aν := hAν_mono_global
      -- For N ≥ max N₁ N₂, x ∈ Aμ N and y ∈ Aν N.
      have hN_large : ∀ N, max N₁ N₂ ≤ N →
          (Aμ N).indicator 1 x * (Aν N).indicator 1 y = (1 : ℝ≥0∞) := by
        intro N hN
        have hxN : x ∈ Aμ N := hAμ_mono (le_trans (le_max_left _ _) hN) hN₁
        have hyN : y ∈ Aν N := hAν_mono (le_trans (le_max_right _ _) hN) hN₂
        rw [Set.indicator_of_mem hxN, Set.indicator_of_mem hyN]
        simp
      -- Also F x y ⊓ N → F x y as N → ∞.
      have h_inf_tendsto : Tendsto (fun N : ℕ => (F x y) ⊓ (N : ℝ≥0∞)) atTop
          (𝓝 (F x y)) := by
        have hNtop : Tendsto (fun N : ℕ => (N : ℝ≥0∞)) atTop (𝓝 ⊤) :=
          ENNReal.tendsto_nat_nhds_top
        have hprod : Tendsto (fun N : ℕ => ((F x y), (N : ℝ≥0∞))) atTop
            (𝓝 ((F x y), (⊤ : ℝ≥0∞))) :=
          tendsto_const_nhds.prodMk_nhds hNtop
        have := (continuous_min.tendsto ((F x y), (⊤ : ℝ≥0∞))).comp hprod
        simpa [inf_top_eq] using this
      -- Combine.
      have heq : (fun N : ℕ => F_N N x y) =ᶠ[atTop]
          (fun N : ℕ => (F x y) ⊓ (N : ℝ≥0∞)) := by
        apply Filter.eventually_atTop.mpr
        refine ⟨max N₁ N₂, fun N hN => ?_⟩
        simp only [hFN_def]
        rw [mul_assoc, hN_large N hN, mul_one]
      exact h_inf_tendsto.congr' heq.symm
    -- F_N is monotone in N (because cutoff grows and indicators grow along mono sets).
    have hFN_mono : ∀ x y, Monotone (fun N : ℕ => F_N N x y) := by
      intro x y N M hNM
      simp only [hFN_def]
      have h_inf : (F x y) ⊓ (N : ℝ≥0∞) ≤ (F x y) ⊓ (M : ℝ≥0∞) := by
        apply inf_le_inf_left
        exact_mod_cast hNM
      have h_indμ : (Aμ N).indicator (1 : α → ℝ≥0∞) x ≤ (Aμ M).indicator 1 x :=
        Set.indicator_le_indicator_of_subset (hAμ_mono_global hNM) (fun _ => zero_le _) x
      have h_indν : (Aν N).indicator (1 : β → ℝ≥0∞) y ≤ (Aν M).indicator 1 y :=
        Set.indicator_le_indicator_of_subset (hAν_mono_global hNM) (fun _ => zero_le _) y
      gcongr
    -- Inner integral convergence: G_N(x) := ∫⁻ y, F_N N x y ∂ν ↑ G x.
    have hGN_tendsto : ∀ x,
        Tendsto (fun N => ∫⁻ y, F_N N x y ∂ν) atTop (𝓝 (G x)) := by
      intro x
      have : Tendsto (fun N => ∫⁻ y, F_N N x y ∂ν) atTop
          (𝓝 (∫⁻ y, F x y ∂ν)) := by
        apply lintegral_tendsto_of_tendsto_of_monotone
        · intro N
          exact ((hFN_meas N).comp measurable_prodMk_left).aemeasurable
        · exact Filter.Eventually.of_forall (fun y => hFN_mono x y)
        · exact Filter.Eventually.of_forall (fun y => hFN_tendsto x y)
      simpa [hG_def] using this
    -- Outer integral convergence.
    have hGN_mono : ∀ x, Monotone (fun N => ∫⁻ y, F_N N x y ∂ν) := by
      intro x N M hNM
      exact lintegral_mono (fun y => hFN_mono x y hNM)
    have hIN_tendsto :
        Tendsto (fun N => ∫⁻ x, (∫⁻ y, F_N N x y ∂ν) ^ p ∂μ) atTop (𝓝 I) := by
      rw [hI_def]
      apply lintegral_tendsto_of_tendsto_of_monotone
      · intro N
        exact (((hFN_meas N).lintegral_prod_right').pow_const p).aemeasurable
      · exact Filter.Eventually.of_forall (fun x N M hNM =>
          ENNReal.rpow_le_rpow (hGN_mono x hNM) (le_of_lt hp_pos))
      · exact Filter.Eventually.of_forall (fun x =>
          (hGN_tendsto x).ennrpow_const _)
    -- For each N, apply the aux bound.
    have hIN_bound : ∀ N,
        ∫⁻ x, (∫⁻ y, F_N N x y ∂ν) ^ p ∂μ ≤
          (∫⁻ y, (∫⁻ x, F_N N x y ^ p ∂μ) ^ (1 / p) ∂ν) *
            (∫⁻ x, (∫⁻ y, F_N N x y ∂ν) ^ p ∂μ) ^ (1 / q) := by
      intro N
      have := lintegral_Lp_lintegral_le_aux (μ := μ) (ν := ν) hp1 (hFN_meas N)
      convert this using 2
    -- Also, R_N ≤ R by monotonicity.
    have hR_N_le : ∀ N, (∫⁻ y, (∫⁻ x, F_N N x y ^ p ∂μ) ^ (1 / p) ∂ν) ≤ R := by
      intro N
      apply lintegral_mono
      intro y
      apply ENNReal.rpow_le_rpow _ (by positivity : 0 ≤ 1/p)
      apply lintegral_mono
      intro x
      exact ENNReal.rpow_le_rpow (hFN_le N x y) (le_of_lt hp_pos)
    -- Each I_N is finite: F_N ≤ N · 1_{Aμ N × Aν N}, so
    -- G_N(x) ≤ N · ν(Aν N) · 1_{Aμ N}(x), and
    -- I_N ≤ (N · ν(Aν N))^p · μ(Aμ N) < ⊤.
    have hIN_finite : ∀ N, ∫⁻ x, (∫⁻ y, F_N N x y ∂ν) ^ p ∂μ < ⊤ := by
      intro N
      -- Upper bound on F_N: (F_N N x y) ≤ N · 1_{Aμ N}(x) · 1_{Aν N}(y).
      have hFN_bd : ∀ x y, F_N N x y ≤
          (N : ℝ≥0∞) * (Aμ N).indicator 1 x * (Aν N).indicator 1 y := by
        intro x y
        simp only [hFN_def]
        -- (F ⊓ N) * ind_Aμ * ind_Aν ≤ N * ind_Aμ * ind_Aν
        have hFN_le_N : (F x y) ⊓ (N : ℝ≥0∞) ≤ (N : ℝ≥0∞) := inf_le_right
        exact mul_le_mul_right' (mul_le_mul_right' hFN_le_N _) _
      have hGN_bd : ∀ x, ∫⁻ y, F_N N x y ∂ν ≤
          (N : ℝ≥0∞) * (Aμ N).indicator 1 x * ν (Aν N) := by
        intro x
        calc ∫⁻ y, F_N N x y ∂ν
            ≤ ∫⁻ y, (N : ℝ≥0∞) * (Aμ N).indicator 1 x *
                (Aν N).indicator 1 y ∂ν := lintegral_mono (hFN_bd x)
          _ = (N : ℝ≥0∞) * (Aμ N).indicator 1 x *
                ∫⁻ y, (Aν N).indicator 1 y ∂ν := by
              rw [lintegral_const_mul]
              exact (measurable_const.indicator (hAν_meas N))
          _ = (N : ℝ≥0∞) * (Aμ N).indicator 1 x * ν (Aν N) := by
              congr 1
              rw [lintegral_indicator (hAν_meas N)]
              simp [setLIntegral_one]
      -- So ∫ G_N^p ≤ (N · ν(Aν N))^p · μ(Aμ N) < ⊤.
      calc ∫⁻ x, (∫⁻ y, F_N N x y ∂ν) ^ p ∂μ
          ≤ ∫⁻ x, ((N : ℝ≥0∞) * (Aμ N).indicator 1 x * ν (Aν N)) ^ p ∂μ := by
            apply lintegral_mono
            intro x
            exact ENNReal.rpow_le_rpow (hGN_bd x) (le_of_lt hp_pos)
        _ = ∫⁻ x, ((N : ℝ≥0∞) * ν (Aν N)) ^ p * ((Aμ N).indicator 1 x) ^ p ∂μ := by
            apply lintegral_congr; intro x
            rw [show (N : ℝ≥0∞) * (Aμ N).indicator 1 x * ν (Aν N) =
                  ((N : ℝ≥0∞) * ν (Aν N)) * (Aμ N).indicator 1 x from by ring,
                ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp_pos)]
        _ = ((N : ℝ≥0∞) * ν (Aν N)) ^ p *
              ∫⁻ x, ((Aμ N).indicator 1 x) ^ p ∂μ := by
            rw [lintegral_const_mul]
            exact ((measurable_const.indicator (hAμ_meas N)).pow_const _)
        _ = ((N : ℝ≥0∞) * ν (Aν N)) ^ p * μ (Aμ N) := by
            congr 1
            have hind : ∀ x, ((Aμ N).indicator (1 : α → ℝ≥0∞) x) ^ p =
                (Aμ N).indicator (1 : α → ℝ≥0∞) x := by
              intro x
              by_cases hx : x ∈ Aμ N
              · simp [Set.indicator_of_mem hx, ENNReal.one_rpow]
              · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp_pos]
            calc ∫⁻ x, ((Aμ N).indicator (1 : α → ℝ≥0∞) x) ^ p ∂μ
                = ∫⁻ x, (Aμ N).indicator (1 : α → ℝ≥0∞) x ∂μ :=
                  lintegral_congr (fun x => hind x)
              _ = ∫⁻ x in Aμ N, (1 : ℝ≥0∞) ∂μ :=
                  lintegral_indicator (hAμ_meas N) _
              _ = μ (Aμ N) := setLIntegral_one _
        _ < ⊤ := by
            apply ENNReal.mul_lt_top
            · apply ENNReal.rpow_lt_top_of_nonneg (le_of_lt hp_pos)
              exact (ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (hAν_fin N)).ne
            · exact hAμ_fin N
    -- Now derive I < ⊤ from hIN_tendsto and finiteness of I_N:
    -- but I = ⊤ by hypothesis. We derive a contradiction via I_N^(1/p) ≤ R_N ≤ R < ⊤.
    -- This bounds I_N ≤ R^p, so lim I_N ≤ R^p < ⊤, contradicting I = ⊤.
    exfalso
    -- For each N, I_N ≤ R^p.
    have hIN_le_Rp : ∀ N, ∫⁻ x, (∫⁻ y, F_N N x y ∂ν) ^ p ∂μ ≤ R ^ p := by
      intro N
      set IN := ∫⁻ x, (∫⁻ y, F_N N x y ∂ν) ^ p ∂μ with hIN_def
      set RN := ∫⁻ y, (∫⁻ x, F_N N x y ^ p ∂μ) ^ (1 / p) ∂ν with hRN_def
      have hIN_fin : IN ≠ ⊤ := (hIN_finite N).ne
      have hIN_bd : IN ≤ RN * IN ^ (1 / q) := by
        have := hIN_bound N
        show IN ≤ RN * IN ^ (1 / q)
        convert this using 0
      by_cases hIN_zero : IN = 0
      · rw [hIN_zero]
        exact zero_le _
      have hIN_pos : 0 < IN := pos_iff_ne_zero.mpr hIN_zero
      have hINq_ne_zero : IN ^ (1 / q) ≠ 0 :=
        (ENNReal.rpow_pos hIN_pos hIN_fin).ne'
      have hINq_ne_top : IN ^ (1 / q) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hIN_fin
      -- IN ≤ RN · IN^(1/q) ⟹ IN^(1/p) ≤ RN
      have hdiv : IN / IN ^ (1 / q) ≤ RN := by
        rw [ENNReal.div_le_iff hINq_ne_zero hINq_ne_top]
        exact hIN_bd
      -- IN / IN^(1/q) = IN^(1/p)
      have hquot : IN / IN ^ (1 / q) = IN ^ (1 / p) := by
        have h1pq : (1 : ℝ) / p + 1 / q = 1 := by
          have h := hpq.inv_add_inv_eq_one
          rw [← one_div, ← one_div] at h; exact h
        have hIN_as : IN = IN ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        calc IN / IN ^ (1 / q)
            = IN ^ (1 : ℝ) / IN ^ (1 / q) := by rw [← hIN_as]
          _ = IN ^ (1 / p + 1 / q) / IN ^ (1 / q) := by rw [h1pq]
          _ = IN ^ (1 / p) * IN ^ (1 / q) / IN ^ (1 / q) := by
              rw [ENNReal.rpow_add _ _ hIN_zero hIN_fin]
          _ = IN ^ (1 / p) := by
              rw [mul_div_assoc,
                  ENNReal.div_self hINq_ne_zero hINq_ne_top, mul_one]
      rw [hquot] at hdiv
      -- IN^(1/p) ≤ RN ≤ R ⟹ IN ≤ R^p
      have h_IN_pow : IN = (IN ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp_pos.ne',
            ENNReal.rpow_one]
      rw [h_IN_pow]
      apply ENNReal.rpow_le_rpow _ (le_of_lt hp_pos)
      exact le_trans hdiv (hR_N_le N)
    -- Pass to limit: I ≤ R^p.
    have hI_le : I ≤ R ^ p := by
      have := le_of_tendsto' hIN_tendsto hIN_le_Rp
      exact this
    -- But I = ⊤ and R^p ≠ ⊤ (since R < ⊤).
    have hRp_ne_top : R ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (le_of_lt hp_pos) hR_top
    rw [hI_top] at hI_le
    exact hRp_ne_top (top_le_iff.mp hI_le)
  -- Generic case: 0 < I < ⊤.
  push_neg at hI_top
  have hI_pos : 0 < I := pos_iff_ne_zero.mpr hI_zero
  have hIq_ne_zero : I ^ (1 / q) ≠ 0 :=
    (ENNReal.rpow_pos hI_pos hI_top).ne'
  have hIq_ne_top : I ^ (1 / q) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_top
  have hdiv : I / I ^ (1 / q) ≤ R := by
    rw [ENNReal.div_le_iff hIq_ne_zero hIq_ne_top]
    exact hkey
  have hquot : I / I ^ (1 / q) = I ^ (1 / p) := by
    have h1pq : (1 : ℝ) / p + 1 / q = 1 := by
      have h := hpq.inv_add_inv_eq_one
      rw [← one_div, ← one_div] at h; exact h
    have hI_as : I = I ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
    calc I / I ^ (1 / q)
        = I ^ (1 : ℝ) / I ^ (1 / q) := by rw [← hI_as]
      _ = I ^ (1 / p + 1 / q) / I ^ (1 / q) := by rw [h1pq]
      _ = I ^ (1 / p) * I ^ (1 / q) / I ^ (1 / q) := by
          rw [ENNReal.rpow_add _ _ hI_zero hI_top]
      _ = I ^ (1 / p) := by
          rw [mul_div_assoc,
              ENNReal.div_self hIq_ne_zero hIq_ne_top, mul_one]
  rw [hquot] at hdiv
  exact hdiv

end Core

end LpSpaces
