/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LateralHolderMoll
import Papers.GomesRicciardi2026.BoundaryHolderMain
import Papers.GomesRicciardi2026.RelaxedExistenceBounds
import Papers.GomesRicciardi2026.RelaxedExistenceClip

/-!
# `LateralHolder` proved: the estimate up to the boundary, between `t` and `T`, by reflection

Record: `docs/proposals/GR-LATERAL-HOLDER.md`.

* `lateral_pointwise`: for `v ∈ C¹(Q̄_T)` with `v(T) = u_T` and `-v_t + H(x,∇v) ≤ S`,
  `v(s,x) ≤ u_T(x) + K (‖S‖_{L^{q'}} + 1) (T-s)^κ` for **every** `s ∈ (0,T)` and **every**
  `x ∈ Ω̄` (the smooth estimate `mollU_holder_T` between `s` and `T` for the mollified reflected
  pair of `relaxedDataSrc H v S`, then `ε → 0` pointwise: `mollU_tendsto_interior` and
  `mollU_terminal_le`);
* `lateralHolder : LateralHolder a b T H uT q` from `Hypothesis`, `HypothesisEven`,
  `HypothesisHolder`, with no further hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function Papers.GomesRicciardi2026
open scoped ContDiff ENNReal

namespace GomesRicciardiChallenge

section Pointwise

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- **The pointwise one-sided Hölder estimate up to the boundary, between `s` and `T`.** There are
`K ≥ 0` and `κ > 0`, depending only on the data, such that for every `v ∈ C¹(Q̄_T)` with
`v(T) = u_T` and every `S ∈ L^{q'}` with `-v_t + H(x,∇v) ≤ S` in `Q_T`,
`v(s,x) ≤ u_T(x) + K (‖S‖_{L^{q'}} + 1) (T-s)^κ` for all `s ∈ (0,T)`, `x ∈ Ω̄`.
Hypotheses: `Hypothesis`, `HypothesisEven`, `HypothesisHolder`. -/
theorem lateral_pointwise (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r) :
    ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧ ∀ (v : C1Cyl a b T) (S : SpaceTime N → ℝ),
      v ∈ termSet a b T uT →
      MemLp S (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) →
      (∀ z ∈ cylinder a b T, -(v.dt z) + H z.2 (v.grad z) ≤ S z) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Icc a b, v.val (s, x) ≤ uT x +
        K * ((eLpNorm S (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)).toReal + 1) *
          (T - s) ^ κ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hp.dim_pos; omega⟩
  obtain ⟨⟨θ, ς, CH, hθ, hς, hς1, hθς, hH⟩, h7⟩ := hHold
  have hab := hp.box_nondeg
  have hq := hp.q_gt
  have hr := hp.r_gt
  have hN : 0 < n + 1 := hp.dim_pos
  have hT := hp.time_pos
  have hCH : 0 ≤ |CH| := abs_nonneg _
  have hH' : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point (n + 1),
      |H x ξ - H y ξ| ≤ |CH| * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς := by
    intro x hx y hy ξ
    refine (hH x hx y hy ξ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CH)
      (Real.rpow_nonneg (by linarith [vnorm_nonneg ξ]) _)) (Real.rpow_nonneg (vnorm_nonneg _) _)
  have hθr : θ ≤ r := by
    have h1 : θ ≤ θ * (((n + 1 : ℕ) : ℝ) + 1) := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
        linarith [(Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
      nlinarith
    have h2 : r * ς ≤ r := by nlinarith
    linarith
  have : Nonempty (Fin (n + 1)) := ⟨⟨0, hN⟩⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min (fun i : Fin (n + 1) => b i - a i)
  have hm : 0 < b i0 - a i0 := by linarith [hab i0]
  have hmab : ∀ i, b i0 - a i0 ≤ b i - a i := hi0
  set m : ℝ := b i0 - a i0 with hmdef
  obtain ⟨ε, hε, hε1, hεab, hε0⟩ := exists_scales hp
  obtain ⟨C', hC'⟩ := mollU_holder_T hp hHe hCH hθ hθr hς hH' h7 hm hmab
  obtain ⟨lam, -, hlam⟩ := exists_lambda hp
  obtain ⟨L, hL⟩ := hp.uT_c1.exists_lipschitzOnWith (by norm_num)
    (convex_pi fun i _ => convex_Icc _ _) (isCompact_univ_pi fun i => isCompact_Icc)
  rw [boxClosed_eq_Icc] at hL
  have hκ : 0 < holderKappa (n + 1) q r := holderKappa_pos hq hr h7
  refine ⟨|C'| * (foldConst (n + 1) q + 2), holderKappa (n + 1) q r, ?_, hκ,
    fun v S hv hS hHJ s hs x hx => ?_⟩
  · have := foldConst_nonneg (n + 1) q
    positivity
  set P : ℝ≥0∞ := ENNReal.ofReal (conjExp q) with hP
  set E : ℝ := (eLpNorm S P (cylMeasure a b T)).toReal with hE
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hfc := foldConst_nonneg (n + 1) q
  have hae : ∀ᵐ z ∂(cylMeasure a b T), -(v.dt z) + H z.2 (v.grad z) ≤ S z := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz using hHJ z hz
  have hd := relaxedDataSrc_admissible hp v hv hS hae
  set d := relaxedDataSrc H v S with hddef
  have hdα : d.α = S := rfl
  have hdv : d.v = v.val := rfl
  have hnorm := mollA_norm_bound hp hHe hθ hς hθς hd hlam hCH hε hε1 hε0 hm hmab
  rw [hdα] at hnorm
  set Kc : ℝ := |C'| * (foldConst (n + 1) q * E + 2) with hKc
  have hsT : s < T := hs.2
  have hs0 : 0 < s := hs.1
  have hxI : x ∈ Icc a b := hx
  have hn : ∀ᶠ k in atTop,
      mollU a b T (ε k) lam (hε k) uT d (s, x) ≤
        uT x + (3 * |lam| + L) * ε k + Kc * (T - s) ^ holderKappa (n + 1) q r := by
    filter_upwards [hnorm, hε0.eventually (gt_mem_nhds (half_pos hm))] with k hk1 hk2
    have hε2 : 2 * ε k ≤ m := by linarith
    have key := hC' hd hlam (hε k) hε2 hs0 hsT le_rfl hxI
    have hterm := mollU_terminal_le hp hHe hd hlam hL (hε k) (fun i => by linarith [hmab i]) hxI
    set A : SpaceTime (n + 1) → ℝ := fun z => mollA a b T (ε k) (hε k) d z +
      omegaBound a b T (ε k) lam uT d |CH| θ ς r with hA
    have hAc : Continuous A :=
      (mollA_contDiff hp hHe hd hlam (hε k)).continuous.add continuous_const
    set M : ℝ := (eLpNorm A P (volume.restrict (Ioo s T ×ˢ enlargedBox a b))).toReal with hM
    have hfin : eLpNorm A P (volume.restrict (Ioo 0 T ×ˢ enlargedBox a b)) ≠ ⊤ :=
      (memLp_continuous_box hAc P 0 T (fun i => a i - (b i - a i) / 2)
        (fun i => b i + (b i - a i) / 2)).eLpNorm_lt_top.ne
    have hM1 : M ≤ (eLpNorm A P (volume.restrict (Ioo 0 T ×ˢ enlargedBox a b))).toReal :=
      ENNReal.toReal_mono hfin (eLpNorm_mono_measure _ (Measure.restrict_mono
        (prod_mono (Ioo_subset_Ioo hs0.le le_rfl) subset_rfl) le_rfl))
    have hM2 : M ≤ foldConst (n + 1) q * E + 1 := hM1.trans hk1
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have key' : mollU a b T (ε k) lam (hε k) uT d (s, x) ≤
        mollU a b T (ε k) lam (hε k) uT d (T, x) +
          C' * (T - s) ^ holderKappa (n + 1) q r * (M + 1) := key
    have hs0' : 0 ≤ (T - s) ^ holderKappa (n + 1) q r := Real.rpow_nonneg (by linarith) _
    have h1 : C' * (T - s) ^ holderKappa (n + 1) q r * (M + 1) ≤
        |C'| * (T - s) ^ holderKappa (n + 1) q r * (M + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C') hs0')
        (by linarith)
    have h2 : |C'| * (T - s) ^ holderKappa (n + 1) q r * (M + 1) ≤
        Kc * (T - s) ^ holderKappa (n + 1) q r := by
      calc |C'| * (T - s) ^ holderKappa (n + 1) q r * (M + 1)
          = ((T - s) ^ holderKappa (n + 1) q r) * (|C'| * (M + 1)) := by ring
        _ ≤ ((T - s) ^ holderKappa (n + 1) q r) * (|C'| * (foldConst (n + 1) q * E + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hs0'
        _ = Kc * (T - s) ^ holderKappa (n + 1) q r := by rw [hKc]; ring
    linarith
  have hlim : Tendsto (fun k => mollU a b T (ε k) lam (hε k) uT d (s, x)) atTop
      (𝓝 (v.val (s, x))) :=
    mollU_tendsto_interior hp hHe hd hlam hε hε0 hm hmab v.continuousOn_val_Icc hs hxI
  have hg : Tendsto (fun k => uT x + (3 * |lam| + L) * ε k +
      Kc * (T - s) ^ holderKappa (n + 1) q r) atTop
      (𝓝 (uT x + (3 * |lam| + L) * 0 + Kc * (T - s) ^ holderKappa (n + 1) q r)) :=
    ((tendsto_const_nhds.add (hε0.const_mul _)).add tendsto_const_nhds)
  have h1 := le_of_tendsto_of_tendsto hlim hg hn
  rw [mul_zero, add_zero] at h1
  have hKle : Kc ≤ |C'| * (foldConst (n + 1) q + 2) * (E + 1) := by
    rw [hKc]
    nlinarith [abs_nonneg C', hfc, hE0, mul_nonneg hfc hE0, mul_nonneg (abs_nonneg C') hE0]
  have hs1 : 0 ≤ (T - s) ^ holderKappa (n + 1) q r := Real.rpow_nonneg (by linarith) _
  have h2 := mul_le_mul_of_nonneg_right hKle hs1
  linarith

end Pointwise

section Lateral

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- The lateral measure lives on times in `(0,T)`. -/
theorem ae_lateral_time (a b : Point N) (T : ℝ) :
    ∀ᵐ z ∂(lateralMeasure a b T), z.1 ∈ Ioo 0 T := by
  have h : lateralMeasure a b T ((Ioo 0 T)ᶜ ×ˢ (univ : Set (Point N))) = 0 := by
    unfold lateralMeasure
    rw [Measure.prod_prod]
    simp [Measure.restrict_apply measurableSet_Ioo.compl]
  rw [ae_iff]
  refine measure_mono_null ?_ h
  intro z hz
  exact ⟨hz, mem_univ _⟩

/-- **`LateralHolder` is a theorem.** From `Hypothesis`, `HypothesisEven` and `HypothesisHolder`
only: the one-sided Hölder estimate between `t` and `T`, uniform up to `∂Ω` (`lateral_pointwise`,
by the even reflection and the interior `lem:holder`), integrated over the lateral boundary, with
`u_T` bounded. -/
theorem lateralHolder (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r) :
    LateralHolder a b T H uT q := by
  obtain ⟨K, κ, hK, hκ, hpt⟩ := lateral_pointwise hp hHe hHold
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hp.dim_pos; omega⟩
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  obtain ⟨Bu, hBu⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    (by simpa [boxClosed_eq_Icc] using hp.uT_c1.continuousOn)
  set μL := lateralMeasure a b T with hμL
  set D : ℝ := K * T ^ κ with hD
  have hD0 : 0 ≤ D := mul_nonneg hK (Real.rpow_nonneg hT.le _)
  refine ⟨μL.real univ * (|Bu| + D), fun v S hv hS hHJ => ?_⟩
  set E : ℝ := (eLpNorm S (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)).toReal with hE
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hint : Integrable v.val μL :=
    AnalysisBase.BoundedVariation.boxBV_integrable_lateral_of_continuousOn hab
      v.continuousOn_val_Icc
  have hbound : ∀ᵐ z ∂μL, max (v.val z) 0 ≤ |Bu| + D * (E + 1) := by
    filter_upwards [ae_lateralSet a b T (fun i => (hab i).le), ae_lateral_time a b T] with z hz ht
    have hx : z.2 ∈ Icc a b := by
      have := hz.2.1
      simpa [boxClosed_eq_Icc] using this
    have h1 := hpt v S hv hS hHJ z.1 ht z.2 hx
    have h2 : uT z.2 ≤ |Bu| := by
      have := hBu z.2 hx
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self Bu))
    have hTs : (T - z.1) ^ κ ≤ T ^ κ :=
      Real.rpow_le_rpow (by linarith [ht.2]) (by linarith [ht.1]) hκ.le
    have h3 : K * (E + 1) * (T - z.1) ^ κ ≤ D * (E + 1) := by
      calc K * (E + 1) * (T - z.1) ^ κ ≤ K * (E + 1) * T ^ κ :=
            mul_le_mul_of_nonneg_left hTs (by positivity)
        _ = D * (E + 1) := by rw [hD]; ring
    have hv0 : v.val z ≤ |Bu| + D * (E + 1) := by
      have : v.val z = v.val (z.1, z.2) := rfl
      rw [this]; linarith
    exact max_le hv0 (by positivity)
  calc ∫ z, max (v.val z) 0 ∂μL ≤ ∫ _z, (|Bu| + D * (E + 1)) ∂μL :=
        integral_mono_ae hint.pos_part (integrable_const _) hbound
    _ = μL.real univ * (|Bu| + D * (E + 1)) := by
        rw [integral_const, smul_eq_mul]
    _ ≤ μL.real univ * ((|Bu| + D) * (E + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        nlinarith [abs_nonneg Bu]
    _ = μL.real univ * (|Bu| + D) * (E + 1) := by ring

end Lateral

end GomesRicciardiChallenge

end
