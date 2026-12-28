/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.BoundaryHolderNorm
import Papers.GomesRicciardi2026.BoundaryHolderTrace
import Papers.GomesRicciardi2026.RelaxationInitial

/-!
# `BoundaryHolder` proved: the Hölder estimate up to the boundary by the even reflection

Record: `docs/proposals/GR-BOUNDARY-HOLDER.md`.

The author's answer to the open point `gap:boundary-holder`: the estimate up to the boundary is
obtained by applying the interior lemma `lem:holder` to the even reflection of the pair across the
faces of the box. The proof follows it:

* the reflected pair is admissible on the expanded box (`recovery_step_one`, uses `HypothesisEven`);
* its mollification `ũ_ε = mollU` is smooth and satisfies the Hamilton–Jacobi inequality at every
  point of the enlarged box `V ⊇ Ω̄` (`mollU_inequality_V`, uses `HypothesisHolder`, item 6.5, for
  the error, and the continuous extension `Hext` of `H` to `Ω̄` on the interfaces);
* the smooth Hölder estimate (`mollU_holder`, `holder_time_smooth` of the library, item 7) between
  interior times, at points of the original box, which is at distance `min ℓᵢ / 2` from `∂V`, with a
  constant independent of `ε` and of the pair;
* `ε → 0` and `s' → 0` (`initial_bound_of_approx`, with the `L¹` convergence of the slices to the
  trace, `HasBoxBV.tendsto_L1_initial`).

**`boundaryHolder`**: `BoundaryHolder a b T H uT q r` from `Hypothesis`, `HypothesisEven` and
`HypothesisHolder`, with no further hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function Papers.GomesRicciardi2026
open scoped ContDiff ENNReal

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- **`BoundaryHolder`** (`gap:boundary-holder`, paper 1765–1774): the one-sided Hölder estimate
in time up to the boundary, with constants depending only on the data, for every admissible pair of
the class `𝒦`. Hypotheses: `Hypothesis`, `HypothesisEven`, `HypothesisHolder`. -/
theorem boundaryHolder (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) : BoundaryHolder a b T H uT q r := by
  obtain ⟨⟨θ, ς, CH, hθ, hς, hς1, hθς, hH⟩, h7⟩ := hHold
  have hab := hp.box_nondeg
  have hq := hp.q_gt
  have hr := hp.r_gt
  have hN : 0 < N := hp.dim_pos
  have hT := hp.time_pos
  have hCH : 0 ≤ |CH| := abs_nonneg _
  have hH' : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ |CH| * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς := by
    intro x hx y hy ξ
    refine (hH x hx y hy ξ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CH)
      (Real.rpow_nonneg (by linarith [vnorm_nonneg ξ]) _)) (Real.rpow_nonneg (vnorm_nonneg _) _)
  have hθr : θ ≤ r := by
    have h1 : θ ≤ θ * ((N : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      nlinarith
    have h2 : r * ς ≤ r := by nlinarith
    linarith
  -- the side `m` of the smallest face
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min (fun i : Fin N => b i - a i)
  have hm : 0 < b i0 - a i0 := by linarith [hab i0]
  have hmab : ∀ i, b i0 - a i0 ≤ b i - a i := hi0
  set m : ℝ := b i0 - a i0 with hmdef
  obtain ⟨ε, hε, hε1, hεab, hε0⟩ := exists_scales hp
  obtain ⟨C', hC'⟩ := mollU_holder hp hHe hCH hθ hθr hς hH' h7 hm hmab
  obtain ⟨lam, -, hlam⟩ := exists_lambda hp
  have hκ : 0 < holderKappa N q r := holderKappa_pos hq hr h7
  refine ⟨|C'| * (foldConst N q + 2), holderKappa N q r, hκ, fun d hd => ?_⟩
  set P : ℝ≥0∞ := ENNReal.ofReal (conjExp q) with hP
  set E : ℝ := (eLpNorm d.α P (cylMeasure a b T)).toReal with hE
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hfc := foldConst_nonneg N q
  set Kc : ℝ := |C'| * (foldConst N q * E + 2) with hKc
  have hnorm := mollA_norm_bound hp hHe hθ hς hθς hd hlam hCH hε hε1 hε0 hm hmab
  have hn : ∀ᶠ n in atTop, ∀ s' s : ℝ, 0 < s' → s' < s → s < T → ∀ x ∈ boxOpen a b,
      mollU a b T (ε n) lam (hε n) uT d (s', x) ≤
        mollU a b T (ε n) lam (hε n) uT d (s, x) + Kc * s ^ holderKappa N q r := by
    filter_upwards [hnorm, hε0.eventually (gt_mem_nhds (half_pos hm))] with n hn1 hn2
    intro s' s hs' hss' hsT x hx
    have hε2 : 2 * ε n ≤ m := by linarith
    have key := hC' hd hlam (hε n) hε2 hs' hss' hsT (x := x)
      (AnalysisBase.Domains.boxOpen_subset_Icc a b hx)
    set A : SpaceTime N → ℝ := fun z => mollA a b T (ε n) (hε n) d z +
      omegaBound a b T (ε n) lam uT d |CH| θ ς r with hA
    have hAc : Continuous A :=
      (mollA_contDiff hp hHe hd hlam (hε n)).continuous.add continuous_const
    set M : ℝ := (eLpNorm A P (volume.restrict (Ioo s' s ×ˢ enlargedBox a b))).toReal with hM
    have hfin : eLpNorm A P (volume.restrict (Ioo 0 T ×ˢ enlargedBox a b)) ≠ ⊤ :=
      (memLp_continuous_box hAc P 0 T (fun i => a i - (b i - a i) / 2)
        (fun i => b i + (b i - a i) / 2)).eLpNorm_lt_top.ne
    have hM1 : M ≤ (eLpNorm A P (volume.restrict (Ioo 0 T ×ˢ enlargedBox a b))).toReal :=
      ENNReal.toReal_mono hfin (eLpNorm_mono_measure _ (Measure.restrict_mono
        (prod_mono (Ioo_subset_Ioo hs'.le hsT.le) subset_rfl) le_rfl))
    have hM2 : M ≤ foldConst N q * E + 1 := hM1.trans hn1
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have key' : mollU a b T (ε n) lam (hε n) uT d (s', x) ≤
        mollU a b T (ε n) lam (hε n) uT d (s, x) + C' * (s - s') ^ holderKappa N q r * (M + 1) :=
      key
    have hs0 : 0 ≤ (s - s') ^ holderKappa N q r := Real.rpow_nonneg (by linarith) _
    have hle : (s - s') ^ holderKappa N q r ≤ s ^ holderKappa N q r :=
      Real.rpow_le_rpow (by linarith) (by linarith) hκ.le
    have h1 : C' * (s - s') ^ holderKappa N q r * (M + 1) ≤
        |C'| * (s - s') ^ holderKappa N q r * (M + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C') hs0) (by linarith)
    have h2 : (s - s') ^ holderKappa N q r * (M + 1) ≤
        s ^ holderKappa N q r * (foldConst N q * E + 2) :=
      mul_le_mul hle (by linarith) (by linarith) (Real.rpow_nonneg (by linarith) _)
    have h3 : |C'| * (s - s') ^ holderKappa N q r * (M + 1) ≤ Kc * s ^ holderKappa N q r := by
      calc |C'| * (s - s') ^ holderKappa N q r * (M + 1)
          = |C'| * ((s - s') ^ holderKappa N q r * (M + 1)) := by ring
        _ ≤ |C'| * (s ^ holderKappa N q r * (foldConst N q * E + 2)) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = Kc * s ^ holderKappa N q r := by rw [hKc]; ring
    linarith
  have hbv := hd.bv.toHasBoxBV
  have hsm : ∀ n, Continuous (mollU a b T (ε n) lam (hε n) uT d) := fun n =>
    (mollU_contDiff hp hHe hd hlam (hε n)).continuous
  have hmain := initial_bound_of_approx hT hd.bv.integrable_u hd.bv.integrable_u0
    (hbv.tendsto_L1_initial hT) hsm (tendsto_mollU hp hHe hd hlam hε hε1 hεab hε0) hκ hn
  filter_upwards [hmain, ae_restrict_mem (measurableSet_cylinder a b T)] with z hz hzc
  have hz0 : 0 ≤ z.1 ^ holderKappa N q r := Real.rpow_nonneg hzc.1.1.le _
  have hKle : Kc ≤ |C'| * (foldConst N q + 2) * (E + 1) := by
    rw [hKc]
    nlinarith [abs_nonneg C', hfc, hE0, mul_nonneg hfc hE0, mul_nonneg (abs_nonneg C') hE0]
  calc d.u0 z.2 ≤ d.v z + Kc * z.1 ^ holderKappa N q r := hz
    _ ≤ d.v z + (|C'| * (foldConst N q + 2) * (E + 1)) * z.1 ^ holderKappa N q r := by
        linarith [mul_le_mul_of_nonneg_right hKle hz0]
    _ = d.v z + |C'| * (foldConst N q + 2) * z.1 ^ holderKappa N q r * (E + 1) := by ring

end GomesRicciardiChallenge

end
