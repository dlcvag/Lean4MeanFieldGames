/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.DeformationStraussBasis

/-!
# Strauss's inequality for `C¹` fields, by Gagliardo's argument

For `N ≥ 2` and a `C¹` compactly supported field `φ : ℝ^N → ℝ^N`, the `L^{N/(N-1)}` norm of `φ`
is bounded by a constant times `∑ₖ ∫ |⟪Dφ wₖ, wₖ⟫|`, where `wₖ = straussVec N k` are the vectors
of `DeformationStraussBasis`. The proof follows Gagliardo and the proof of the
Gagliardo–Nirenberg–Sobolev inequality in Mathlib
(`Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean`), and has five steps.

* `enorm_le_lintegral_deriv`: a `C¹` compactly supported function of one variable is bounded by
  the integral of its derivative.
* For an `N`-subset `B` of the index set, the vectors `wₖ`, `k ∈ B`, form a basis, and the
  coordinates `⟪φ, wₖ⟫` are controlled along the grid lines of that basis by the strains
  `⟪Dφ wₖ, wₖ⟫`.
* The grid-lines lemma `MeasureTheory.lintegral_prod_lintegral_pow_le` bounds the integral of the
  product, and a linear change of variables brings it back to `ℝ^N`
  (`exists_const_subset`).
* `strauss_c1` sums over the subsets, using `ofReal_norm_rpow_le_sum_prod`.
* `strauss_c1_one` is the case `N = 1`, with constant `1`.
-/

set_option autoImplicit false

open MeasureTheory Set Function Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace AnalysisBase.BoundedVariation.StraussGagliardo

open StraussBasis

/-- **Line bound.** A `C¹` compactly supported function of one variable is bounded at every point
by the integral of the norm of its derivative. -/
theorem enorm_le_lintegral_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (t : ℝ) : ‖g t‖ₑ ≤ ∫⁻ s, ‖deriv g s‖ₑ :=
  (HasCompactSupport.enorm_le_lintegral_Ici_deriv hg hc t).trans
    (setLIntegral_le_lintegral _ _)

/-- **Change of variables.** For a continuous linear equivalence `T : ℝ^ι ≃ ℝ^N`, integrals over
`ℝ^ι` of `g ∘ T` are a fixed positive finite multiple of integrals of `g`. -/
theorem exists_lintegral_comp_equiv {ι : Type*} [Fintype ι] {N : ℕ} (T : (ι → ℝ) ≃L[ℝ] E N) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ g : E N → ℝ≥0∞, Measurable g →
      ∫⁻ y, g (T y) = c * ∫⁻ x, g x := by
  have h := Measure.isAddLeftInvariant_eq_smul (Measure.map T (volume : Measure (ι → ℝ)))
    (volume : Measure (E N))
  refine ⟨(Measure.addHaarScalarFactor (Measure.map T (volume : Measure (ι → ℝ)))
    (volume : Measure (E N)) : ℝ≥0∞), ?_, ENNReal.coe_ne_top, fun g hg => ?_⟩
  · simpa using (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (Measure.map T (volume : Measure (ι → ℝ))) (volume : Measure (E N))).ne'
  · have h1 := congrArg (fun μ : Measure (E N) => ∫⁻ x, g x ∂μ) h
    simp only [ENNReal.smul_def, lintegral_smul_measure, smul_eq_mul] at h1
    rw [← h1, lintegral_map hg T.continuous.measurable]


/-- **The estimate for one `N`-subset.** For an `N`-subset `B`, the integral of
`∏_{k ∈ B} |⟪φ, wₖ⟫|^{1/(N-1)}` is bounded, with a constant depending only on `B`, by the
`N/(N-1)`th power of the total `L¹` norm of the strains `⟪Dφ wₖ, wₖ⟫`, `k ∈ B`. -/
theorem exists_const_subset {N : ℕ} (hN : 2 ≤ N) (B : Finset (Fin (2 * N - 1)))
    (hB : B.card = N) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ φ : E N → E N, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫⁻ x, ∏ k ∈ B, ‖⟪φ x, straussVec N k⟫‖ₑ ^ (1 / ((N : ℝ) - 1)) ≤
        K * (∑ k ∈ B, ∫⁻ x, ‖⟪fderiv ℝ φ x (straussVec N k), straussVec N k⟫‖ₑ) ^
          ((N : ℝ) / ((N : ℝ) - 1)) := by
  classical
  have hli := straussVec_linearIndependent N B hB
  have : Nonempty B := (Finset.card_pos.1 (by omega)).to_subtype
  have hcard : Fintype.card B = Module.finrank ℝ (E N) := by simp [hB]
  let bas : Module.Basis B ℝ (E N) := basisOfLinearIndependentOfCardEqFinrank hli hcard
  let T : (B → ℝ) ≃L[ℝ] E N := bas.equivFunL.symm
  have hT : ∀ y, T y = ∑ k, y k • straussVec N k := by
    intro y
    rw [show T y = bas.equivFun.symm y from rfl, Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [bas]
  have hTs : ∀ k : B, T (Pi.single k 1) = straussVec N k := by
    intro k
    rw [hT]
    simp [Pi.single_apply]
  obtain ⟨c, hc0, hct, hcv⟩ := exists_lintegral_comp_equiv T
  refine ⟨c⁻¹ * c ^ ((N : ℝ) / ((N : ℝ) - 1)), ?_, ?_⟩
  · have hp0 : 0 ≤ (N : ℝ) / ((N : ℝ) - 1) := by
      have : (1 : ℝ) < N := by exact_mod_cast hN
      exact div_nonneg (by linarith) (by linarith)
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc0) (ENNReal.rpow_ne_top_of_nonneg hp0 hct)
  intro φ hφ hφc
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  set q : ℝ := 1 / ((N : ℝ) - 1) with hq
  set p : ℝ := (N : ℝ) / ((N : ℝ) - 1) with hp
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg zero_le_one (by linarith)
  have hp0 : 0 ≤ p := by rw [hp]; exact div_nonneg (by linarith) (by linarith)
  set w : B → E N := fun k => straussVec N k with hw
  let s : B → E N → ℝ≥0∞ := fun k x => ‖⟪fderiv ℝ φ x (w k), w k⟫‖ₑ
  let F : E N → ℝ≥0∞ := fun x => ∑ k, s k x
  let G : E N → ℝ≥0∞ := fun x => ∏ k : B, ‖⟪φ x, w k⟫‖ₑ ^ q
  have hsm : ∀ k, Measurable (s k) := fun k =>
    (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
      continuous_const).measurable.enorm
  have hFm : Measurable F := Finset.measurable_sum _ fun k _ => hsm k
  have hGm : Measurable G := Finset.measurable_prod _ fun k _ =>
    ((hφ.continuous.inner continuous_const).measurable.enorm).pow_const q
  have hline : ∀ (y : B → ℝ) (k : B), ‖⟪φ (T y), w k⟫‖ₑ ≤ ∫⁻ t, F (T (update y k t)) := by
    intro y k
    set g : ℝ → ℝ := fun t => ⟪φ (T (update y k t)), w k⟫ with hg
    have hmap : ContDiff ℝ 1 (fun t : ℝ => T (update y k t)) :=
      T.contDiff.comp (contDiff_update 1 y k)
    have hgd : ContDiff ℝ 1 g := (hφ.comp hmap).inner ℝ contDiff_const
    have hgc : HasCompactSupport g := by
      have h1 : HasCompactSupport (fun t => φ (T (update y k t))) :=
        hφc.comp_isClosedEmbedding
          (T.toHomeomorph.isClosedEmbedding.comp (isClosedEmbedding_update y k))
      exact h1.comp_left (g := fun v : E N => ⟪v, w k⟫) (by simp)
    have hderiv : ∀ t, deriv g t = ⟪fderiv ℝ φ (T (update y k t)) (w k), w k⟫ := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => T (update y k t)) (w k) t := by
        have := T.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update y k t)
        rwa [T.coe_coe, hTs] at this
      have h2 : HasDerivAt (fun t : ℝ => φ (T (update y k t)))
          (fderiv ℝ φ (T (update y k t)) (w k)) t :=
        ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h1
      have h3 := h2.inner ℝ (hasDerivAt_const t (w k))
      simpa using h3.deriv
    calc ‖⟪φ (T y), w k⟫‖ₑ = ‖g (y k)‖ₑ := by simp [g]
      _ ≤ ∫⁻ t, ‖deriv g t‖ₑ := enorm_le_lintegral_deriv hgd hgc _
      _ ≤ ∫⁻ t, F (T (update y k t)) := lintegral_mono fun t => by
          rw [hderiv]
          exact Finset.single_le_sum (f := fun j => s j (T (update y k t)))
            (fun _ _ => zero_le) (mem_univ k)
  have hcardR : (Fintype.card B : ℝ) = N := by simp [hB]
  have hH : Real.HolderConjugate (Fintype.card B : ℝ) p := by
    rw [hcardR, hp]
    exact Real.HolderConjugate.conjExponent hN1
  have hgrid : ∫⁻ y, G (T y) ≤ (∫⁻ y, F (T y)) ^ p := by
    calc ∫⁻ y, G (T y)
        ≤ ∫⁻ y : B → ℝ, ∏ k : B, (∫⁻ t, F (T (update y k t))) ^ q :=
          lintegral_mono fun y => Finset.prod_le_prod fun k _ =>
            ENNReal.rpow_le_rpow (hline y k) hq0
      _ ≤ (∫⁻ y, F (T y)) ^ p := by
          have := lintegral_prod_lintegral_pow_le (fun _ : B => (volume : Measure ℝ)) hH
            (f := fun y : B → ℝ => F (T y)) (hFm.comp T.continuous.measurable)
          rw [volume_pi]
          simpa [Fintype.card_coe, hB, hq] using this
  have hFint : ∫⁻ y, F (T y) = c * ∑ k : B, ∫⁻ x, s k x := by
    rw [hcv F hFm]
    congr 1
    exact lintegral_finsetSum _ fun k _ => hsm k
  rw [hcv G hGm, hFint] at hgrid
  have hS : ∑ k : B, ∫⁻ x, s k x = ∑ k ∈ B, ∫⁻ x, ‖⟪fderiv ℝ φ x (straussVec N k),
      straussVec N k⟫‖ₑ := Finset.sum_coe_sort B fun k => ∫⁻ x, ‖⟪fderiv ℝ φ x
        (straussVec N k), straussVec N k⟫‖ₑ
  have hP : ∫⁻ x, ∏ k ∈ B, ‖⟪φ x, straussVec N k⟫‖ₑ ^ q = ∫⁻ x, G x := by
    refine lintegral_congr fun x => ?_
    exact (Finset.prod_coe_sort B fun k => ‖⟪φ x, straussVec N k⟫‖ₑ ^ q).symm
  rw [hP, ← hS]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0] at hgrid
  calc ∫⁻ x, G x = c⁻¹ * (c * ∫⁻ x, G x) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    _ ≤ c⁻¹ * (c ^ p * (∑ k : B, ∫⁻ x, s k x) ^ p) := by gcongr
    _ = _ := by rw [← mul_assoc, mul_comm c⁻¹, mul_assoc]


/-- The exponent `N/(N-1)` in `ℝ≥0∞` is the image of the real number `N/(N-1)`. -/
theorem ennreal_exponent {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ≥0∞) / ((N : ℝ≥0∞) - 1) = ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - 1)) := by
  have h1 : (1 : ℝ) < N := by exact_mod_cast hN
  rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_sub _ zero_le_one]
  simp

/-- **Strauss's inequality for `C¹` fields, `N ≥ 2`.** The `L^{N/(N-1)}` norm of a `C¹` compactly
supported field is bounded by a constant times the sum of the `L¹` norms of the strains
`⟪Dφ wₖ, wₖ⟫` along the directions `wₖ = straussVec N k`. -/
theorem strauss_c1 (N : ℕ) (hN : 2 ≤ N) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ φ : E N → E N, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ ((N : ℝ≥0∞) / ((N : ℝ≥0∞) - 1)) volume ≤
        C * ∑ k, ∫⁻ x, ‖⟪fderiv ℝ φ x (straussVec N k), straussVec N k⟫‖ₑ := by
  classical
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  set p : ℝ := (N : ℝ) / ((N : ℝ) - 1) with hp
  set q : ℝ := 1 / ((N : ℝ) - 1) with hq
  have hp0 : 0 < p := div_pos (by linarith) (by linarith)
  set ps : Finset (Finset (Fin (2 * N - 1))) := (univ : Finset (Fin (2 * N - 1))).powersetCard N
    with hps
  obtain ⟨C0, hC0, hC0b⟩ := ofReal_norm_rpow_le_sum_prod N hN
  have hK : ∀ B ∈ ps, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ φ : E N → E N, ContDiff ℝ 1 φ →
      HasCompactSupport φ → ∫⁻ x, ∏ k ∈ B, ‖⟪φ x, straussVec N k⟫‖ₑ ^ q ≤
        K * (∑ k ∈ B, ∫⁻ x, ‖⟪fderiv ℝ φ x (straussVec N k), straussVec N k⟫‖ₑ) ^ p :=
    fun B hB => exists_const_subset hN B (mem_powersetCard.1 hB).2
  choose! K hKtop hK using hK
  have hsum : ∑ B ∈ ps, K B ≠ ⊤ := ENNReal.sum_ne_top.2 hKtop
  refine ⟨(ENNReal.ofReal C0 * ∑ B ∈ ps, K B) ^ (1 / p), ?_, ?_⟩
  · exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp0.le)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum)
  intro φ hφ hφc
  set D := ∑ k, ∫⁻ x, ‖⟪fderiv ℝ φ x (straussVec N k), straussVec N k⟫‖ₑ with hD
  have e1 : ∀ a : ℝ, ENNReal.ofReal |a| = ‖a‖ₑ := fun a => by
    rw [← Real.norm_eq_abs, ofReal_norm]
  have e2 : ∀ v : E N, ENNReal.ofReal (‖v‖ ^ p) = ‖v‖ₑ ^ p := fun v => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  have hpt : ∀ x, ‖φ x‖ₑ ^ p ≤
      ENNReal.ofReal C0 * ∑ B ∈ ps, ∏ k ∈ B, ‖⟪φ x, straussVec N k⟫‖ₑ ^ q := by
    intro x
    have := hC0b (φ x)
    simp only [← hp, ← hq, ← hps, e1, e2] at this
    exact this
  have hmeas : ∀ B : Finset (Fin (2 * N - 1)),
      Measurable (fun x => ∏ k ∈ B, ‖⟪φ x, straussVec N k⟫‖ₑ ^ q) := fun B =>
    Finset.measurable_prod _ fun k _ =>
      ((hφ.continuous.inner continuous_const).measurable.enorm).pow_const q
  have hint : ∫⁻ x, ‖φ x‖ₑ ^ p ≤ (ENNReal.ofReal C0 * ∑ B ∈ ps, K B) * D ^ p := by
    calc ∫⁻ x, ‖φ x‖ₑ ^ p
        ≤ ∫⁻ x, ENNReal.ofReal C0 * ∑ B ∈ ps, ∏ k ∈ B, ‖⟪φ x, straussVec N k⟫‖ₑ ^ q :=
          lintegral_mono hpt
      _ = ENNReal.ofReal C0 * ∑ B ∈ ps, ∫⁻ x, ∏ k ∈ B, ‖⟪φ x, straussVec N k⟫‖ₑ ^ q := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum _ fun B _ => hmeas B]
      _ ≤ ENNReal.ofReal C0 * ∑ B ∈ ps, K B * D ^ p := by
          gcongr with B hB
          refine (hK B hB φ hφ hφc).trans ?_
          gcongr
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ B)
      _ = _ := by rw [← Finset.sum_mul, mul_assoc]
  rw [ennreal_exponent hN, eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top hφ.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  calc (∫⁻ x, ‖φ x‖ₑ ^ p) ^ (1 / p)
      ≤ ((ENNReal.ofReal C0 * ∑ B ∈ ps, K B) * D ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint (one_div_nonneg.2 hp0.le)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- **Strauss's inequality for `C¹` fields, `N = 1`.** In dimension one the sup norm of a `C¹`
compactly supported field is bounded by the `L¹` norm of its strain. -/
theorem strauss_c1_one :
    ∀ φ : E 1 → E 1, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ ⊤ volume ≤ ∫⁻ x, ‖⟪fderiv ℝ φ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)),
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫‖ₑ := by
  intro φ hφ hφc
  set e : E 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he
  set ψ : ℝ → E 1 := fun t => WithLp.toLp 2 (fun _ : Fin 1 => t) with hψdef
  have hψ : ∀ t, ψ t = t • e := by
    intro t
    ext i
    fin_cases i
    simp [ψ, e]
  have hψf : ψ = fun t => t • e := funext hψ
  have he0 : e ≠ 0 := by simp [e]
  have hmp : MeasureTheory.MeasurePreserving ψ volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hψc : ContDiff ℝ 1 ψ := by
    rw [hψf]
    exact contDiff_id.smul contDiff_const
  have hce : Topology.IsClosedEmbedding ψ := by
    rw [hψf]
    exact isClosedEmbedding_smul_left he0
  set g : ℝ → ℝ := fun t => ⟪φ (ψ t), e⟫ with hg
  have hgd : ContDiff ℝ 1 g := (hφ.comp hψc).inner ℝ contDiff_const
  have hgc : HasCompactSupport g :=
    (hφc.comp_isClosedEmbedding hce).comp_left (g := fun v : E 1 => ⟪v, e⟫) (by simp)
  have hderiv : ∀ t, deriv g t = ⟪fderiv ℝ φ (ψ t) e, e⟫ := by
    intro t
    have h1 : HasDerivAt ψ e t := by
      rw [hψf]
      simpa using (hasDerivAt_id t).smul_const e
    have h2 : HasDerivAt (fun t : ℝ => φ (ψ t)) (fderiv ℝ φ (ψ t) e) t :=
      ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := h2.inner ℝ (hasDerivAt_const t e)
    simpa using h3.deriv
  have hnorm : ∀ v : E 1, ‖v‖ₑ = ‖⟪v, e⟫‖ₑ := by
    intro v
    have h1 : ‖v‖ = |⟪v, e⟫| := by
      simp [EuclideanSpace.norm_eq, e, EuclideanSpace.inner_single_right, Real.sqrt_sq_eq_abs]
    rw [← ofReal_norm, h1, ← Real.norm_eq_abs, ofReal_norm]
  have hx : ∀ x : E 1, ψ (x 0) = x := by
    intro x
    ext i
    fin_cases i
    simp [ψ]
  have hbound : ∀ x : E 1, ‖φ x‖ₑ ≤ ∫⁻ y, ‖⟪fderiv ℝ φ y e, e⟫‖ₑ := by
    intro x
    calc ‖φ x‖ₑ = ‖g (x 0)‖ₑ := by rw [hnorm, hg]; simp only [hx]
      _ ≤ ∫⁻ t, ‖deriv g t‖ₑ := enorm_le_lintegral_deriv hgd hgc _
      _ = ∫⁻ t, ‖⟪fderiv ℝ φ (ψ t) e, e⟫‖ₑ := by simp_rw [hderiv]
      _ = _ := hmp.lintegral_comp
          (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
            continuous_const).measurable.enorm
  rw [eLpNorm_exponent_top hφ.continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ hbound)

end AnalysisBase.BoundedVariation.StraussGagliardo
