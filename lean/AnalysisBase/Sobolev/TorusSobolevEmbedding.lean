/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.SobolevInequalitiesC1
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Sobolev.TorusMorrey
import AnalysisBase.Sobolev.TorusPoincare

/-!
# The Sobolev embedding on the torus

This module proves the continuous Sobolev embeddings for `AnalysisBase.Sobolev.Torus.W1p d p` on the
normalized torus `(UnitAddTorus (Fin d), torusMeasure d)` across all regimes of Brezis, Theorem 9.9
and Corollaries 9.10 and 9.11, together with Theorem 9.12, adapted to `𝕋ᵈ`:

1. **Exponent monotonicity** (`monoExponent`, `torus_sobolev_mono_exponent`): on the probability
   space `𝕋ᵈ`, for `1 ≤ q ≤ p ≤ ∞`, `W^{1,p}(𝕋ᵈ)` embeds contractively into `W^{1,q}(𝕋ᵈ)` while
   preserving values and coordinate weak derivatives almost everywhere.
2. **Subcritical case** (`torus_sobolev_embedding_subcritical` and
   `torus_sobolev_embedding_subcritical_le`): for `1 ≤ p < d` (which forces `d ≥ 2` and `p < ∞`) and
   critical exponent `p* = d * p / (d - p)`, every `u : Torus.W1p d p` satisfies
   `MemLp (Torus.value u) r (torusMeasure d)` and
   `eLpNorm (Torus.value u) r (torusMeasure d) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖` for
   `r = p*`, and hence for every `1 ≤ r ≤ p*`.
3. **Critical and supercritical case** (`torus_sobolev_embedding_ge_dim`): for `d ≥ 2`, `d ≤ p`, and
   every `r ≥ 1` with `r < ∞` or `d < p`, every `u : Torus.W1p d p` belongs to `L^r(𝕋ᵈ)` with
   `eLpNorm (Torus.value u) r (torusMeasure d) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖`. Finite
   targets follow by lowering the exponent to a suitable `p' ∈ [1, d)` with `(p')* ≥ r`; the
   `L^∞` endpoint follows from the smooth Morrey bound and density, lowering `p = ∞` first.
4. **Dimension one** (`torus_sobolev_embedding_dim_one`): for `d = 1` and `1 ≤ p ≤ ∞`, every
   `u : Torus.W1p 1 p` is essentially bounded (`MemLp (Torus.value u) ⊤ (torusMeasure 1)`) with
   `eLpNorm (Torus.value u) ⊤ (torusMeasure 1) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖`.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function Finset Topology
open scoped ENNReal NNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

noncomputable section

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Monotonicity of `Torus.W1p` in the integrability exponent -/

private def lpMonoLinear {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) :
    Lp ℝ p (torusMeasure d) →ₗ[ℝ] Lp ℝ q (torusMeasure d) where
  toFun f := ((Lp.memLp f).mono_exponent hqp).toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (((Lp.memLp (f + g)).mono_exponent hqp)),
      Lp.coeFn_add (((Lp.memLp f).mono_exponent hqp).toLp f)
        (((Lp.memLp g).mono_exponent hqp).toLp g),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hqp),
      MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent hqp),
      Lp.coeFn_add f g] with x hfg hadd hf hg hfg_src
    rw [hfg, hfg_src, Pi.add_apply, hadd, Pi.add_apply, hf, hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_exponent hqp),
      Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hqp).toLp f),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hqp),
      Lp.coeFn_smul c f] with x hcf hsmul hf hcf_src
    simp only [RingHom.id_apply]
    rw [hcf, hcf_src, Pi.smul_apply, hsmul, Pi.smul_apply, hf]

private lemma norm_lpMonoLinear_le {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (f : Lp ℝ p (torusMeasure d)) :
    ‖lpMonoLinear hqp f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).mono_exponent hqp).toLp f‖ ≤ ‖f‖
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hqp))]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hqp)

private def lpMono {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) :
    Lp ℝ p (torusMeasure d) →L[ℝ] Lp ℝ q (torusMeasure d) :=
  (lpMonoLinear hqp).mkContinuous 1 fun f => by simpa using norm_lpMonoLinear_le hqp f

private lemma coeFn_lpMono {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (f : Lp ℝ p (torusMeasure d)) :
    (lpMono hqp f : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hqp)

/-- Continuous linear inclusion `W^{1,p}(𝕋ᵈ) →L[ℝ] W^{1,q}(𝕋ᵈ)` for `1 ≤ q ≤ p ≤ ∞` on the
normalized torus. -/
def monoExponent {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) :
    Torus.W1p d p →L[ℝ] Torus.W1p d q := by
  let ambientMap : Torus.Ambient d p →L[ℝ] Torus.Ambient d q :=
    (lpMono hqp).comp (ContinuousLinearMap.fst ℝ _ _) |>.prod
      (ContinuousLinearMap.pi fun i =>
        (lpMono hqp).comp ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)))
  refine (ambientMap.comp (Torus.weakGradientGraph d p).subtypeL).codRestrict
    (Torus.weakGradientGraph d q) fun u => ?_
  apply (Torus.mem_weakGradientGraph_iff _).mpr
  intro i
  exact (hasWeakDeriv_congr (coeFn_lpMono hqp (Torus.value u)).symm
    (coeFn_lpMono hqp (Torus.gradient i u)).symm).mp (Torus.hasWeakDeriv u i)

/-- Lowering the exponent on the normalized torus does not increase the Sobolev graph norm. -/
theorem norm_monoExponent_le {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (u : Torus.W1p d p) :
    ‖monoExponent hqp u‖ ≤ ‖u‖ := by
  rw [Torus.norm_eq]
  refine max_le ?_ ?_
  · exact (norm_lpMonoLinear_le hqp (Torus.value u)).trans (Torus.norm_value_le u)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => ?_
    exact (norm_lpMonoLinear_le hqp (Torus.gradient i u)).trans (Torus.norm_gradient_le u i)

/-- Lowering the exponent preserves the function representative almost everywhere. -/
theorem value_monoExponent {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (u : Torus.W1p d p) :
    (Torus.value (monoExponent hqp u) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      Torus.value u :=
  coeFn_lpMono hqp (Torus.value u)

/-- Lowering the exponent preserves every coordinate weak derivative almost everywhere. -/
theorem gradient_monoExponent {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (u : Torus.W1p d p) (i : Fin d) :
    (Torus.gradient i (monoExponent hqp u) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      Torus.gradient i u :=
  coeFn_lpMono hqp (Torus.gradient i u)

/-- **Monotonicity of torus Sobolev spaces in the exponent.** For `1 ≤ q ≤ p ≤ ∞` on `𝕋ᵈ`, every
`u ∈ W^{1,p}(𝕋ᵈ)` defines an element `v ∈ W^{1,q}(𝕋ᵈ)` with `‖v‖ ≤ ‖u‖` and the same almost
everywhere value and coordinate weak derivatives. -/
theorem torus_sobolev_mono_exponent {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (u : Torus.W1p d p) :
    ∃ v : Torus.W1p d q,
      ‖v‖ ≤ ‖u‖ ∧
        (Torus.value v : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] Torus.value u ∧
        ∀ i : Fin d,
          (Torus.gradient i v : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
            Torus.gradient i u :=
  ⟨monoExponent hqp u, norm_monoExponent_le hqp u, value_monoExponent hqp u,
    gradient_monoExponent hqp u⟩

/-! ### Section 2: Density extension of smooth `L^q` bounds to `Torus.W1p` -/

private def smoothSub {d : ℕ} (φ₁ φ₂ : SmoothPeriodic d) : SmoothPeriodic d where
  toFun x := φ₁ x - φ₂ x
  smooth := φ₁.smooth.sub φ₂.smooth
  periodic k x := by simp [φ₁.periodic k x, φ₂.periodic k x]

private lemma smoothSub_toTorus {d : ℕ} (φ₁ φ₂ : SmoothPeriodic d) :
    (smoothSub φ₁ φ₂).toTorus = φ₁.toTorus - φ₂.toTorus := rfl

private lemma ofSmooth_smoothSub {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ₁ φ₂ : SmoothPeriodic d) :
    Torus.ofSmooth p (smoothSub φ₁ φ₂) = Torus.ofSmooth p φ₁ - Torus.ofSmooth p φ₂ := by
  apply Torus.value_injective
  apply Lp.ext
  filter_upwards [Torus.value_ofSmooth p (smoothSub φ₁ φ₂),
    Lp.coeFn_sub (Torus.value (Torus.ofSmooth p φ₁)) (Torus.value (Torus.ofSmooth p φ₂)),
    Torus.value_ofSmooth p φ₁, Torus.value_ofSmooth p φ₂] with x hsub hcoe h1 h2
  change Torus.value (Torus.ofSmooth p (smoothSub φ₁ φ₂)) x =
    (Torus.value (Torus.ofSmooth p φ₁) - Torus.value (Torus.ofSmooth p φ₂)) x
  rw [hsub, hcoe, Pi.sub_apply, h1, h2, smoothSub_toTorus, Pi.sub_apply]

/-- Extend an `L^q(𝕋ᵈ)` bound from `SmoothPeriodic d` to all of `Torus.W1p d p` (`1 ≤ p < ∞`,
`1 ≤ q ≤ ∞`) by Cauchy completeness of `Lp ℝ q (torusMeasure d)` and identification of limits in
`Lp ℝ 1 (torusMeasure d)`. -/
private lemma memLp_and_eLpNorm_le_of_smooth_bound {d : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ⊤) {C : ℝ} (hC : 0 < C)
    (hsmooth : ∀ φ : SmoothPeriodic d,
      eLpNorm φ.toTorus q (torusMeasure d) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖Torus.ofSmooth p φ‖)
    (u : Torus.W1p d p) :
    MemLp (Torus.value u) q (torusMeasure d) ∧
      eLpNorm (Torus.value u) q (torusMeasure d) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  let toLq (φ : SmoothPeriodic d) : Lp ℝ q (torusMeasure d) :=
    (φ.toTorus_memLp_top.mono_exponent (le_top : q ≤ ⊤)).toLp φ.toTorus
  have hnorm_toLq (φ : SmoothPeriodic d) :
      ‖toLq φ‖ ≤ C * ‖Torus.ofSmooth p φ‖ := by
    have hmem : MemLp φ.toTorus q (torusMeasure d) :=
      φ.toTorus_memLp_top.mono_exponent (le_top : q ≤ ⊤)
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hmem)]
    have hrhs_ne_top : ENNReal.ofReal C * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h := ENNReal.toReal_mono hrhs_ne_top (hsmooth φ)
    rwa [← ENNReal.ofReal_mul hC.le,
      ENNReal.toReal_ofReal (mul_nonneg hC.le (norm_nonneg _))] at h
  have hsub_toLq (φ₁ φ₂ : SmoothPeriodic d) :
      toLq φ₁ - toLq φ₂ = toLq (smoothSub φ₁ φ₂) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (toLq φ₁) (toLq φ₂),
      MemLp.coeFn_toLp (φ₁.toTorus_memLp_top.mono_exponent (le_top : q ≤ ⊤)),
      MemLp.coeFn_toLp (φ₂.toTorus_memLp_top.mono_exponent (le_top : q ≤ ⊤)),
      MemLp.coeFn_toLp ((smoothSub φ₁ φ₂).toTorus_memLp_top.mono_exponent (le_top : q ≤ ⊤))]
      with x hsub h1 h2 h12
    rw [hsub, Pi.sub_apply, h1, h2, h12, smoothSub_toTorus, Pi.sub_apply]
  let φSeq (n : ℕ) : SmoothPeriodic d :=
    TorusDensity.smoothConvolution (TorusDensity.torusSmoothKernel d n) (Torus.value u)
  have hW_tendsto : Tendsto (fun n => Torus.ofSmooth p (φSeq n)) atTop (𝓝 u) :=
    TorusDensity.smoothApproximation_tendsto hp u
  have hW_cauchy : CauchySeq (fun n => Torus.ofSmooth p (φSeq n)) := hW_tendsto.cauchySeq
  have hLq_cauchy : CauchySeq (fun n => toLq (φSeq n)) := by
    rw [Metric.cauchySeq_iff] at hW_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hW_cauchy (ε / C) (div_pos hε hC)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, hsub_toLq]
    calc ‖toLq (smoothSub (φSeq m) (φSeq n))‖
        ≤ C * ‖Torus.ofSmooth p (smoothSub (φSeq m) (φSeq n))‖ := hnorm_toLq _
      _ = C * dist (Torus.ofSmooth p (φSeq m)) (Torus.ofSmooth p (φSeq n)) := by
          rw [ofSmooth_smoothSub, dist_eq_norm]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN m hm n hn) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hLq_cauchy
  have hw_norm : ‖w‖ ≤ C * ‖u‖ := by
    refine le_of_tendsto_of_tendsto hw.norm
      (tendsto_const_nhds.mul hW_tendsto.norm) (Eventually.of_forall fun n => hnorm_toLq (φSeq n))
  have hL1_from_q :
      Tendsto (fun n => lpMono (Fact.out : (1 : ℝ≥0∞) ≤ q) (toLq (φSeq n))) atTop
        (𝓝 (lpMono (Fact.out : (1 : ℝ≥0∞) ≤ q) w)) :=
    (lpMono (Fact.out : (1 : ℝ≥0∞) ≤ q)).continuous.tendsto w |>.comp hw
  have hL1_from_p :
      Tendsto (fun n =>
        lpMono (Fact.out : (1 : ℝ≥0∞) ≤ p) (Torus.value (Torus.ofSmooth p (φSeq n))))
        atTop (𝓝 (lpMono (Fact.out : (1 : ℝ≥0∞) ≤ p) (Torus.value u))) :=
    ((lpMono (Fact.out : (1 : ℝ≥0∞) ≤ p)).comp Torus.value).continuous.tendsto u |>.comp hW_tendsto
  have hseq_eq (n : ℕ) :
      lpMono (Fact.out : (1 : ℝ≥0∞) ≤ q) (toLq (φSeq n)) =
        lpMono (Fact.out : (1 : ℝ≥0∞) ≤ p) (Torus.value (Torus.ofSmooth p (φSeq n))) := by
    apply Lp.ext
    filter_upwards [coeFn_lpMono (Fact.out : (1 : ℝ≥0∞) ≤ q) (toLq (φSeq n)),
      MemLp.coeFn_toLp ((φSeq n).toTorus_memLp_top.mono_exponent (le_top : q ≤ ⊤)),
      coeFn_lpMono (Fact.out : (1 : ℝ≥0∞) ≤ p) (Torus.value (Torus.ofSmooth p (φSeq n))),
      Torus.value_ofSmooth p (φSeq n)] with x hq1 hq2 hp1 hp2
    rw [hq1, hq2, hp1, hp2]
  have hlim_eq :
      lpMono (Fact.out : (1 : ℝ≥0∞) ≤ q) w =
        lpMono (Fact.out : (1 : ℝ≥0∞) ≤ p) (Torus.value u) :=
    tendsto_nhds_unique hL1_from_q (hL1_from_p.congr fun n => (hseq_eq n).symm)
  have hw_ae : (w : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] Torus.value u := by
    have h1 := coeFn_lpMono (Fact.out : (1 : ℝ≥0∞) ≤ q) w
    have h2 := coeFn_lpMono (Fact.out : (1 : ℝ≥0∞) ≤ p) (Torus.value u)
    rw [hlim_eq] at h1
    exact h1.symm.trans h2
  refine ⟨(Lp.memLp w).ae_eq hw_ae, ?_⟩
  rw [← eLpNorm_congr_ae hw_ae, ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_toReal (Lp.memLp w).eLpNorm_ne_top, ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal hw_norm

/-! ### Section 3: Subcritical Sobolev embedding (`1 ≤ p < d`) -/

private lemma norm_le_add_one_of_mem_euclideanCell {d : ℕ} {x : E d} (hx : x ∈ euclideanCell d) :
    ‖x‖ ≤ (d : ℝ) + 1 := by
  have hsup : ‖WithLp.ofLp x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_of_pos (hx i).1]
    exact (hx i).2
  have hmom := (momentum_norm_bounds x).2
  have hsqrt : Real.sqrt d ≤ (d : ℝ) + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  calc ‖x‖ ≤ Real.sqrt d * ‖WithLp.ofLp x‖ := hmom
    _ ≤ Real.sqrt d * 1 := mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _)
    _ ≤ (d : ℝ) + 1 := by linarith

private lemma norm_fderiv_le_sum_partialDeriv {d : ℕ} (φ : SmoothPeriodic d) (x : E d) :
    ‖fderiv ℝ φ x‖ ≤ ∑ i : Fin d, ‖partialDeriv i φ x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  have hv_eq : v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
    ext j
    simp [Pi.single_apply]
  have happly : fderiv ℝ φ x v = ∑ i : Fin d, v i * partialDeriv i φ x := by
    conv_lhs => rw [hv_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [happly]
  calc ‖∑ i : Fin d, v i * partialDeriv i φ x‖
      ≤ ∑ i : Fin d, ‖v i * partialDeriv i φ x‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, ‖v i‖ * ‖partialDeriv i φ x‖ := by
        refine Finset.sum_congr rfl fun i _ => norm_mul _ _
    _ ≤ ∑ i : Fin d, ‖v‖ * ‖partialDeriv i φ x‖ := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = (∑ i : Fin d, ‖partialDeriv i φ x‖) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]

private def latVec {d : ℕ} (k : Fin d → ℤ) : E d :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

private def cellIcoSet (d : ℕ) : Set (E d) :=
  {x | ∀ i : Fin d, x i ∈ Ico (0 : ℝ) 1}

private lemma measurableSet_cellIcoSet (d : ℕ) : MeasurableSet (cellIcoSet d) :=
  (MeasurableSet.univ_pi' fun _ : Fin d => measurableSet_Ico).preimage
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

private lemma one_le_p_star {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpd : p < d) :
    1 ≤ (d : ℝ≥0∞) * p / ((d : ℝ≥0∞) - p) := by
  have hp_top : p ≠ ⊤ := hpd.ne_top
  set p₀ : ℝ≥0 := p.toNNReal
  have hp₀_coe : (p₀ : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp_top
  have hp₀_one : (1 : ℝ≥0) ≤ p₀ := by exact_mod_cast hp₀_coe ▸ hp
  have hp₀_lt : p₀ < (d : ℝ≥0) := by
    rw [← ENNReal.coe_lt_coe, hp₀_coe, ENNReal.coe_natCast]
    exact hpd
  have hsub_pos : (0 : ℝ≥0) < (d : ℝ≥0) - p₀ := tsub_pos_of_lt hp₀_lt
  have h_eq : (d : ℝ≥0∞) * p / ((d : ℝ≥0∞) - p) =
      (((d : ℝ≥0) * p₀ / ((d : ℝ≥0) - p₀) : ℝ≥0) : ℝ≥0∞) := by
    rw [← hp₀_coe, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_sub,
      ← ENNReal.coe_div hsub_pos.ne']
  rw [h_eq, ENNReal.one_le_coe_iff, le_div_iff₀ hsub_pos, one_mul]
  calc (d : ℝ≥0) - p₀ ≤ (d : ℝ≥0) := tsub_le_self
    _ = (d : ℝ≥0) * 1 := (mul_one _).symm
    _ ≤ (d : ℝ≥0) * p₀ := by gcongr

/-- **Subcritical Sobolev embedding on the torus** (adapted to `𝕋ᵈ` from Brezis, Theorem 9.9 and
Corollary 9.10, pp. 278–281). For `1 ≤ p < d` (which implies `d ≥ 2` and `p < ∞`), let
`p* = d * p / (d - p)`. There exists `C > 0`, depending only on `d` and `p`, such that every
`u ∈ W^{1,p}(𝕋ᵈ)` belongs to `L^{p*}(𝕋ᵈ)` with `‖u‖_{L^{p*}(𝕋ᵈ)} ≤ C ‖u‖_{W^{1,p}(𝕋ᵈ)}`. -/
theorem torus_sobolev_embedding_subcritical {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpd : p < d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Torus.W1p d p,
        MemLp (Torus.value u) (d * p / (d - p)) (torusMeasure d) ∧
          eLpNorm (Torus.value u) (d * p / (d - p)) (torusMeasure d) ≤
            ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  have hp_one : 1 ≤ p := Fact.out
  have hp_top : p ≠ ⊤ := hpd.ne_top
  set p_star : ℝ≥0∞ := (d : ℝ≥0∞) * p / ((d : ℝ≥0∞) - p)
  have : Fact (1 ≤ p_star) := ⟨one_le_p_star hp_one hpd⟩
  obtain ⟨C_gns, hC_gns_pos, h_gns⟩ := gagliardo_nirenberg_sobolev_c1 hp_one hpd
  let b : ContDiffBump (0 : E d) :=
    { rIn := (d : ℝ) + 1
      rOut := (d : ℝ) + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hb_c1 : ContDiff ℝ 1 (b : E d → ℝ) := b.contDiff
  have hb_supp : HasCompactSupport (b : E d → ℝ) := b.hasCompactSupport
  have hb_df_supp : HasCompactSupport (fderiv ℝ (b : E d → ℝ)) :=
    hb_supp.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_subset ℝ)
  obtain ⟨M₁, hM₁⟩ :=
    hb_df_supp.exists_bound_of_continuous (hb_c1.continuous_fderiv one_ne_zero)
  set K_b : ℝ := max 1 (max M₁ 0) + 1
  have hK_b_pos : 0 < K_b := by positivity
  have hK_b_one : 1 ≤ K_b := le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
  have hK_b_M₁ : M₁ ≤ K_b :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_add_of_nonneg_right zero_le_one)
  set N : ℤ := (d : ℤ) + 2
  let F : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-N - 1) N
  set C : ℝ := C_gns * ((F.card : ℝ) * K_b * (1 + (d : ℝ))) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun u => memLp_and_eLpNorm_le_of_smooth_bound hp_top hC_pos (fun φ => ?_) u⟩
  have hφ_c1 : ContDiff ℝ 1 φ := φ.smooth.of_le (by simp)
  let ψ : E d → ℝ := fun x => b x * φ x
  have hψ_c1 : ContDiff ℝ 1 ψ := hb_c1.mul hφ_c1
  have hψ_supp : HasCompactSupport ψ := hb_supp.mul_right
  -- Lower bound on the unit cell: `b x = 1` on `euclideanCell d`
  have hlhs : eLpNorm φ.toTorus p_star (torusMeasure d) ≤ eLpNorm ψ p_star volume := by
    rw [← quotient_eLpNorm d φ.toTorus p_star]
    have hcell_eq :
        eLpNorm (φ.toTorus ∘ torusQuotient d) p_star (volume.restrict (euclideanCell d)) =
          eLpNorm φ p_star (volume.restrict (euclideanCell d)) := by
      refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
      exact φ.toTorus_lift x
    rw [hcell_eq]
    have hmeas_cell : MeasurableSet (euclideanCell d) :=
      (MeasurableSet.univ_pi' fun _ : Fin d => measurableSet_Ioc).preimage
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    have hle_ψ : eLpNorm φ p_star (volume.restrict (euclideanCell d)) =
        eLpNorm ψ p_star (volume.restrict (euclideanCell d)) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hmeas_cell] with x hx
      have hb_one : b x = 1 := by
        apply b.one_of_mem_closedBall
        simpa [dist_zero_right] using norm_le_add_one_of_mem_euclideanCell hx
      simp [ψ, hb_one]
    exact hle_ψ.trans_le (eLpNorm_mono_measure ψ Measure.restrict_le_self)
  -- Pointwise bound on `fderiv ℝ ψ` by lattice-translated cell indicators
  let G : E d → ℝ := fun x => K_b * (‖φ x‖ + ∑ i : Fin d, ‖partialDeriv i φ x‖)
  have hG_nonneg (x : E d) : 0 ≤ G x :=
    mul_nonneg hK_b_pos.le (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hG_cont : Continuous G :=
    continuous_const.mul (φ.smooth.continuous.norm.add
      (continuous_finsetSum _ fun i _ => (φ.continuous_partialDeriv i).norm))
  have hG_per (k : Fin d → ℤ) (x : E d) : G (x + latVec k) = G x := by
    simp only [G, latVec, φ.periodic k x, φ.periodic.partialDeriv _ k x]
  let S_k (k : Fin d → ℤ) : Set (E d) := (fun y : E d => y - latVec k) ⁻¹' cellIcoSet d
  have hS_k_meas (k : Fin d → ℤ) : MeasurableSet (S_k k) :=
    (measurableSet_cellIcoSet d).preimage (measurable_id.sub measurable_const)
  have hpointwise (x : E d) :
      ‖fderiv ℝ ψ x‖ ≤ ∑ k ∈ F, (S_k k).indicator G x := by
    have hsum_nonneg : 0 ≤ ∑ k ∈ F, (S_k k).indicator G x :=
      Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun y _ => hG_nonneg y) x
    by_cases hx_ball : x ∈ closedBall (0 : E d) ((d : ℝ) + 2)
    · have hnorm_x : ‖x‖ ≤ (d : ℝ) + 2 := by simpa [mem_closedBall_zero_iff] using hx_ball
      let k₀ : Fin d → ℤ := fun i => ⌊x i⌋
      have hk₀_mem : k₀ ∈ F := by
        simp only [F, Fintype.mem_piFinset, Finset.mem_Icc, k₀]
        intro i
        have hxi_abs : |x i| ≤ (N : ℝ) := by
          have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (by simpa [N] using hnorm_x)
        obtain ⟨hlo, hhi⟩ := abs_le.mp hxi_abs
        constructor
        · have hlt : (-(N : ℝ)) < (⌊x i⌋ : ℝ) + 1 := hlo.trans_lt (Int.lt_floor_add_one (x i))
          have hlt_int : -N < ⌊x i⌋ + 1 := by exact_mod_cast hlt
          omega
        · exact Int.floor_le_iff.mpr (by linarith)
      have hx_Sk₀ : x ∈ S_k k₀ := by
        intro i
        change x i - (⌊x i⌋ : ℝ) ∈ Ico (0 : ℝ) 1
        exact ⟨sub_nonneg.mpr (Int.floor_le (x i)),
          sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))⟩
      have hdf_bound : ‖fderiv ℝ ψ x‖ ≤ G x := by
        have hdf_eq : fderiv ℝ ψ x =
            b x • fderiv ℝ φ x + φ x • fderiv ℝ (b : E d → ℝ) x :=
          fderiv_fun_mul (hb_c1.differentiable one_ne_zero x) (hφ_c1.differentiable one_ne_zero x)
        -- note: check order of terms in `fderiv_fun_mul` via triangle inequality below
        have hb_le : ‖b x‖ ≤ K_b := by
          rw [Real.norm_of_nonneg b.nonneg]
          exact b.le_one.trans hK_b_one
        have hdf_b_le : ‖fderiv ℝ (b : E d → ℝ) x‖ ≤ K_b := (hM₁ x).trans hK_b_M₁
        calc ‖fderiv ℝ ψ x‖
            ≤ ‖b x • fderiv ℝ φ x‖ + ‖φ x • fderiv ℝ (b : E d → ℝ) x‖ := by
                rw [hdf_eq]; exact norm_add_le _ _
          _ = ‖b x‖ * ‖fderiv ℝ φ x‖ + ‖φ x‖ * ‖fderiv ℝ (b : E d → ℝ) x‖ := by
                rw [norm_smul, norm_smul]
          _ ≤ K_b * (∑ i : Fin d, ‖partialDeriv i φ x‖) + ‖φ x‖ * K_b :=
                add_le_add (mul_le_mul hb_le (norm_fderiv_le_sum_partialDeriv φ x)
                  (norm_nonneg _) hK_b_pos.le)
                  (mul_le_mul_of_nonneg_left hdf_b_le (norm_nonneg _))
          _ = G x := by simp only [G]; ring
      calc ‖fderiv ℝ ψ x‖ ≤ G x := hdf_bound
        _ = (S_k k₀).indicator G x := (Set.indicator_of_mem hx_Sk₀ G).symm
        _ ≤ ∑ k ∈ F, (S_k k).indicator G x :=
            Finset.single_le_sum (fun k _ => Set.indicator_nonneg (fun y _ => hG_nonneg y) x)
              hk₀_mem
    · have hx_not_tsupp_b : x ∉ tsupport (b : E d → ℝ) := by
        intro hx_ts
        have hsub_ball : tsupport (b : E d → ℝ) ⊆ closedBall (0 : E d) ((d : ℝ) + 2) := by
          rw [tsupport, b.support_eq]
          exact closure_ball_subset_closedBall
        exact hx_ball (hsub_ball hx_ts)
      have hx_not_tsupp_ψ : x ∉ tsupport ψ :=
        fun hx_ts => hx_not_tsupp_b (tsupport_mul_subset_left hx_ts)
      rw [fderiv_of_notMem_tsupport ℝ hx_not_tsupp_ψ, norm_zero]
      exact hsum_nonneg
  -- Bound `eLpNorm (fderiv ℝ ψ) p volume` via the finite lattice sum
  have hdf_lp :
      eLpNorm (fderiv ℝ ψ) p volume ≤
        (F.card : ℝ≥0∞) * eLpNorm G p (volume.restrict (euclideanCell d)) := by
    have h1 : eLpNorm (fderiv ℝ ψ) p volume ≤
        eLpNorm (∑ k ∈ F, (S_k k).indicator G) p volume := by
      refine eLpNorm_mono_real
        (hψ_c1.continuous_fderiv one_ne_zero).aestronglyMeasurable fun x => ?_
      rw [Finset.sum_apply]
      exact hpointwise x
    have h2 : eLpNorm (∑ k ∈ F, (S_k k).indicator G) p volume ≤
        ∑ k ∈ F, eLpNorm ((S_k k).indicator G) p volume :=
      eLpNorm_sum_le hp_one
    have hterm (k : Fin d → ℤ) :
        eLpNorm ((S_k k).indicator G) p volume =
          eLpNorm G p (volume.restrict (euclideanCell d)) := by
      have hmp := measurePreserving_add_right (volume : Measure (E d)) (latVec k)
      rw [← eLpNorm_comp_measurePreserving
        (hG_cont.aestronglyMeasurable.indicator (hS_k_meas k)) hmp]
      have hcomp_eq : ((S_k k).indicator G ∘ fun z : E d => z + latVec k) =
          (cellIcoSet d).indicator G := by
        ext z
        change (S_k k).indicator G (z + latVec k) = (cellIcoSet d).indicator G z
        have hiff : z + latVec k ∈ S_k k ↔ z ∈ cellIcoSet d := by simp [S_k]
        by_cases hz : z ∈ cellIcoSet d
        · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz, hG_per k z]
        · have hz' : z + latVec k ∉ S_k k := mt hiff.mp hz
          simp [Set.indicator, hz, hz']
      rw [hcomp_eq,
        eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_cellIcoSet d).nullMeasurableSet,
        cellIcoSet, cellIco_eq_Ioc d]
    calc eLpNorm (fderiv ℝ ψ) p volume
        ≤ ∑ k ∈ F, eLpNorm ((S_k k).indicator G) p volume := h1.trans h2
      _ = ∑ _k ∈ F, eLpNorm G p (volume.restrict (euclideanCell d)) :=
          Finset.sum_congr rfl fun k _ => hterm k
      _ = (F.card : ℝ≥0∞) * eLpNorm G p (volume.restrict (euclideanCell d)) := by
          simp [nsmul_eq_mul]
  --Relate `eLpNorm G p (volume.restrict (euclideanCell d))` to `‖Torus.ofSmooth p φ‖`
  let G_torus : UnitAddTorus (Fin d) → ℝ :=
    fun y => K_b * (‖φ.toTorus y‖ + ∑ i : Fin d, ‖φ.derivToTorus i y‖)
  have hG_lift : G = G_torus ∘ torusQuotient d := by
    ext x
    simp only [G, G_torus, Function.comp_apply, φ.toTorus_lift, φ.derivToTorus_lift]
  have hG_cell :
      eLpNorm G p (volume.restrict (euclideanCell d)) ≤
        ENNReal.ofReal (K_b * (1 + (d : ℝ))) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
    rw [hG_lift, quotient_eLpNorm d G_torus p]
    have hsmul : eLpNorm G_torus p (torusMeasure d) ≤
        ENNReal.ofReal K_b *
          eLpNorm (fun y => ‖φ.toTorus y‖ + ∑ i : Fin d, ‖φ.derivToTorus i y‖)
            p (torusMeasure d) := by
      simpa [G_torus, Pi.smul_def, smul_eq_mul, ENNReal.ofReal_eq_coe_nnreal hK_b_pos.le,
        Real.enorm_eq_ofReal hK_b_pos.le] using
        (eLpNorm_const_smul_le (c := K_b)
          (f := fun y => ‖φ.toTorus y‖ + ∑ i : Fin d, ‖φ.derivToTorus i y‖) :
          eLpNorm _ p (torusMeasure d) ≤ _)
    have hadd :
        eLpNorm (fun y => ‖φ.toTorus y‖ + ∑ i : Fin d, ‖φ.derivToTorus i y‖)
          p (torusMeasure d) ≤
          eLpNorm (fun y => ‖φ.toTorus y‖) p (torusMeasure d) +
            ∑ i : Fin d, eLpNorm (fun y => ‖φ.derivToTorus i y‖) p (torusMeasure d) := by
      refine (eLpNorm_add_le hp_one).trans (add_le_add le_rfl ?_)
      rw [← Finset.sum_fn]
      exact eLpNorm_sum_le hp_one
    have hval_le : eLpNorm (fun y => ‖φ.toTorus y‖) p (torusMeasure d) ≤
        ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
      rw [eLpNorm_norm, ← eLpNorm_congr_ae (Torus.value_ofSmooth p φ)]
      · have h := ENNReal.ofReal_le_ofReal (Torus.norm_value_le (Torus.ofSmooth p φ))
        rwa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top] at h
      · exact φ.toTorus_memLp_top.aestronglyMeasurable
    have hgrad_le (i : Fin d) : eLpNorm (fun y => ‖φ.derivToTorus i y‖) p (torusMeasure d) ≤
        ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
      rw [eLpNorm_norm, ← eLpNorm_congr_ae (Torus.gradient_ofSmooth p φ i)]
      · have h := ENNReal.ofReal_le_ofReal (Torus.norm_gradient_le (Torus.ofSmooth p φ) i)
        rwa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top] at h
      · exact (φ.derivToTorus_memLp_top i).aestronglyMeasurable
    have htot :
        eLpNorm (fun y => ‖φ.toTorus y‖) p (torusMeasure d) +
            ∑ i : Fin d, eLpNorm (fun y => ‖φ.derivToTorus i y‖) p (torusMeasure d) ≤
          ENNReal.ofReal (1 + (d : ℝ)) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
      calc eLpNorm (fun y => ‖φ.toTorus y‖) p (torusMeasure d) +
              ∑ i : Fin d, eLpNorm (fun y => ‖φ.derivToTorus i y‖) p (torusMeasure d)
          ≤ ENNReal.ofReal ‖Torus.ofSmooth p φ‖ +
              ∑ _i : Fin d, ENNReal.ofReal ‖Torus.ofSmooth p φ‖ :=
            add_le_add hval_le (Finset.sum_le_sum fun i _ => hgrad_le i)
        _ = (1 + (d : ℝ≥0∞)) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
            simp [Finset.sum_const, nsmul_eq_mul, add_mul, one_mul]
        _ = ENNReal.ofReal (1 + (d : ℝ)) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
            rw [ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg d), ENNReal.ofReal_one,
              ENNReal.ofReal_natCast]
    calc eLpNorm G_torus p (torusMeasure d)
        ≤ ENNReal.ofReal K_b *
            (ENNReal.ofReal (1 + (d : ℝ)) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖) :=
          hsmul.trans (mul_le_mul le_rfl (hadd.trans htot) zero_le zero_le)
      _ = ENNReal.ofReal (K_b * (1 + (d : ℝ))) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK_b_pos.le]
  calc eLpNorm φ.toTorus p_star (torusMeasure d)
      ≤ eLpNorm ψ p_star volume := hlhs
    _ ≤ ENNReal.ofReal C_gns * eLpNorm (fderiv ℝ ψ) p volume := h_gns hψ_c1 hψ_supp
    _ ≤ ENNReal.ofReal C_gns *
          ((F.card : ℝ≥0∞) *
            (ENNReal.ofReal (K_b * (1 + (d : ℝ))) * ENNReal.ofReal ‖Torus.ofSmooth p φ‖)) :=
        mul_le_mul le_rfl (hdf_lp.trans (mul_le_mul le_rfl hG_cell zero_le zero_le))
          zero_le zero_le
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ‖Torus.ofSmooth p φ‖ := by
        have hF_cast : (F.card : ℝ≥0∞) = ENNReal.ofReal (F.card : ℝ) :=
          (ENNReal.ofReal_natCast F.card).symm
        rw [hF_cast, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul hC_gns_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul (ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith))
          le_rfl zero_le zero_le

/-- **Subcritical Sobolev embedding on the torus for `1 ≤ r ≤ p*`.** Since `torusMeasure d` is a
probability measure, for `1 ≤ p < d` and every `1 ≤ r ≤ d * p / (d - p)` there exists `C > 0`
(depending only on `d` and `p`) such that every `u ∈ W^{1,p}(𝕋ᵈ)` belongs to `L^r(𝕋ᵈ)` with
`‖u‖_{L^r(𝕋ᵈ)} ≤ C ‖u‖_{W^{1,p}(𝕋ᵈ)}`. -/
theorem torus_sobolev_embedding_subcritical_le {d : ℕ} {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpd : p < d) (hr : 1 ≤ r) (hr_le : r ≤ d * p / (d - p)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Torus.W1p d p,
        MemLp (Torus.value u) r (torusMeasure d) ∧
          eLpNorm (Torus.value u) r (torusMeasure d) ≤
            ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  have _ : 1 ≤ r := hr
  obtain ⟨C, hC_pos, h_emb⟩ := torus_sobolev_embedding_subcritical (d := d) (p := p) hpd
  refine ⟨C, hC_pos, fun u => ?_⟩
  obtain ⟨hmem, hnorm⟩ := h_emb u
  exact ⟨hmem.mono_exponent hr_le, (eLpNorm_le_eLpNorm_of_exponent_le hr_le).trans hnorm⟩

/-! ### Section 4: Critical and supercritical cases (`d ≥ 2`, `p ≥ d`) -/

/-- **Critical and supercritical Sobolev embedding on the torus** (adapted to `𝕋ᵈ` from Brezis,
Corollary 9.11 and Theorem 9.12, pp. 281–282). For `d ≥ 2`, `d ≤ p`, and `r ≥ 1` with
`r < ∞` or `d < p`, there exists `C > 0`
(depending on `d`, `p`, and `r`) such that every `u ∈ W^{1,p}(𝕋ᵈ)` belongs to `L^r(𝕋ᵈ)` with
`‖u‖_{L^r(𝕋ᵈ)} ≤ C ‖u‖_{W^{1,p}(𝕋ᵈ)}`. -/
theorem torus_sobolev_embedding_ge_dim {d : ℕ} (hd : 2 ≤ d)
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hdp : (d : ℝ≥0∞) ≤ p) (hr : 1 ≤ r)
    (hr_top : r ≠ ⊤ ∨ (d : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Torus.W1p d p,
        MemLp (Torus.value u) r (torusMeasure d) ∧
          eLpNorm (Torus.value u) r (torusMeasure d) ≤
            ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  by_cases hr_eq : r = ⊤
  · subst r
    have hdp' : (d : ℝ≥0∞) < p := hr_top.resolve_left (not_not.mpr rfl)
    have hfinite {q : ℝ≥0∞} [Fact (1 ≤ q)] (hdq : (d : ℝ≥0∞) < q)
        (hq_top : q ≠ ⊤) :
        ∃ C : ℝ, 0 < C ∧ ∀ u : Torus.W1p d q,
          MemLp (Torus.value u) ⊤ (torusMeasure d) ∧
            eLpNorm (Torus.value u) ⊤ (torusMeasure d) ≤
              ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
      obtain ⟨C, hC, hsmooth⟩ := torus_morrey_smooth hdq hq_top
      exact ⟨C, hC, memLp_and_eLpNorm_le_of_smooth_bound hq_top hC hsmooth⟩
    by_cases hp_eq : p = ⊤
    · subst p
      let q : ℝ≥0∞ := ENNReal.ofReal ((d : ℝ) + 1)
      have hq_one : 1 ≤ q := ENNReal.one_le_ofReal.mpr (by
        have := Nat.cast_nonneg (α := ℝ) d
        linarith)
      have : Fact (1 ≤ q) := ⟨hq_one⟩
      have hdq : (d : ℝ≥0∞) < q := by
        rw [← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      obtain ⟨C, hC, hbound⟩ := hfinite hdq ENNReal.ofReal_ne_top
      refine ⟨C, hC, fun u => ?_⟩
      have hae := value_monoExponent (le_top : q ≤ ⊤) u
      obtain ⟨hmem, hnorm⟩ := hbound (monoExponent (le_top : q ≤ ⊤) u)
      refine ⟨hmem.ae_eq hae, ?_⟩
      rw [← eLpNorm_congr_ae hae]
      exact hnorm.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (norm_monoExponent_le (le_top : q ≤ ⊤) u)))
    · exact hfinite hdp' hp_eq
  have hr_top : r ≠ ⊤ := hr_eq
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set s : ℝ := max r.toReal ((d : ℝ) + 1)
  have hs_ge_d1 : (d : ℝ) + 1 ≤ s := le_max_right _ _
  have hs_pos : 0 < s := by linarith
  have hds_pos : 0 < (d : ℝ) + s := by linarith
  set q₀ : ℝ := (d : ℝ) * s / ((d : ℝ) + s)
  have hq₀_one : 1 ≤ q₀ := by
    rw [le_div_iff₀ hds_pos, one_mul]
    nlinarith
  have hq₀_lt_d : q₀ < (d : ℝ) := by
    rw [div_lt_iff₀ hds_pos]
    nlinarith
  set q : ℝ≥0∞ := ENNReal.ofReal q₀
  have hq_one : 1 ≤ q := ENNReal.one_le_ofReal.mpr hq₀_one
  have : Fact (1 ≤ q) := ⟨hq_one⟩
  have hq_lt_d : q < (d : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq₀_lt_d
  have hq_le_p : q ≤ p := hq_lt_d.le.trans hdp
  have hq_star_eq : (d : ℝ≥0∞) * q / ((d : ℝ≥0∞) - q) = ENNReal.ofReal s := by
    have hsub_pos : 0 < (d : ℝ) - q₀ := sub_pos.mpr hq₀_lt_d
    have hq₀_nonneg : 0 ≤ q₀ := zero_le_one.trans hq₀_one
    have hnum : (d : ℝ≥0∞) * q = ENNReal.ofReal ((d : ℝ) * q₀) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    have hden : (d : ℝ≥0∞) - q = ENNReal.ofReal ((d : ℝ) - q₀) := by
      rw [ENNReal.ofReal_sub _ hq₀_nonneg, ENNReal.ofReal_natCast]
    rw [hnum, hden, ← ENNReal.ofReal_div_of_pos hsub_pos]
    congr 1
    dsimp only [q₀]
    field_simp [hds_pos.ne']
    have hd_ne : (d : ℝ) ≠ 0 := by linarith
    field_simp [hd_ne]
    ring
  have hr_le_star : r ≤ (d : ℝ≥0∞) * q / ((d : ℝ≥0∞) - q) := by
    rw [hq_star_eq, ← ENNReal.ofReal_toReal hr_top]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  obtain ⟨C, hC_pos, h_emb⟩ :=
    torus_sobolev_embedding_subcritical_le (d := d) (p := q) hq_lt_d hr hr_le_star
  refine ⟨C, hC_pos, fun u => ?_⟩
  let u' : Torus.W1p d q := monoExponent hq_le_p u
  have hu'_ae : (Torus.value u' : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] Torus.value u :=
    value_monoExponent hq_le_p u
  obtain ⟨hmem', hnorm'⟩ := h_emb u'
  refine ⟨hmem'.ae_eq hu'_ae, ?_⟩
  rw [← eLpNorm_congr_ae hu'_ae]
  refine hnorm'.trans ?_
  have hmono := ENNReal.ofReal_le_ofReal (norm_monoExponent_le hq_le_p u)
  gcongr

/-! ### Section 5: Dimension one (`d = 1`, `1 ≤ p ≤ ∞`) -/

/-- **One-dimensional Sobolev embedding on the torus** (adapted to `𝕋¹` from Brezis, Theorem 8.8,
p. 212). For every `1 ≤ p ≤ ∞`, there exists `C > 0` such that every `u ∈ W^{1,p}(𝕋¹)` is
essentially bounded (`MemLp (Torus.value u) ⊤ (torusMeasure 1)`) and satisfies
`‖u‖_{L^∞(𝕋¹)} ≤ C ‖u‖_{W^{1,p}(𝕋¹)}`. -/
theorem torus_sobolev_embedding_dim_one {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Torus.W1p 1 p,
        MemLp (Torus.value u) ⊤ (torusMeasure 1) ∧
          eLpNorm (Torus.value u) ⊤ (torusMeasure 1) ≤
            ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  have hsmooth_one (φ : SmoothPeriodic 1) :
      eLpNorm φ.toTorus ⊤ (torusMeasure 1) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal ‖Torus.ofSmooth 1 φ‖ := by
    let m : ℝ := ∫ y, φ.toTorus y ∂torusMeasure 1
    have hmean_norm : ‖m‖ ≤ ‖Torus.ofSmooth 1 φ‖ := by
      have hm_le : ‖m‖ ≤ ∫ y, ‖φ.toTorus y‖ ∂torusMeasure 1 := norm_integral_le_integral_norm _
      have hint_eq : ∫ y, ‖φ.toTorus y‖ ∂torusMeasure 1 = ‖Torus.value (Torus.ofSmooth 1 φ)‖ := by
        rw [Lp.norm_def, ← eLpNorm_congr_ae (Torus.value_ofSmooth 1 φ).symm,
          eLpNorm_one_eq_lintegral_enorm φ.toTorus_memLp_top.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_enorm
            (φ.toTorus_memLp_top.integrable (le_top : (1 : ℝ≥0∞) ≤ ⊤)),
          ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      exact hm_le.trans (hint_eq.trans_le (Torus.norm_value_le _))
    have hsub_lp :
        eLpNorm (fun x => φ.toTorus x - m) ⊤ (torusMeasure 1) ≤
          ENNReal.ofReal ‖Torus.ofSmooth 1 φ‖ := by
      -- Pointwise bound on `φ.toTorus x - m` by the `L¹` norm of `φ.derivToTorus 0`
      let g : ℝ → ℝ := fun t => φ (t • EuclideanSpace.single 0 1)
      have hg : ContDiff ℝ 1 g :=
        (φ.smooth.of_le (by simp)).comp (contDiff_id.smul contDiff_const)
      have hd (t : ℝ) : deriv g t = partialDeriv 0 φ (t • EuclideanSpace.single 0 1) := by
        simpa only [zero_add, g, partialDeriv] using
          (hasDerivAt_line (φ.smooth.of_le (by simp)) 0 (EuclideanSpace.single 0 1) t).deriv
      have hcell_eq (x : E 1) : x = x 0 • EuclideanSpace.single 0 1 := by
        ext i; fin_cases i; simp
      have hm_eq : m = ∫ t in Ioc (0 : ℝ) 1, g t := by
        rw [show m = ∫ x in euclideanCell 1, φ.toTorus (torusQuotient 1 x) from
          integral_lift 1 φ.toTorus]
        simp_rw [φ.toTorus_lift]
        rw [← (toLp_cell_measurePreserving 1).integral_comp
          (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding φ]
        have hmp_u := (measurePreserving_piUnique (fun _ : Fin 1 =>
          volume.restrict (Ioc (0 : ℝ) 1))).symm
        have hvol_eq : Measure.pi (fun _ : Fin 1 => volume.restrict (Ioc (0 : ℝ) 1)) =
            volume.restrict (piCell 1) := by
          rw [volume_pi, ← Measure.restrict_pi_pi]
          simp [piCell, Set.pi]
        rw [← hvol_eq,
          ← hmp_u.integral_comp (MeasurableEquiv.piUnique _).symm.measurableEmbedding]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        dsimp only [g, Function.comp_apply]
        congr 1
        ext i; fin_cases i; simp [MeasurableEquiv.piUnique]
      have hderiv_int : ∫ t in Ioc (0 : ℝ) 1, ‖deriv g t‖ =
          ‖Torus.gradient 0 (Torus.ofSmooth 1 φ)‖ := by
        have hint1 : ∫ y, ‖φ.derivToTorus 0 y‖ ∂torusMeasure 1 =
            ‖Torus.gradient 0 (Torus.ofSmooth 1 φ)‖ := by
          rw [Lp.norm_def, ← eLpNorm_congr_ae (Torus.gradient_ofSmooth 1 φ 0).symm,
            eLpNorm_one_eq_lintegral_enorm (φ.derivToTorus_memLp_top 0).aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_enorm
              ((φ.derivToTorus_memLp_top 0).integrable (le_top : (1 : ℝ≥0∞) ≤ ⊤)),
            ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
        rw [← hint1, integral_lift 1 (fun y => ‖φ.derivToTorus 0 y‖)]
        simp_rw [φ.derivToTorus_lift]
        rw [← (toLp_cell_measurePreserving 1).integral_comp
          (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding
          (fun x => ‖partialDeriv 0 φ x‖)]
        have hmp_u := (measurePreserving_piUnique (fun _ : Fin 1 =>
          volume.restrict (Ioc (0 : ℝ) 1))).symm
        have hvol_eq : Measure.pi (fun _ : Fin 1 => volume.restrict (Ioc (0 : ℝ) 1)) =
            volume.restrict (piCell 1) := by
          rw [volume_pi, ← Measure.restrict_pi_pi]
          simp [piCell, Set.pi]
        rw [← hvol_eq,
          ← hmp_u.integral_comp (MeasurableEquiv.piUnique _).symm.measurableEmbedding]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        rw [hd t]
        congr 2
        ext i; fin_cases i; simp [MeasurableEquiv.piUnique]
      have hae : ∀ᵐ x ∂torusMeasure 1, ‖φ.toTorus x - m‖ ≤ ‖Torus.ofSmooth 1 φ‖ := by
        refine Eventually.of_forall fun x => ?_
        let X := torusSection 1 x
        have hX : X 0 ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (torusSection_mem_cell 1 x 0)
        have hφx : φ.toTorus x = g (X 0) := by
          change φ X = φ (X 0 • EuclideanSpace.single 0 1)
          rw [← hcell_eq X]
        rw [hφx, hm_eq]
        exact (TorusPoincare.norm_sub_mean_le_integral_norm_deriv hg hX).trans
          (hderiv_int.trans_le (Torus.norm_gradient_le _ 0))
      have hb := eLpNorm_le_of_ae_bound (p := ⊤)
        (f := fun x => φ.toTorus x - m)
        (φ.toTorus_memLp_top.aestronglyMeasurable.sub aestronglyMeasurable_const) hae
      simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using hb
    have hconst_lp : eLpNorm (fun _ : UnitAddTorus (Fin 1) => m) ⊤ (torusMeasure 1) ≤
        ENNReal.ofReal ‖Torus.ofSmooth 1 φ‖ := by
      have hb := eLpNorm_le_of_ae_bound (p := ⊤) (μ := torusMeasure 1)
        (f := fun _ : UnitAddTorus (Fin 1) => m) aestronglyMeasurable_const
        (Eventually.of_forall fun _ => hmean_norm)
      simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using hb
    have hdecomp : φ.toTorus = (fun x => φ.toTorus x - m) + fun _ => m := by
      ext x; simp
    calc eLpNorm φ.toTorus ⊤ (torusMeasure 1)
        = eLpNorm ((fun x => φ.toTorus x - m) + fun _ => m) ⊤ (torusMeasure 1) := by
            rw [← hdecomp]
      _ ≤ eLpNorm (fun x => φ.toTorus x - m) ⊤ (torusMeasure 1) +
            eLpNorm (fun _ => m) ⊤ (torusMeasure 1) := eLpNorm_add_le le_top
      _ ≤ ENNReal.ofReal ‖Torus.ofSmooth 1 φ‖ + ENNReal.ofReal ‖Torus.ofSmooth 1 φ‖ :=
          add_le_add hsub_lp hconst_lp
      _ = ENNReal.ofReal 2 * ENNReal.ofReal ‖Torus.ofSmooth 1 φ‖ := by
          rw [← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  have hw11 := fun u₁ : Torus.W1p 1 1 =>
    memLp_and_eLpNorm_le_of_smooth_bound (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
      (by norm_num : (0 : ℝ) < 2) hsmooth_one u₁
  refine ⟨2, by norm_num, fun u => ?_⟩
  let u₁ : Torus.W1p 1 1 := monoExponent (Fact.out : (1 : ℝ≥0∞) ≤ p) u
  have hu₁_ae : (Torus.value u₁ : UnitAddTorus (Fin 1) → ℝ) =ᵐ[torusMeasure 1] Torus.value u :=
    value_monoExponent (Fact.out : (1 : ℝ≥0∞) ≤ p) u
  obtain ⟨hmem₁, hnorm₁⟩ := hw11 u₁
  refine ⟨hmem₁.ae_eq hu₁_ae, ?_⟩
  rw [← eLpNorm_congr_ae hu₁_ae]
  refine hnorm₁.trans ?_
  have hmono := ENNReal.ofReal_le_ofReal (norm_monoExponent_le (Fact.out : (1 : ℝ≥0∞) ≤ p) u)
  gcongr

end

end AnalysisBase.Sobolev
