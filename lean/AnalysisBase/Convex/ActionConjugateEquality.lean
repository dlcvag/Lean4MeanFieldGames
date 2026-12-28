/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.IntegralFunctional
import AnalysisBase.Convex.IntegralFunctionalContinuousMap
import AnalysisBase.Convex.ActionConjugateIntegral
import AnalysisBase.Convex.ActionConjugateMeasurable

/-!
# The conjugate of an integral functional on `C(K, E)`: the reverse inequality and equality

For `J(u) = ∫ j(x, u(x)) dμ` on `C(K, E)` and `ℓ(u) = ∫ ⟪ρ(x), u(x)⟫ dμ` with `ρ ∈ L¹(μ)`, this file
proves `∫ j*(x, ρ(x)) dμ ≤ J*(ℓ)` (paper lines 1255–1262, "Rockafellar's interchange"), which
together with `conjugate_continuous_integral_le` gives equality.

Proof. Let `e` be a dense sequence of `E` and `φ_N(x) = max_{i ≤ N} (⟪ρ x, e i⟫ - j x (e i))`.
For fixed `N` the maximum is attained by a measurable, finitely valued, bounded `u_N`
(`exists_measurable_argmax`). Such a function is approximated almost everywhere by uniformly
bounded continuous functions `v_k` (density of `C(K)` in `L¹(μ)` and a radial retraction), and
dominated convergence, with the ball domination of `j` and its continuity, gives
`ℓ(v_k) - J(v_k) → ∫ φ_N`. Then `∫ φ_N ≤ J*(ℓ)`, and monotone convergence in `N` gives the claim,
because `φ_N ↑ j*(·, ρ)`. No convexity of `j` is used.

## Main results

* `AnalysisBase.Convex.erealIntegral_conjugate_le`: the reverse inequality.
* `AnalysisBase.Convex.conjugate_continuous_integral_eq`: equality.
* `AnalysisBase.Convex.exists_continuous_approx`: bounded continuous a.e. approximation.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace AnalysisBase.Convex

section ShiftedBound

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A criterion for `erealIntegral μ f ≤ y` for a measurable extended-real function bounded below
by an integrable real function `β`, in terms of the integral of the nonnegative function `f - β`. -/
theorem erealIntegral_le_coe_of_shifted (f : α → EReal) (hf : Measurable f) (β : α → ℝ)
    (hβ : Integrable β μ) (hlow : ∀ᵐ x ∂μ, (β x : EReal) ≤ f x) (y : ℝ)
    (h1 : ∫ x, β x ∂μ ≤ y)
    (h2 : ∫⁻ x, (f x - (β x : EReal)).toENNReal ∂μ ≤ ENNReal.ofReal (y - ∫ x, β x ∂μ)) :
    erealIntegral μ f ≤ (y : EReal) := by
  have hAm : MeasurableSet {x | f x = ⊤} := hf (measurableSet_singleton ⊤)
  have hA0 : μ {x | f x = ⊤} = 0 := by
    by_contra hne
    have htop : ∫⁻ x, (f x - (β x : EReal)).toENNReal ∂μ = ⊤ := by
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞) = ∫⁻ x, {x | f x = ⊤}.indicator (fun _ => (⊤ : ℝ≥0∞)) x ∂μ := by
            rw [lintegral_indicator_const hAm]
            simp [hne]
        _ ≤ _ := lintegral_mono fun x => by
            by_cases hx : f x = ⊤
            · simp [hx, EReal.top_sub_coe]
            · simp [hx]
    rw [htop] at h2
    exact absurd h2 (not_le.mpr ENNReal.ofReal_lt_top)
  have hfin : ∀ᵐ x ∂μ, f x ≠ ⊤ := by
    rw [ae_iff]; simpa using hA0
  have hae : (fun x => f x) =ᵐ[μ] fun x => (((f x).toReal : ℝ) : EReal) := by
    filter_upwards [hfin, hlow] with x hx hl
    refine (EReal.coe_toReal hx ?_).symm
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hl
  have hlow' : ∀ᵐ x ∂μ, β x ≤ (f x).toReal := by
    filter_upwards [hae, hlow] with x hx hl
    rw [hx] at hl
    exact EReal.coe_le_coe_iff.mp hl
  rw [erealIntegral_congr_ae hae]
  refine (erealIntegral_coe_le_coe_iff (fun x => (f x).toReal) β
    hf.ereal_toReal.aestronglyMeasurable hβ hlow' y).mpr ⟨h1, ?_⟩
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h2
  filter_upwards [hae] with x hx
  have : f x - (β x : EReal) = (((f x).toReal - β x : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    exact congrArg (· - (β x : EReal)) hx
  rw [this, EReal.real_coe_toENNReal]

end ShiftedBound

/-- The map `c ↦ (c - a).toENNReal` is continuous on `EReal` for a real `a`. -/
theorem tendsto_toENNReal_sub_coe {ι : Type*} {l : Filter ι} {F : ι → EReal} {c : EReal}
    (a : ℝ) (h : Tendsto F l (𝓝 c)) :
    Tendsto (fun i => (F i - (a : EReal)).toENNReal) l (𝓝 (c - (a : EReal)).toENNReal) := by
  have hc : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) (c, ((-a : ℝ) : EReal)) :=
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have h1 : Tendsto (fun i => F i + ((-a : ℝ) : EReal)) l (𝓝 (c + ((-a : ℝ) : EReal))) :=
    hc.tendsto.comp (h.prodMk_nhds tendsto_const_nhds)
  have h2 := (EReal.continuous_toENNReal.continuousAt.tendsto).comp h1
  simpa [Function.comp_def, sub_eq_add_neg, EReal.coe_neg] using h2

section Approximation

variable {K E : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- **Bounded continuous a.e. approximation.** A measurable function with values in the closed
ball of radius `R` is the almost-everywhere limit of continuous functions with values in the same
ball (Lusin's theorem in `L¹` form: density of `C(K)` in `L¹(μ)`, then a radial retraction). -/
theorem exists_continuous_approx (μ : Measure K) [IsFiniteMeasure μ] (u : K → E)
    (hu : Measurable u) (R : ℝ) (hR : 0 < R) (hbd : ∀ x, ‖u x‖ ≤ R) :
    ∃ v : ℕ → C(K, E), (∀ k x, ‖v k x‖ ≤ R) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => v k x) atTop (𝓝 (u x)) := by
  have hmem : MemLp u 1 μ := MemLp.of_bound hu.aestronglyMeasurable R
    (Eventually.of_forall fun x => hbd x)
  have hex : ∀ k : ℕ, ∃ g : BoundedContinuousFunction K E,
      eLpNorm (u - (g : K → E)) 1 μ ≤ (k : ℝ≥0∞)⁻¹ ∧ MemLp g 1 μ := fun k =>
    hmem.exists_boundedContinuous_eLpNorm_sub_le (by simp)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k))
  choose g hg _ using hex
  have hmeas : TendstoInMeasure μ (fun k => (g k : K → E)) atTop u := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun k => zero_le) (fun k => ?_)
    rw [eLpNorm_sub_comm]
    exact hg k
  obtain ⟨ns, -, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hpos : ∀ z : E, 0 < max R ‖z‖ := fun z => lt_max_of_lt_left hR
  let r : E → E := fun z => (R / max R ‖z‖) • z
  have hr : Continuous r :=
    Continuous.smul (continuous_const.div (continuous_const.max continuous_norm)
      (fun z => (hpos z).ne')) continuous_id
  have hrb : ∀ z, ‖r z‖ ≤ R := by
    intro z
    simp only [r, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (div_pos hR (hpos z)), div_mul_eq_mul_div, div_le_iff₀ (hpos z)]
    exact mul_le_mul_of_nonneg_left (le_max_right R ‖z‖) hR.le
  have hrid : ∀ z, ‖z‖ ≤ R → r z = z := by
    intro z hz
    simp only [r, max_eq_left hz, div_self hR.ne', one_smul]
  refine ⟨fun i => ⟨fun x => r (g (ns i) x), hr.comp (g (ns i)).continuous⟩,
    fun k x => hrb _, ?_⟩
  filter_upwards [hae] with x hx
  have := (hr.tendsto _).comp hx
  rwa [hrid _ (hbd x)] at this

end Approximation

section Main

variable {K E : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

omit [MetricSpace K] [CompactSpace K] [BorelSpace K] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
/-- Integrability of `x ↦ ⟪ρ x, w x⟫` for integrable `ρ` and bounded a.e. strongly measurable
`w`. -/
theorem integrable_inner_of_bound {μ : Measure K} {ρ : K → E} (hρ : Integrable ρ μ)
    {w : K → E} (hw : AEStronglyMeasurable w μ) {R : ℝ} (hb : ∀ x, ‖w x‖ ≤ R) :
    Integrable (fun x => inner ℝ (ρ x) (w x)) μ := by
  refine Integrable.mono' (hρ.norm.mul_const R) (hρ.aestronglyMeasurable.inner hw)
    (Eventually.of_forall fun x => ?_)
  calc ‖inner ℝ (ρ x) (w x)‖ ≤ ‖ρ x‖ * ‖w x‖ := norm_inner_le_norm _ _
    _ ≤ ‖ρ x‖ * R := by gcongr; exact hb x

/-- **A bounded measurable test function is seen by `J*`.** For a measurable `u` with `‖u‖ ≤ R`,
the pairing minus the value of `J` at `u` is at most `J*(ℓ)`: approximate `u` by continuous
functions and pass to the limit by dominated convergence. -/
theorem integral_sub_le_conjugate_of_bounded (μ : Measure K) [IsFiniteMeasure μ]
    (j : K → E → ℝ) (hj : Measurable (Function.uncurry j))
    (hcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hbound : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ,
      Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖j x z‖ ≤ b x)
    (ℓ : StrongDual ℝ C(K, E)) (ρ : K → E) (hρ : Integrable ρ μ)
    (hℓ : ∀ u : C(K, E), ℓ u = ∫ x, inner ℝ (ρ x) (u x) ∂μ)
    (u : K → E) (hu : Measurable u) (R : ℝ) (hR : 0 < R) (hbd : ∀ x, ‖u x‖ ≤ R) :
    (((∫ x, inner ℝ (ρ x) (u x) ∂μ - ∫ x, j x (u x) ∂μ : ℝ)) : EReal) ≤
      conjugate (fun w : C(K, E) => ((∫ x, j x (w x) ∂μ : ℝ) : EReal)) ℓ := by
  obtain ⟨v, hvb, hvlim⟩ := exists_continuous_approx μ u hu R hR hbd
  obtain ⟨b, hb, hbd'⟩ := hbound R hR
  have hℓlim : Tendsto (fun k => ℓ (v k)) atTop (𝓝 (∫ x, inner ℝ (ρ x) (u x) ∂μ)) := by
    simp_rw [hℓ]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ x‖ * R)
      (fun k => integrable_inner_of_bound hρ (v k).continuous.aestronglyMeasurable
        (hvb k) |>.aestronglyMeasurable) (hρ.norm.mul_const R) (fun k => ?_) ?_
    · refine Eventually.of_forall fun x => ?_
      calc ‖inner ℝ (ρ x) (v k x)‖ ≤ ‖ρ x‖ * ‖v k x‖ := norm_inner_le_norm _ _
        _ ≤ ‖ρ x‖ * R := by gcongr; exact hvb k x
    · filter_upwards [hvlim] with x hx
      exact (tendsto_const_nhds.inner hx)
  have hJlim : Tendsto (fun k => ∫ x, j x (v k x) ∂μ) atTop (𝓝 (∫ x, j x (u x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence b
      (fun k => (measurable_comp_continuousMap j hj (v k)).aestronglyMeasurable) hb
      (fun k => ?_) ?_
    · filter_upwards [hbd'] with x hx
      exact hx _ (hvb k x)
    · filter_upwards [hcont, hvlim] with x hx1 hx2
      exact (hx1.tendsto _).comp hx2
  have hlim : Tendsto (fun k => (((ℓ (v k) - ∫ x, j x (v k x) ∂μ : ℝ)) : EReal)) atTop
      (𝓝 (((∫ x, inner ℝ (ρ x) (u x) ∂μ - ∫ x, j x (u x) ∂μ : ℝ)) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (hℓlim.sub hJlim)
  refine le_of_tendsto' hlim fun k => ?_
  have := le_iSup (fun w : C(K, E) => ((ℓ w : ℝ) : EReal) -
    ((∫ x, j x (w x) ∂μ : ℝ) : EReal)) (v k)
  rw [← EReal.coe_sub] at this
  exact this

/-- **The reverse inequality of the integral–conjugate interchange** (paper lines 1255–1262):
if `ℓ` is given by a density `ρ ∈ L¹(μ)`, then `∫ j*(x, ρ x) dμ ≤ J*(ℓ)`. -/
theorem erealIntegral_conjugate_le (μ : Measure K) [IsFiniteMeasure μ]
    (j : K → E → ℝ) (hj : Measurable (Function.uncurry j))
    (hcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hbound : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ,
      Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖j x z‖ ≤ b x)
    (ℓ : StrongDual ℝ C(K, E)) (ρ : K → E) (hρm : Measurable ρ) (hρ : Integrable ρ μ)
    (hℓ : ∀ u : C(K, E), ℓ u = ∫ x, inner ℝ (ρ x) (u x) ∂μ) :
    conjugate (fun u : C(K, E) => ((∫ x, j x (u x) ∂μ : ℝ) : EReal)) ℓ ≥
      erealIntegral μ (fun x => conjugate (fun z => (j x z : EReal))
        (InnerProductSpace.toDual ℝ E (ρ x))) := by
  set Jstar := conjugate (fun u : C(K, E) => ((∫ x, j x (u x) ∂μ : ℝ) : EReal)) ℓ with hJ
  by_cases htop : Jstar = ⊤
  · rw [htop]; exact le_top
  have hbot : Jstar ≠ ⊥ := by
    have h0 := le_iSup (fun w : C(K, E) => ((ℓ w : ℝ) : EReal) -
      ((∫ x, j x (w x) ∂μ : ℝ) : EReal)) 0
    rw [← EReal.coe_sub] at h0
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h0
  obtain ⟨y, hy⟩ : ∃ y : ℝ, Jstar = (y : EReal) :=
    ⟨Jstar.toReal, (EReal.coe_toReal htop hbot).symm⟩
  -- the dense sequence, the finite maximizers
  set e : ℕ → E := TopologicalSpace.denseSeq E with he
  have hed : DenseRange e := TopologicalSpace.denseRange_denseSeq E
  set f : ℕ → K → ℝ := fun i x => inner ℝ (ρ x) (e i) - j x (e i) with hf
  have hfm : ∀ i, Measurable (f i) := fun i => by
    have h1 : Measurable (fun x => inner ℝ (ρ x) (e i)) := hρm.inner measurable_const
    have h2 : Measurable (fun x => j x (e i)) := hj.comp (measurable_id.prodMk measurable_const)
    exact h1.sub h2
  choose s hsm hsN hsmax using fun N => exists_measurable_argmax f hfm N
  set u : ℕ → K → E := fun N x => e (s N x) with hu
  have hum : ∀ N, Measurable (u N) := fun N => (measurable_from_nat (f := e)).comp (hsm N)
  set R : ℕ → ℝ := fun N => (∑ i ∈ Finset.range (N + 1), ‖e i‖) + 1 with hR
  have hRpos : ∀ N, 0 < R N := fun N => by
    have : 0 ≤ ∑ i ∈ Finset.range (N + 1), ‖e i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    simp only [hR]; linarith
  have hubd : ∀ N x, ‖u N x‖ ≤ R N := fun N x => by
    have : ‖e (s N x)‖ ≤ ∑ i ∈ Finset.range (N + 1), ‖e i‖ :=
      Finset.single_le_sum (f := fun i => ‖e i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hsN N x)))
    simp only [hu, hR]; linarith
  set φ : ℕ → K → ℝ := fun N x => f (s N x) x with hφ
  have hφeq : ∀ N x, φ N x = inner ℝ (ρ x) (u N x) - j x (u N x) := fun N x => rfl
  have hjint : ∀ N, Integrable (fun x => j x (u N x)) μ := by
    intro N
    obtain ⟨b, hb, hbd⟩ := hbound (R N) (hRpos N)
    refine Integrable.mono' hb ?_ ?_
    · exact (hj.comp (measurable_id.prodMk (hum N))).aestronglyMeasurable
    · filter_upwards [hbd] with x hx
      exact hx _ (hubd N x)
  have hinnint : ∀ N, Integrable (fun x => inner ℝ (ρ x) (u N x)) μ := fun N =>
    integrable_inner_of_bound hρ (hum N).aestronglyMeasurable (hubd N)
  have hφint : ∀ N, Integrable (φ N) μ := fun N => (hinnint N).sub (hjint N)
  have hφmono : ∀ x, Monotone (fun N => φ N x) := fun x N M hNM =>
    hsmax M x (s N x) ((hsN N x).trans hNM)
  have hs0 : ∀ x, s 0 x = 0 := fun x => Nat.le_zero.mp (hsN 0 x)
  set β : K → ℝ := φ 0 with hβ
  have hβint : Integrable β μ := hφint 0
  have hβle : ∀ N x, β x ≤ φ N x := fun N x => hφmono x (Nat.zero_le N)
  -- each level is below `J*`
  have hlevel : ∀ N, ((∫ x, φ N x ∂μ : ℝ) : EReal) ≤ (y : EReal) := by
    intro N
    have := integral_sub_le_conjugate_of_bounded μ j hj hcont hbound ℓ ρ hρ hℓ (u N) (hum N)
      (R N) (hRpos N) (hubd N)
    rw [← hJ, hy] at this
    have heq : ∫ x, φ N x ∂μ =
        ∫ x, inner ℝ (ρ x) (u N x) ∂μ - ∫ x, j x (u N x) ∂μ := by
      rw [← integral_sub (hinnint N) (hjint N)]
    rw [heq]; exact this
  -- the monotone limit
  set Φ : K → EReal := fun x => conjugate (fun z => (j x z : EReal))
    (InnerProductSpace.toDual ℝ E (ρ x)) with hΦ
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun N => ((φ N x : ℝ) : EReal)) atTop (𝓝 (Φ x)) := by
    filter_upwards [hcont] with x hx
    have hrw : Φ x = ⨆ n, ((f n x : ℝ) : EReal) :=
      conjugate_eq_iSup_dense (j x) hx (ρ x) hed
    have heq : ⨆ n, ((f n x : ℝ) : EReal) = ⨆ N, ((φ N x : ℝ) : EReal) := by
      refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun N => ?_)
      · exact (EReal.coe_le_coe_iff.mpr (hsmax n x n le_rfl)).trans
          (le_iSup (fun N => ((φ N x : ℝ) : EReal)) n)
      · exact le_iSup (fun n => ((f n x : ℝ) : EReal)) (s N x)
    rw [hrw, heq]
    exact tendsto_atTop_iSup fun N M h => EReal.coe_le_coe_iff.mpr (hφmono x h)
  have hΦm : AEMeasurable Φ μ :=
    aemeasurable_conjugate_density μ j hj hcont ρ hρm.aemeasurable
  set Φ' : K → EReal := hΦm.mk Φ with hΦ'
  have hΦ'm : Measurable Φ' := hΦm.measurable_mk
  have hΦΦ' : Φ =ᵐ[μ] Φ' := hΦm.ae_eq_mk
  rw [ge_iff_le, hy, erealIntegral_congr_ae hΦΦ']
  have hlow : ∀ᵐ x ∂μ, ((β x : ℝ) : EReal) ≤ Φ' x := by
    filter_upwards [hlim, hΦΦ'] with x hx hx'
    rw [← hx']
    exact ge_of_tendsto' hx fun N => EReal.coe_le_coe_iff.mpr (hβle N x)
  have hbdN : ∀ N, ∫ x, β x ∂μ ≤ y ∧ ∫⁻ x, ENNReal.ofReal (φ N x - β x) ∂μ ≤
      ENNReal.ofReal (y - ∫ x, β x ∂μ) := by
    intro N
    refine (erealIntegral_coe_le_coe_iff (φ N) β (hφint N).aestronglyMeasurable hβint
      (Eventually.of_forall (hβle N)) y).mp ?_
    rw [erealIntegral_coe_eq _ (hφint N)]
    exact hlevel N
  refine erealIntegral_le_coe_of_shifted Φ' hΦ'm β hβint hlow y (hbdN 0).1 ?_
  have hmono : ∀ᵐ x ∂μ, Monotone fun N => ENNReal.ofReal (φ N x - β x) :=
    Eventually.of_forall fun x N M h =>
      ENNReal.ofReal_le_ofReal (by linarith [hφmono x h])
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun N => ENNReal.ofReal (φ N x - β x)) atTop
      (𝓝 (Φ x - (β x : EReal)).toENNReal) := by
    filter_upwards [hlim] with x hx
    have := tendsto_toENNReal_sub_coe (β x) hx
    refine this.congr fun N => ?_
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
  have hT := lintegral_tendsto_of_tendsto_of_monotone
    (fun N => ((hφint N).sub hβint).aemeasurable.ennreal_ofReal) hmono hlim'
  have hle : ∫⁻ x, (Φ x - (β x : EReal)).toENNReal ∂μ ≤ ENNReal.ofReal (y - ∫ x, β x ∂μ) :=
    le_of_tendsto' hT fun N => by
      refine le_trans (le_of_eq (lintegral_congr fun x => rfl)) (hbdN N).2
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hle
  filter_upwards [hΦΦ'] with x hx
  rw [hx]

/-- **The conjugate of an integral functional on `C(K, E)` against an absolutely continuous
functional** (Rockafellar's interchange, paper lines 1255–1262): if `ℓ` is given by a density
`ρ ∈ L¹(μ)`, then `J*(ℓ) = ∫ j*(x, ρ x) dμ`, as an extended integral. -/
theorem conjugate_continuous_integral_eq (μ : Measure K) [IsFiniteMeasure μ]
    (j : K → E → ℝ) (hj : Measurable (Function.uncurry j))
    (hcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hbound : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ,
      Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖j x z‖ ≤ b x)
    (ℓ : StrongDual ℝ C(K, E)) (ρ : K → E) (hρm : Measurable ρ) (hρ : Integrable ρ μ)
    (hℓ : ∀ u : C(K, E), ℓ u = ∫ x, inner ℝ (ρ x) (u x) ∂μ) :
    conjugate (fun u : C(K, E) => ((∫ x, j x (u x) ∂μ : ℝ) : EReal)) ℓ =
      erealIntegral μ (fun x => conjugate (fun z => (j x z : EReal))
        (InnerProductSpace.toDual ℝ E (ρ x))) :=
  le_antisymm (conjugate_continuous_integral_le μ j hj hcont hbound ℓ ρ hρ hℓ)
    (erealIntegral_conjugate_le μ j hj hcont hbound ℓ ρ hρm hρ hℓ)

end Main

end AnalysisBase.Convex
