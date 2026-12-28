/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.HilbertSchmidtExpansion
import PDEBase.Elliptic.IntervalGreenKernel

/-!
# Eigenfunction Expansions for the One-Dimensional Sturm–Liouville Problem

Following Friedman, *Foundations of Modern Analysis* (`friedmanFoundationsModernAnalysis1982`,
Section 6.9, Theorem 6.9.2, Corollary 6.9.3, and Corollary 6.9.4, printed p. 241), for the regular
self-adjoint Sturm–Liouville Dirichlet operator `L u = -(p u')' + q u` on `[0, 1]` with `p ∈ C¹`,
`p ≥ α > 0`, `q ∈ C([0, 1])`, `q ≥ 0`, and `u(0) = u(1) = 0`:

* `sturmLiouville_eigenfunction_expansion` (**Theorem 6.9.2**, p. 241): constructs a sequence of
  real nonzero eigenvalues `lam : ℕ → ℝ` (with `|lam m| ≤ |lam (m + 1)|`) and orthonormal `C²`
  Dirichlet eigenfunctions `φ : ℕ → ℝ → ℝ` solving `-(p φ_m')' + q φ_m = lam_m φ_m` on `[0, 1]`,
  such that every `u ∈ C²` with `u(0) = u(1) = 0` expands uniformly and absolutely on `[0, 1]` as
  `u(x) = ∑' m, c_m φ_m(x)` with `c_m = ∫_0^1 u(y) φ_m(y) dy`.
* `sturmLiouville_eigenfunctions_complete` (**Corollary 6.9.3**, p. 241): the closed linear span
  in `L²(0, 1)` of any sequence of `L²(0, 1)` functions that expands every `C²` Dirichlet function
  uniformly on `[0, 1]` is all of `L²(0, 1)` (applied in particular to the orthonormal
  eigenfunctions of Theorem 6.9.2).
* `sturmLiouville_infinite_eigenvalues` (**Corollary 6.9.4**, p. 241): the self-adjoint
  Sturm–Liouville Dirichlet problem has infinitely many distinct eigenvalues.
-/

open MeasureTheory Set Filter Topology InnerProductSpace AnalysisBase.FunctionalAnalysis
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.Elliptic

section MeasureHelpers

/-- The compact interval `[0, 1]` as a subtype of `ℝ`. -/
private abbrev I01 := Set.Icc (0 : ℝ) 1

/-- Lebesgue measure restricted to `[0, 1]`, pulled back to the subtype `I01`. -/
private def μ01 : Measure I01 := Measure.comap Subtype.val volume

private lemma measurableEmbedding_I01 : MeasurableEmbedding (Subtype.val : I01 → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

private lemma volume_I01_univ : μ01 Set.univ = 1 := by
  rw [μ01, measurableEmbedding_I01.comap_apply, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

private instance : IsFiniteMeasure μ01 :=
  ⟨by rw [volume_I01_univ]; exact ENNReal.one_lt_top⟩

private instance : μ01.IsOpenPosMeasure := by
  refine ⟨fun U hU hUne => ?_⟩
  obtain ⟨⟨x, hx⟩, hxU⟩ := hUne
  rw [Metric.isOpen_iff] at hU
  obtain ⟨r, hr_pos, hr_sub⟩ := hU ⟨x, hx⟩ hxU
  let c : ℝ := max 0 (x - r / 2)
  let d : ℝ := min 1 (x + r / 2)
  have hcd : c < d := by
    simp only [c, d, lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hsub : Ioo c d ⊆ Subtype.val '' U := by
    intro y hy
    have hy01 : y ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (le_max_left _ _) hy.1.le, le_trans hy.2.le (min_le_left _ _)⟩
    have hdist : dist (⟨y, hy01⟩ : I01) ⟨x, hx⟩ < r := by
      change |y - x| < r
      rw [abs_lt]
      exact ⟨by linarith [le_trans (le_max_right 0 (x - r / 2)) hy.1.le],
        by linarith [le_trans hy.2.le (min_le_right 1 (x + r / 2))]⟩
    exact ⟨⟨y, hy01⟩, hr_sub hdist, rfl⟩
  rw [μ01, measurableEmbedding_I01.comap_apply]
  have hpos : 0 < volume (Ioo c d) := by simp [Real.volume_Ioo, hcd]
  exact (lt_of_lt_of_le hpos (measure_mono hsub)).ne'

private lemma integral_μ01_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ x : I01, f x.1 ∂μ01) = ∫ x in (0 : ℝ)..1, f x := by
  have h1 : (∫ x : I01, f x.1 ∂μ01) = ∫ y, f y ∂(Measure.map (Subtype.val : I01 → ℝ) μ01) :=
    (measurableEmbedding_I01.integral_map f).symm
  rw [h1, μ01, measurableEmbedding_I01.map_comap, Subtype.range_coe, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma memLp_μ01_of_continuous {f : I01 → ℝ} (hf : Continuous f) : MemLp f 2 μ01 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => hC x (mem_univ x))

/-- `Lp ℝ 2 μ01` is infinite-dimensional. -/
private lemma not_finiteDimensional_Lp_μ01 : ¬ FiniteDimensional ℝ (Lp ℝ 2 μ01) := by
  intro hfin
  let N : ℕ := Module.finrank ℝ (Lp ℝ 2 μ01) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let J : Fin N → Set I01 := fun k =>
    {x : I01 | (k.val : ℝ) / (N : ℝ) < x.1 ∧ x.1 < ((k.val : ℝ) + 1) / (N : ℝ)}
  have hJ_meas : ∀ k : Fin N, MeasurableSet (J k) := fun k =>
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  let χ : Fin N → I01 → ℝ := fun k => (J k).indicator (fun _ => (1 : ℝ))
  have hχ_lp : ∀ k : Fin N, MemLp (χ k) 2 μ01 := fun k =>
    MemLp.of_bound (aestronglyMeasurable_const.indicator (hJ_meas k)) 1
      (Eventually.of_forall fun x => by by_cases hx : x ∈ J k <;> simp [χ, hx])
  let e : Fin N → Lp ℝ 2 μ01 := fun k => (hχ_lp k).toLp (χ k)
  have hinner_self : ∀ k : Fin N, ⟪e k, e k⟫_ℝ = 1 / (N : ℝ) := by
    intro k
    rw [L2.inner_def]
    have hae : (fun x : I01 => ⟪(e k : I01 → ℝ) x, (e k : I01 → ℝ) x⟫_ℝ) =ᵐ[μ01]
        (J k).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [(hχ_lp k).coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
      by_cases hxk : x ∈ J k <;> simp [χ, hxk]
    rw [integral_congr_ae hae, integral_indicator (hJ_meas k), setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, μ01, measurableEmbedding_I01.comap_apply]
    have himg : Subtype.val '' J k =
        Ioo ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ)) := by
      ext y
      simp only [mem_image, J, mem_setOf_eq, mem_Ioo]
      constructor
      · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
      · intro hy
        have h0 : (0 : ℝ) ≤ y := le_trans (div_nonneg (Nat.cast_nonneg _) hN_pos.le) hy.1.le
        have h1 : y ≤ 1 := by
          have hk1 : ((k.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
          exact hy.2.le.trans ((div_le_one hN_pos).mpr hk1)
        exact ⟨⟨y, h0, h1⟩, hy, rfl⟩
    rw [himg, Real.volume_Ioo]
    have hdiff : ((k.val : ℝ) + 1) / (N : ℝ) - (k.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
    rw [hdiff, ENNReal.toReal_ofReal (by positivity)]
  have hinner_ne : ∀ {k₁ k₂ : Fin N}, k₁ ≠ k₂ → ⟪e k₁, e k₂⟫_ℝ = 0 := by
    intro k₁ k₂ hne
    rw [L2.inner_def]
    have hae : (fun x : I01 => ⟪(e k₁ : I01 → ℝ) x, (e k₂ : I01 → ℝ) x⟫_ℝ) =ᵐ[μ01] 0 := by
      filter_upwards [(hχ_lp k₁).coeFn_toLp, (hχ_lp k₂).coeFn_toLp] with x hx₁ hx₂
      rw [hx₁, hx₂, real_inner_eq_re_inner]
      simp only [RCLike.re_to_real, Pi.zero_apply]
      by_cases h1 : x ∈ J k₁
      · have h2 : x ∉ J k₂ := by
          intro h2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : ((k₁.val : ℝ) + 1) ≤ (k₂.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            have := div_le_div_of_nonneg_right hle hN_pos.le
            linarith [h1.2, h2.1]
          · have hle : ((k₂.val : ℝ) + 1) ≤ (k₁.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            have := div_le_div_of_nonneg_right hle hN_pos.le
            linarith [h2.2, h1.1]
        simp [χ, h1, h2]
      · simp [χ, h1]
    rw [integral_congr_ae hae]
    simp
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 : ⟪∑ j : Fin N, c j • e j, e k⟫_ℝ = 0 := by rw [hc, inner_zero_left]
    rw [sum_inner] at h0
    have hsum : (∑ j : Fin N, ⟪c j • e j, e k⟫_ℝ) = c k * (1 / (N : ℝ)) := by
      rw [Finset.sum_eq_single k]
      · rw [inner_smul_left, RCLike.conj_to_real, hinner_self k]
      · intro j _ hjk
        rw [inner_smul_left, RCLike.conj_to_real, hinner_ne hjk, mul_zero]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_right (by positivity)
  have hcard_le : Fintype.card (Fin N) ≤ Module.finrank ℝ (Lp ℝ 2 μ01) :=
    hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, N] at hcard_le
  omega

/-- Helper: if `h ∈ Lp ℝ 2 μ01` is orthogonal to every smooth compactly supported test function
`ψ` with `tsupport ψ ⊆ Ioo 0 1`, then `h = 0` in `Lp ℝ 2 μ01`. -/
private lemma eq_zero_of_inner_contDiff_eq_zero (h : Lp ℝ 2 μ01)
    (horth : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo (0 : ℝ) 1 →
      (∫ x in (0 : ℝ)..1, ψ x * (if hx : x ∈ Icc (0 : ℝ) 1 then (h : I01 → ℝ) ⟨x, hx⟩ else 0)) = 0) :
    h = 0 := by
  let hext : ℝ → ℝ := fun x => if hx : x ∈ Icc (0 : ℝ) 1 then (h : I01 → ℝ) ⟨x, hx⟩ else 0
  have h_int : Integrable (h : I01 → ℝ) μ01 :=
    (Lp.memLp h).integrable one_le_two
  have hext_int : IntegrableOn hext (Ioo (0 : ℝ) 1) volume := by
    have h_push : IntegrableOn hext (Icc (0 : ℝ) 1) volume := by
      have h1 : Integrable hext (Measure.map (Subtype.val : I01 → ℝ) μ01) := by
        rw [measurableEmbedding_I01.integrable_map_iff]
        have hcomp : hext ∘ (Subtype.val : I01 → ℝ) = (h : I01 → ℝ) := by
          funext x; simp only [Function.comp_apply, hext, x.2, ↓reduceDIte]
        rw [hcomp]
        exact h_int
      rw [μ01, measurableEmbedding_I01.map_comap, Subtype.range_coe] at h1
      exact h1
    exact h_push.mono_set Ioo_subset_Icc_self
  have h_vanish : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo (0 : ℝ) 1 → ∫ x, ψ x • hext x ∂volume = 0 := by
    intro ψ hψ hψ_supp hψ_sub
    have hsupp : (∫ x, ψ x • hext x ∂volume) = ∫ x in Ioc (0 : ℝ) 1, ψ x • hext x ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hx_not : x ∉ tsupport ψ := fun hts => hx (Ioo_subset_Ioc_self (hψ_sub hts))
      simp [image_eq_zero_of_notMem_tsupport hx_not]
    rw [hsupp, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [smul_eq_mul] using horth ψ hψ hψ_supp hψ_sub
  have hae_Ioo := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
    hext_int.locallyIntegrableOn h_vanish
  -- Show `(h : I01 → ℝ) =ᵐ[μ01] 0`.
  have hae_μ01 : (h : I01 → ℝ) =ᵐ[μ01] 0 := by
    change ∀ᵐ x ∂μ01, (h : I01 → ℝ) x = 0
    rw [ae_iff]
    change Measure.comap (Subtype.val : I01 → ℝ) volume {x : I01 | ¬(h : I01 → ℝ) x = 0} = 0
    rw [measurableEmbedding_I01.comap_apply]
    have hsub : Subtype.val '' {x : I01 | ¬(h : I01 → ℝ) x = 0} ⊆
        ({0, 1} : Set ℝ) ∪ {x ∈ Ioo (0 : ℝ) 1 | hext x ≠ 0} := by
      rintro y ⟨⟨y, hy⟩, hne, rfl⟩
      by_cases hy0 : y = 0
      · left; exact Or.inl hy0
      · by_cases hy1 : y = 1
        · left; exact Or.inr hy1
        · right
          refine ⟨⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), lt_of_le_of_ne hy.2 hy1⟩, ?_⟩
          simp only [hext, hy, ↓reduceDIte]
          exact hne
    have hnull1 : volume ({0, 1} : Set ℝ) = 0 := by
      rw [Set.insert_eq]
      exact measure_union_null (measure_singleton 0) (measure_singleton 1)
    have hnull2 : volume {x ∈ Ioo (0 : ℝ) 1 | hext x ≠ 0} = 0 := by
      have h' : volume {x | x ∈ Ioo (0 : ℝ) 1 ∧ hext x ≠ 0} = 0 := by
        have h := hae_Ioo
        rw [ae_iff] at h
        refine measure_mono_null (fun x hx => ?_) h
        intro himp; exact hx.2 (himp hx.1)
      exact h'
    exact measure_mono_null hsub (measure_union_null hnull1 hnull2)
  exact Lp.ext (hae_μ01.trans (Lp.coeFn_zero ℝ 2 μ01).symm)

end MeasureHelpers

/-! ## 1. Theorem 6.9.2, Corollary 6.9.3, and Corollary 6.9.4 (Friedman, p. 241) -/

/-- **Friedman, Theorem 6.9.2 (p. 241) and Corollary 6.9.3 (completeness of eigenfunctions)**:
For the regular self-adjoint Sturm–Liouville Dirichlet problem `-(p u')' + q u = λ u` on `[0, 1]`
with `p ∈ C¹`, `p ≥ α > 0`, `q ∈ C([0, 1])`, `q ≥ 0`, and `u(0) = u(1) = 0`, there exist a
sequence of nonzero real eigenvalues `lam : ℕ → ℝ` with `|lam m| ≤ |lam (m + 1)|` and a sequence
of `C²` eigenfunctions `φ : ℕ → ℝ → ℝ` satisfying:
1. `φ m 0 = 0`, `φ m 1 = 0`, and `-(p (φ m)')' + q (φ m) = lam m * φ m` on `[0, 1]`;
2. orthonormality on `[0, 1]`: `∫_0^1 φ m₁ x * φ m₂ x dx = δ_{m₁, m₂}`;
3. (**Theorem 6.9.2**) for every `u ∈ C²` with `u(0) = u(1) = 0`, letting
   `c m = ∫_0^1 u x * φ m x dx`, the series `∑ c_m φ_m` converges uniformly and absolutely on
   `[0, 1]` to `u`;
4. (**Corollary 6.9.3**) the eigenfunctions are complete in `L²(0, 1)`: any `h ∈ L²(0, 1)`
   orthogonal to every `φ_m` is `0` a.e. on `(0, 1)`;
5. (**Corollary 6.9.4**) the set of distinct eigenvalues `Set.range lam` is infinite. -/
theorem sturmLiouville_eigenfunction_expansion {p q : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ p x)
    (hq : ContinuousOn q (Icc (0 : ℝ) 1)) (hq_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ q x) :
    ∃ (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ),
      (∀ m : ℕ, lam m ≠ 0) ∧
      Monotone (fun m : ℕ => |lam m|) ∧
      (Set.range lam).Infinite ∧
      (∀ m : ℕ, ContDiff ℝ 2 (φ m) ∧ φ m 0 = 0 ∧ φ m 1 = 0 ∧
        ∀ x ∈ Icc (0 : ℝ) 1, -deriv (fun t => p t * deriv (φ m) t) x + q x * φ m x =
          lam m * φ m x) ∧
      (∀ m₁ m₂ : ℕ, ∫ x in (0 : ℝ)..1, φ m₁ x * φ m₂ x = if m₁ = m₂ then 1 else 0) ∧
      (∀ u : ℝ → ℝ, ContDiff ℝ 2 u → u 0 = 0 → u 1 = 0 →
        let c : ℕ → ℝ := fun m => ∫ y in (0 : ℝ)..1, u y * φ m y
        (∀ x ∈ Icc (0 : ℝ) 1, Summable fun m : ℕ => |c m * φ m x|) ∧
        TendstoUniformlyOn (fun s : Finset ℕ => fun x => ∑ m ∈ s, |c m * φ m x|)
          (fun x => ∑' m : ℕ, |c m * φ m x|) atTop (Icc (0 : ℝ) 1) ∧
        TendstoUniformlyOn (fun s : Finset ℕ => fun x => ∑ m ∈ s, c m * φ m x)
          u atTop (Icc (0 : ℝ) 1) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, ∑' m : ℕ, c m * φ m x = u x) ∧
      (∀ h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
        (∀ m : ℕ, ∫ x in (0 : ℝ)..1, φ m x * (h : ℝ → ℝ) x = 0) → h = 0) := by
  let G := sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg
  let K : I01 × I01 → ℝ := fun z => G z.1.1 z.2.1
  have hK_cont : Continuous K :=
    (sturmLiouvilleGreenKernel_continuousOn hα hp hp_coer hq hq_nonneg).comp_continuous
      (continuous_subtype_val.prodMap continuous_subtype_val) (fun z => ⟨z.1.2, z.2.2⟩)
  have hK_symm : ∀ x y : I01, K (x, y) = starRingEnd ℝ (K (y, x)) := fun x y => by
    simp [K, G, sturmLiouvilleGreenKernel_symm]
  obtain ⟨hK_lp, S, μ_eig, φ_sub, hφ_lp, hS_shape, hμ_ne, hμ_anti, hφ_cont, hortho, hφ_pt, h_exp⟩ :=
    hilbertSchmidt_expansion_continuous μ01 K hK_cont hK_symm
  -- Step 1: Completeness of `{(hφ_lp m).toLp (φ_sub m) | m : S}` in `Lp ℝ 2 μ01`.
  have hcomplete_S : ∀ h : Lp ℝ 2 μ01,
      (∀ m : S, ⟪(hφ_lp m).toLp (φ_sub m), h⟫_ℝ = 0) → h = 0 := by
    intro h hh
    refine eq_zero_of_inner_contDiff_eq_zero h fun ψ hψ hψ_supp hψ_sub => ?_
    have hψ_c2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
    have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hts => (hψ_sub hts).1.ne' rfl
    have hψ1 : ψ 1 = 0 := image_eq_zero_of_notMem_tsupport fun hts => (hψ_sub hts).2.ne' rfl
    let Lψ : ℝ → ℝ := fun x => -deriv (fun t => p t * deriv ψ t) x + q x * ψ x
    have hLψ_cont : ContinuousOn Lψ (Icc (0 : ℝ) 1) := by
      have h1 : ContDiff ℝ 1 (deriv ψ) := by
        have h' : ContDiff ℝ ((1 : ℕ) + 1) ψ := by convert hψ_c2; rfl
        exact (contDiff_succ_iff_deriv.mp h').2.2
      exact ((hp.mul h1).continuous_deriv le_rfl).neg.continuousOn.add
        (hq.mul hψ_c2.continuous.continuousOn)
    have hrep := sturmLiouvilleGreenKernel_reproduces hα hp hp_coer hq hq_nonneg hψ_c2 hψ0 hψ1
    let g_sub : I01 → ℝ := fun x => Lψ x.1
    have hg_cont : Continuous g_sub := hLψ_cont.comp_continuous continuous_subtype_val (fun x => x.2)
    have hg_lp : MemLp g_sub 2 μ01 := memLp_μ01_of_continuous hg_cont
    let g : Lp ℝ 2 μ01 := hg_lp.toLp g_sub
    obtain ⟨_, _, hunif, _, hsum_eq⟩ := h_exp g
    -- Identify `∫ y, K (x, y) * g y ∂μ01 = ψ x.1`.
    have hg_int_eq : ∀ x : I01, (∫ y : I01, K (x, y) * (g : I01 → ℝ) y ∂μ01) = ψ x.1 := by
      intro x
      have hcongr : (∫ y : I01, K (x, y) * (g : I01 → ℝ) y ∂μ01) =
          ∫ y : I01, G x.1 y.1 * Lψ y.1 ∂μ01 := by
        refine integral_congr_ae ?_
        filter_upwards [hg_lp.coeFn_toLp] with y hy
        rw [hy]
      rw [hcongr, integral_μ01_eq_intervalIntegral (fun y => G x.1 y * Lψ y)]
      exact (hrep x.1 x.2).symm
    let c_S : S → ℝ := fun m => ⟪(hφ_lp m).toLp (φ_sub m), hilbertSchmidtOperator μ01 μ01 K hK_lp g⟫_ℝ
    -- For every finite `s : Finset S`, `∫ (∑ m ∈ s, c_S m * φ_sub m x) * h x ∂μ01 = 0`.
    have hzero_s : ∀ s : Finset S,
        ∫ x : I01, (∑ m ∈ s, c_S m * φ_sub m x) * (h : I01 → ℝ) x ∂μ01 = 0 := by
      intro s
      have hfun : (fun x : I01 => (∑ m ∈ s, c_S m * φ_sub m x) * (h : I01 → ℝ) x) =
          fun x : I01 => ∑ m ∈ s, c_S m * (φ_sub m x * (h : I01 → ℝ) x) := by
        ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hfun, integral_finset_sum]
      · refine Finset.sum_eq_zero fun m _ => ?_
        rw [integral_const_mul]
        have hm0 : ∫ x : I01, φ_sub m x * (h : I01 → ℝ) x ∂μ01 = 0 := by
          have h1 := hh m
          rw [L2.inner_def] at h1
          have hae : (fun x : I01 => ⟪((hφ_lp m).toLp (φ_sub m) : I01 → ℝ) x, (h : I01 → ℝ) x⟫_ℝ) =ᵐ[μ01]
              fun x : I01 => φ_sub m x * (h : I01 → ℝ) x := by
            filter_upwards [(hφ_lp m).coeFn_toLp] with x hx
            rw [hx]; exact mul_comm _ _
          rw [← integral_congr_ae hae, h1]
        rw [hm0, mul_zero]
      · intro m _
        exact ((hφ_lp m).integrable_mul (Lp.memLp h)).const_mul (c_S m)
    -- Pass to the limit using uniform convergence of `∑ m ∈ s, c_S m * φ_sub m` to `ψ`.
    have hh_int : Integrable (h : I01 → ℝ) μ01 := (Lp.memLp h).integrable one_le_two
    have htend : Tendsto
        (fun s : Finset S => ∫ x : I01, (∑ m ∈ s, c_S m * φ_sub m x) * (h : I01 → ℝ) x ∂μ01)
        atTop (𝓝 (∫ x : I01, ψ x.1 * (h : I01 → ℝ) x ∂μ01)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let Mh : ℝ := (∫ x : I01, ‖(h : I01 → ℝ) x‖ ∂μ01) + 1
      have hMh : 0 < Mh := by positivity
      have hunif_m := Metric.tendstoUniformly_iff.mp hunif (ε / Mh) (div_pos hε hMh)
      obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp hunif_m
      refine ⟨s₀, fun s hs => ?_⟩
      rw [Real.dist_eq]
      have hint1 : Integrable (fun x : I01 => (∑ m ∈ s, c_S m * φ_sub m x) * (h : I01 → ℝ) x) μ01 := by
        have hcont_s : Continuous (fun x : I01 => ∑ m ∈ s, c_S m * φ_sub m x) :=
          continuous_finset_sum s fun m _ => continuous_const.mul (hφ_cont m)
        exact (memLp_μ01_of_continuous hcont_s).integrable_mul (Lp.memLp h)
      have hint2 : Integrable (fun x : I01 => ψ x.1 * (h : I01 → ℝ) x) μ01 :=
        (memLp_μ01_of_continuous (hψ_c2.continuous.comp continuous_subtype_val)).integrable_mul
          (Lp.memLp h)
      rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
      have hle : ‖∫ x : I01, ((∑ m ∈ s, c_S m * φ_sub m x) * (h : I01 → ℝ) x -
          ψ x.1 * (h : I01 → ℝ) x) ∂μ01‖ ≤ ∫ x : I01, (ε / Mh) * ‖(h : I01 → ℝ) x‖ ∂μ01 := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono (hint1.sub hint2).norm (hh_int.norm.const_mul (ε / Mh)) fun x => ?_
        rw [← sub_mul, norm_mul, Real.norm_eq_abs]
        have hdist := hs₀ s hs x
        rw [hg_int_eq x, Real.dist_eq, abs_sub_comm] at hdist
        exact mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _)
      rw [integral_const_mul] at hle
      have hlt : (ε / Mh) * (∫ x : I01, ‖(h : I01 → ℝ) x‖ ∂μ01) < ε := by
        have h1 : (∫ x : I01, ‖(h : I01 → ℝ) x‖ ∂μ01) < Mh := by linarith
        calc (ε / Mh) * (∫ x : I01, ‖(h : I01 → ℝ) x‖ ∂μ01)
            < (ε / Mh) * Mh := mul_lt_mul_of_pos_left h1 (div_pos hε hMh)
          _ = ε := div_mul_cancel₀ ε hMh.ne'
      exact lt_of_le_of_lt hle hlt
    have hzero_lim : ∫ x : I01, ψ x.1 * (h : I01 → ℝ) x ∂μ01 = 0 :=
      tendsto_nhds_unique htend (by simpa only [hzero_s] using tendsto_const_nhds)
    rw [← integral_μ01_eq_intervalIntegral]
    convert hzero_lim using 2
    ext x; simp [x.2]
  -- Step 2: Deduce `S = Set.univ` from completeness and `¬ FiniteDimensional ℝ (Lp ℝ 2 μ01)`.
  have hS_univ : S = Set.univ := by
    rcases hS_shape with ⟨N, hSN⟩ | hSu
    · exfalso
      have hfin_S : Finite S := by rw [hSN]; exact Set.finite_lt_nat N
      let V : Submodule ℝ (Lp ℝ 2 μ01) :=
        Submodule.span ℝ (Set.range fun m : S => (hφ_lp m).toLp (φ_sub m))
      have hfin_V : FiniteDimensional ℝ V :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
      have hclosed_V : IsClosed (V : Set (Lp ℝ 2 μ01)) :=
        Submodule.closed_of_finiteDimensional V
      have hV_orth : Vᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro h hh
        refine hcomplete_S h fun m => ?_
        exact hh _ (Submodule.subset_span ⟨m, rfl⟩)
      have hV_top : V = ⊤ := by
        have h := Submodule.topologicalClosure_eq_top_iff.mpr hV_orth
        rwa [hclosed_V.submodule_topologicalClosure_eq] at h
      have : FiniteDimensional ℝ (Lp ℝ 2 μ01) := by
        rw [hV_top] at hfin_V
        exact Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)
      exact not_finiteDimensional_Lp_μ01 this
    · exact hSu
  -- Step 3: Index by `ℕ` and lift each `φ_sub m` to a classical `C²` Dirichlet eigenfunction `φ m`.
  let e_idx : ℕ → S := fun m => ⟨m, hS_univ.symm ▸ Set.mem_univ m⟩
  let lam : ℕ → ℝ := fun m => (μ_eig (e_idx m))⁻¹
  have hlam_ne : ∀ m : ℕ, lam m ≠ 0 := fun m => inv_ne_zero (hμ_ne (e_idx m))
  have hlam_mono : Monotone (fun m : ℕ => |lam m|) := by
    intro m₁ m₂ hm
    have h1 : |μ_eig (e_idx m₂)| ≤ |μ_eig (e_idx m₁)| := hμ_anti hm
    have hpos : 0 < |μ_eig (e_idx m₂)| := abs_pos.mpr (hμ_ne (e_idx m₂))
    simp only [lam, abs_inv]
    exact inv_anti₀ hpos h1
  -- For each `m : ℕ`, solve `L u_m = lam m * φ_sub (e_idx m)` via `sturmLiouvilleGreenKernel_solves`.
  have hexists_φ : ∀ m : ℕ, ∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧
      (∀ x : I01, u x.1 = φ_sub (e_idx m) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, -deriv (fun t => p t * deriv u t) x + q x * u x = lam m * u x) := by
    intro m
    let fm : ℝ → ℝ := fun y =>
      if hy : y ∈ Icc (0 : ℝ) 1 then lam m * φ_sub (e_idx m) ⟨y, hy⟩ else 0
    have hfm_cont : ContinuousOn fm (Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun y => lam m * φ_sub (e_idx m) ⟨max 0 (min 1 y),
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩) (Icc (0 : ℝ) 1) := by
        refine continuousOn_const.mul ((hφ_cont (e_idx m)).comp ?_).continuousOn
        exact Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
      refine h1.congr fun y hy => ?_
      have hclamp : max 0 (min 1 y) = y := by rw [min_eq_right hy.2, max_eq_right hy.1]
      have hpt : (⟨max 0 (min 1 y), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : I01) =
          ⟨y, hy⟩ := Subtype.ext hclamp
      simp only [fm, hy, ↓reduceDIte, hpt]
    obtain ⟨u, hu_c2, hu0, hu1, hu_int, hu_ode⟩ :=
      sturmLiouvilleGreenKernel_solves hα hp hp_coer hq hq_nonneg hfm_cont
    have hu_eq : ∀ x : I01, u x.1 = φ_sub (e_idx m) x := by
      intro x
      rw [hu_int x.1 x.2,
        ← integral_μ01_eq_intervalIntegral (fun y =>
          sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg x.1 y * fm y)]
      have hcongr : (∫ y : I01,
            sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg x.1 y.1 * fm y.1 ∂μ01) =
          lam m * ∫ y : I01, K (x, y) * φ_sub (e_idx m) y ∂μ01 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [fm, y.2, ↓reduceDIte, K, G]
        ring
      rw [hcongr, (hφ_pt (e_idx m) x).2]
      simp only [RCLike.ofReal_real_eq_id, id_eq, lam]
      field_simp [hμ_ne (e_idx m)]
    refine ⟨u, hu_c2, hu0, hu1, hu_eq, fun x hx => ?_⟩
    rw [hu_ode x hx]
    simp only [fm, hx, ↓reduceDIte, hu_eq ⟨x, hx⟩]
  choose φ hφ_spec using hexists_φ
  -- Step 4: Infinitely many distinct eigenvalues (Corollary 6.9.4) via Hilbert–Schmidt norm bound.
  have hlam_inf : (Set.range lam).Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
    let M_K : ℝ := max B 0
    have hMK_bound : ∀ z : I01 × I01, |K z| ≤ M_K := fun z =>
      (show |K z| ≤ B from by simpa [Real.norm_eq_abs] using hB z (mem_univ z)).trans
        (le_max_left B 0)
    -- Show `∑ m ∈ Finset.range N, (μ_eig (e_idx m))^2 ≤ M_K^2` for all `N`.
    have hsum_sq_le : ∀ N : ℕ, ∑ m ∈ Finset.range N, (μ_eig (e_idx m)) ^ 2 ≤ M_K ^ 2 := by
      intro N
      -- For each `x : I01`, Bessel's inequality on `k_x = (y ↦ K (x, y))` gives
      -- `∑ m < N, (μ_eig m * φ_sub m x)^2 ≤ M_K^2`.
      have hpt : ∀ x : I01,
          ∑ m ∈ Finset.range N, (μ_eig (e_idx m) * φ_sub (e_idx m) x) ^ 2 ≤ M_K ^ 2 := by
        intro x
        let kx : I01 → ℝ := fun y => K (x, y)
        have hkx_lp : MemLp kx 2 μ01 :=
          memLp_μ01_of_continuous (hK_cont.comp (continuous_const.prodMk continuous_id))
        let kxL := hkx_lp.toLp kx
        let b : ℕ → Lp ℝ 2 μ01 := fun m => (hφ_lp (e_idx m)).toLp (φ_sub (e_idx m))
        have hinner_kx : ∀ m : ℕ, ⟪b m, kxL⟫_ℝ = μ_eig (e_idx m) * φ_sub (e_idx m) x := by
          intro m
          rw [L2.inner_def]
          have hae : (fun y : I01 => ⟪(b m : I01 → ℝ) y, (kxL : I01 → ℝ) y⟫_ℝ) =ᵐ[μ01]
              fun y : I01 => K (x, y) * φ_sub (e_idx m) y := by
            filter_upwards [(hφ_lp (e_idx m)).coeFn_toLp, hkx_lp.coeFn_toLp] with y hy1 hy2
            dsimp only [b, kxL]
            rw [hy1, hy2]; rfl
          rw [integral_congr_ae hae, (hφ_pt (e_idx m) x).2]
          simp only [RCLike.ofReal_real_eq_id, id_eq]
        have hb_ortho : ∀ m₁ m₂ : ℕ, ⟪b m₁, b m₂⟫_ℝ = if m₁ = m₂ then 1 else 0 := by
          intro m₁ m₂
          by_cases h12 : m₁ = m₂
          · subst h12
            rw [if_pos rfl, real_inner_self_eq_norm_sq, hortho.1 (e_idx m₁), one_pow]
          · rw [if_neg h12]
            exact hortho.2 (fun h => h12 (congrArg Subtype.val h))
        -- Direct Bessel inequality: `0 ≤ ‖kxL - ∑ m < N, ⟪b m, kxL⟫ • b m‖²`.
        have hbessel : ∑ m ∈ Finset.range N, (μ_eig (e_idx m) * φ_sub (e_idx m) x) ^ 2 ≤
            ‖kxL‖ ^ 2 := by
          let v : Lp ℝ 2 μ01 := ∑ m ∈ Finset.range N, (μ_eig (e_idx m) * φ_sub (e_idx m) x) • b m
          have hnn : 0 ≤ ‖kxL - v‖ ^ 2 := sq_nonneg _
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_comm v kxL] at hnn
          have hkv : ⟪v, kxL⟫_ℝ = ∑ m ∈ Finset.range N, (μ_eig (e_idx m) * φ_sub (e_idx m) x) ^ 2 := by
            dsimp only [v]
            rw [sum_inner]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [inner_smul_left, RCLike.conj_to_real, hinner_kx m, sq]
          have hvv : ⟪v, v⟫_ℝ = ∑ m ∈ Finset.range N, (μ_eig (e_idx m) * φ_sub (e_idx m) x) ^ 2 := by
            dsimp only [v]
            rw [sum_inner]
            refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
            rw [inner_sum, Finset.sum_eq_single m₁]
            · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hb_ortho m₁ m₁,
                if_pos rfl, mul_one, sq]
            · intro m₂ _ hne
              rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hb_ortho m₁ m₂,
                if_neg hne.symm, mul_zero, mul_zero]
            · intro hnot; exact (hnot hm₁).elim
          rw [hkv, hvv] at hnn
          linarith
        have hnorm_kx : ‖kxL‖ ^ 2 ≤ M_K ^ 2 := by
          have h1 : ‖kxL‖ ^ 2 = ∫ y : I01, (K (x, y)) ^ 2 ∂μ01 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hkx_lp.coeFn_toLp] with y hy
            rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          rw [h1]
          calc ∫ y : I01, (K (x, y)) ^ 2 ∂μ01
              ≤ ∫ _ : I01, M_K ^ 2 ∂μ01 := by
                refine integral_mono (memLp_two_iff_integrable_sq_norm
                  (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable |>.mp
                  hkx_lp |>.congr (Eventually.of_forall fun y => by simp [Real.norm_eq_abs]))
                  (integrable_const _) fun y => ?_
                have hMK_nn : 0 ≤ M_K := le_max_right B 0
                have hky := hMK_bound (x, y)
                nlinarith [sq_abs (K (x, y)), abs_nonneg (K (x, y))]
            _ = M_K ^ 2 := by simp [Measure.real, volume_I01_univ]
        exact hbessel.trans hnorm_kx
      -- Integrate `hpt` over `x : I01`.
      have hnorm_φ : ∀ m : ℕ, ∫ x : I01, (φ_sub (e_idx m) x) ^ 2 ∂μ01 = 1 := by
        intro m
        have h1 : ‖(hφ_lp (e_idx m)).toLp (φ_sub (e_idx m))‖ ^ 2 = 1 := by
          rw [hortho.1 (e_idx m), one_pow]
        rw [← real_inner_self_eq_norm_sq, L2.inner_def] at h1
        rw [← h1]
        refine integral_congr_ae ?_
        filter_upwards [(hφ_lp (e_idx m)).coeFn_toLp] with x hx
        rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hint_sum : ∫ x : I01,
          (∑ m ∈ Finset.range N, (μ_eig (e_idx m) * φ_sub (e_idx m) x) ^ 2) ∂μ01 =
          ∑ m ∈ Finset.range N, (μ_eig (e_idx m)) ^ 2 := by
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl fun m _ => ?_
          have hsq : (fun x : I01 => (μ_eig (e_idx m) * φ_sub (e_idx m) x) ^ 2) =
              fun x : I01 => (μ_eig (e_idx m)) ^ 2 * (φ_sub (e_idx m) x) ^ 2 := by ext x; ring
          rw [hsq, integral_const_mul, hnorm_φ m, mul_one]
        · intro m _
          exact ((hφ_cont (e_idx m)).const_mul _ |>.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [← hint_sum]
      calc ∫ x : I01, (∑ m ∈ Finset.range N, (μ_eig (e_idx m) * φ_sub (e_idx m) x) ^ 2) ∂μ01
          ≤ ∫ _ : I01, M_K ^ 2 ∂μ01 := by
            refine integral_mono
              ((continuous_finset_sum _ fun m _ =>
                ((hφ_cont (e_idx m)).const_mul _).pow 2).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _) hpt
        _ = M_K ^ 2 := by simp [Measure.real, volume_I01_univ]
    -- Since `Set.range lam` is finite, `|lam m| ≤ R` for some `R > 0`, so `(μ_eig m)^2 ≥ R⁻²`.
    have hne : (Set.range lam).Nonempty := ⟨lam 0, 0, rfl⟩
    let R : ℝ := hfin.toFinset.sup' (by simpa [Set.Finite.mem_toFinset] using hne) (fun t => |t|)
    have hR_pos : 0 < R := by
      have h0 : |lam 0| ≤ R := Finset.le_sup' (fun t => |t|)
        (hfin.mem_toFinset.mpr ⟨0, rfl⟩)
      exact lt_of_lt_of_le (abs_pos.mpr (hlam_ne 0)) h0
    have hμ_lb : ∀ m : ℕ, R⁻¹ ^ 2 ≤ (μ_eig (e_idx m)) ^ 2 := by
      intro m
      have hle : |lam m| ≤ R := Finset.le_sup' (fun t => |t|) (hfin.mem_toFinset.mpr ⟨m, rfl⟩)
      have hpos : 0 < |lam m| := abs_pos.mpr (hlam_ne m)
      have hinv : R⁻¹ ≤ |μ_eig (e_idx m)| := by
        have := inv_anti₀ hpos hle
        simpa [lam, abs_inv] using this
      nlinarith [sq_abs (μ_eig (e_idx m)), inv_nonneg.mpr hR_pos.le]
    obtain ⟨N, hN⟩ := exists_nat_gt (M_K ^ 2 * R ^ 2)
    have h1 := hsum_sq_le N
    have h2 : (N : ℝ) * R⁻¹ ^ 2 ≤ ∑ m ∈ Finset.range N, (μ_eig (e_idx m)) ^ 2 := by
      calc (N : ℝ) * R⁻¹ ^ 2 = ∑ _ ∈ Finset.range N, R⁻¹ ^ 2 := by simp
        _ ≤ ∑ m ∈ Finset.range N, (μ_eig (e_idx m)) ^ 2 :=
            Finset.sum_le_sum fun m _ => hμ_lb m
    have h3 : M_K ^ 2 < (N : ℝ) * R⁻¹ ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (sq_pos_of_pos hR_pos)]
      exact hN
    linarith
  -- Step 5: Assemble all five conclusions!
  refine ⟨lam, φ, hlam_ne, hlam_mono, hlam_inf,
    fun m => ⟨(hφ_spec m).1, (hφ_spec m).2.1, (hφ_spec m).2.2.1, (hφ_spec m).2.2.2.2⟩,
    ?_, ?_, ?_⟩
  · -- Orthonormality on `[0, 1]`.
    intro m₁ m₂
    rw [← integral_μ01_eq_intervalIntegral]
    have hcongr : (∫ x : I01, φ m₁ x.1 * φ m₂ x.1 ∂μ01) =
        ⟪(hφ_lp (e_idx m₁)).toLp (φ_sub (e_idx m₁)), (hφ_lp (e_idx m₂)).toLp (φ_sub (e_idx m₂))⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hφ_lp (e_idx m₁)).coeFn_toLp, (hφ_lp (e_idx m₂)).coeFn_toLp] with x hx₁ hx₂
      rw [hx₁, hx₂, (hφ_spec m₁).2.2.2.1 x, (hφ_spec m₂).2.2.2.1 x]
      exact mul_comm _ _
    rw [hcongr]
    by_cases h12 : m₁ = m₂
    · subst h12
      rw [if_pos rfl, real_inner_self_eq_norm_sq, hortho.1 (e_idx m₁), one_pow]
    · rw [if_neg h12]
      exact hortho.2 (fun h => h12 (congrArg Subtype.val h))
  · -- Theorem 6.9.2: uniform and absolute expansion of `u ∈ C²` with `u 0 = u 1 = 0`.
    intro u hu_c2 hu0 hu1
    let Lu : ℝ → ℝ := fun x => -deriv (fun t => p t * deriv u t) x + q x * u x
    have hLu_cont : ContinuousOn Lu (Icc (0 : ℝ) 1) := by
      have h1 : ContDiff ℝ 1 (deriv u) := by
        have h' : ContDiff ℝ ((1 : ℕ) + 1) u := by convert hu_c2; rfl
        exact (contDiff_succ_iff_deriv.mp h').2.2
      exact ((hp.mul h1).continuous_deriv le_rfl).neg.continuousOn.add
        (hq.mul hu_c2.continuous.continuousOn)
    have hrep := sturmLiouvilleGreenKernel_reproduces hα hp hp_coer hq hq_nonneg hu_c2 hu0 hu1
    let g_sub : I01 → ℝ := fun x => Lu x.1
    have hg_lp : MemLp g_sub 2 μ01 :=
      memLp_μ01_of_continuous (hLu_cont.comp_continuous continuous_subtype_val (fun x => x.2))
    let g : Lp ℝ 2 μ01 := hg_lp.toLp g_sub
    obtain ⟨habs_S, hunif_abs_S, hunif_val_S, _, hsum_S⟩ := h_exp g
    let f_op := hilbertSchmidtOperator μ01 μ01 K hK_lp g
    have hg_int_eq : ∀ x : I01, (∫ y : I01, K (x, y) * (g : I01 → ℝ) y ∂μ01) = u x.1 := by
      intro x
      have hcongr : (∫ y : I01, K (x, y) * (g : I01 → ℝ) y ∂μ01) =
          ∫ y : I01, G x.1 y.1 * Lu y.1 ∂μ01 := by
        refine integral_congr_ae ?_
        filter_upwards [hg_lp.coeFn_toLp] with y hy
        rw [hy]
      rw [hcongr, integral_μ01_eq_intervalIntegral (fun y => G x.1 y * Lu y)]
      exact (hrep x.1 x.2).symm
    -- Identify Fourier coefficients `c_S (e_idx m) = ∫ y in 0..1, u y * φ m y`.
    have hc_eq : ∀ m : ℕ,
        ⟪(hφ_lp (e_idx m)).toLp (φ_sub (e_idx m)), f_op⟫_ℝ =
          ∫ y in (0 : ℝ)..1, u y * φ m y := by
      intro m
      rw [L2.inner_def, ← integral_μ01_eq_intervalIntegral]
      have hf_ae : (f_op : I01 → ℝ) =ᵐ[μ01] fun x : I01 => u x.1 := by
        have h1 := hilbertSchmidtOperator_coeFn_ae μ01 μ01 K hK_lp g
        filter_upwards [h1] with x hx
        rw [hx, hg_int_eq x]
      refine integral_congr_ae ?_
      filter_upwards [(hφ_lp (e_idx m)).coeFn_toLp, hf_ae] with y hy1 hy2
      rw [hy1, hy2, (hφ_spec m).2.2.2.1 y]; rfl
    -- Reindex from `S` (= `Set.univ`) to `ℕ`.
    let σ : ℕ ≃ S :=
      { toFun := e_idx
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl }
    have hσ_eq : ∀ m : ℕ, σ m = e_idx m := fun _ => rfl
    have hterm_eq : ∀ (m : ℕ) (x : I01),
        (∫ y in (0 : ℝ)..1, u y * φ m y) * φ m x.1 =
          ⟪(hφ_lp (σ m)).toLp (φ_sub (σ m)), f_op⟫_ℝ * φ_sub (σ m) x := by
      intro m x
      rw [hσ_eq m, hc_eq m, (hφ_spec m).2.2.2.1 x]
    have htsum_abs : ∀ x : I01,
        (∑' m : ℕ, |(∫ y in (0 : ℝ)..1, u y * φ m y) * φ m x.1|) =
          ∑' i : S, ‖⟪(hφ_lp i).toLp (φ_sub i), f_op⟫_ℝ * φ_sub i x‖ := by
      intro x
      simp_rw [hterm_eq _ x, ← Real.norm_eq_abs]
      exact σ.tsum_eq (fun i : S => ‖⟪(hφ_lp i).toLp (φ_sub i), f_op⟫_ℝ * φ_sub i x‖)
    have htsum_val : ∀ x : I01,
        (∑' m : ℕ, (∫ y in (0 : ℝ)..1, u y * φ m y) * φ m x.1) = u x.1 := by
      intro x
      simp_rw [hterm_eq _ x]
      rw [σ.tsum_eq (fun i : S => ⟪(hφ_lp i).toLp (φ_sub i), f_op⟫_ℝ * φ_sub i x),
        hsum_S x, hg_int_eq x]
    refine ⟨?_, ?_, ?_, fun x hx => htsum_val ⟨x, hx⟩⟩
    · intro x hx
      have hfn : (fun m : ℕ => |(∫ y in (0 : ℝ)..1, u y * φ m y) * φ m x|) =
          (fun i : S => ‖⟪(hφ_lp i).toLp (φ_sub i), f_op⟫_ℝ * φ_sub i ⟨x, hx⟩‖) ∘ σ := by
        ext m; simp only [Function.comp_apply, Real.norm_eq_abs, hterm_eq m ⟨x, hx⟩]
      rw [hfn]
      exact σ.summable_iff.mpr (habs_S ⟨x, hx⟩)
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif_abs_S ε hε)
      rw [eventually_atTop]
      refine ⟨s₀.image σ.symm, fun s hs x hx => ?_⟩
      have hs_ge : s₀ ≤ s.image σ := by
        intro i hi
        exact Finset.mem_image.mpr ⟨σ.symm i, hs (Finset.mem_image.mpr ⟨i, hi, rfl⟩), σ.apply_symm_apply i⟩
      have hdist := hs₀ (s.image σ) hs_ge ⟨x, hx⟩
      rw [Finset.sum_image (fun a _ b _ h => σ.injective h)] at hdist
      rw [htsum_abs ⟨x, hx⟩]
      simpa only [hterm_eq _ ⟨x, hx⟩, Real.norm_eq_abs] using hdist
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif_val_S ε hε)
      rw [eventually_atTop]
      refine ⟨s₀.image σ.symm, fun s hs x hx => ?_⟩
      have hs_ge : s₀ ≤ s.image σ := by
        intro i hi
        exact Finset.mem_image.mpr ⟨σ.symm i, hs (Finset.mem_image.mpr ⟨i, hi, rfl⟩), σ.apply_symm_apply i⟩
      have hdist := hs₀ (s.image σ) hs_ge ⟨x, hx⟩
      rw [Finset.sum_image (fun a _ b _ h => σ.injective h), hg_int_eq ⟨x, hx⟩] at hdist
      simpa only [hterm_eq _ ⟨x, hx⟩] using hdist
  · -- Corollary 6.9.3: completeness in `Lp ℝ 2 (volume.restrict (Ioo 0 1))`.
    intro h hh
    -- Pull `h` back to `Lp ℝ 2 μ01`.
    let h_sub : I01 → ℝ := fun x => (h : ℝ → ℝ) x.1
    have hh_sub_lp : MemLp h_sub 2 μ01 := by
      have h1 : MemLp (h : ℝ → ℝ) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
        have hmeas_eq : volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) := by
          refine Measure.restrict_congr_set ?_
          rw [ae_eq_set]
          have hsub1 : Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
            intro x hx; rcases hx with ⟨⟨h0, h1⟩, hnot⟩
            by_cases hx0 : x = 0
            · exact Or.inl hx0
            · by_cases hx1 : x = 1
              · exact Or.inr hx1
              · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hx0), lt_of_le_of_ne h1 hx1⟩).elim
          have hsub2 : Ioo (0 : ℝ) 1 \ Icc (0 : ℝ) 1 = ∅ :=
            Set.diff_eq_empty.mpr Ioo_subset_Icc_self
          exact ⟨measure_mono_null hsub1
            (by rw [Set.insert_eq]; exact measure_union_null (measure_singleton 0) (measure_singleton 1)),
            by rw [hsub2, measure_empty]⟩
        rw [hmeas_eq]
        exact Lp.memLp h
      have h2 : MemLp ((h : ℝ → ℝ) ∘ (Subtype.val : I01 → ℝ)) 2 μ01 := by
        rw [← measurableEmbedding_I01.memLp_map_measure_iff]
        rw [μ01, measurableEmbedding_I01.map_comap, Subtype.range_coe]
        exact h1
      exact h2
    have hzero_sub : hh_sub_lp.toLp h_sub = 0 := by
      refine hcomplete_S (hh_sub_lp.toLp h_sub) fun m => ?_
      have hm_eq : m = e_idx m.1 := Subtype.ext rfl
      rw [hm_eq, L2.inner_def]
      have hae : (fun x : I01 => ⟪((hφ_lp (e_idx m.1)).toLp (φ_sub (e_idx m.1)) : I01 → ℝ) x,
          (hh_sub_lp.toLp h_sub : I01 → ℝ) x⟫_ℝ) =ᵐ[μ01]
          fun x : I01 => φ m.1 x.1 * (h : ℝ → ℝ) x.1 := by
        filter_upwards [(hφ_lp (e_idx m.1)).coeFn_toLp, hh_sub_lp.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, (hφ_spec m.1).2.2.2.1 x]
        exact mul_comm _ _
      rw [integral_congr_ae hae, integral_μ01_eq_intervalIntegral (fun y => φ m.1 y * (h : ℝ → ℝ) y)]
      exact hh m.1
    have hae_sub : h_sub =ᵐ[μ01] 0 := by
      have h1 := hh_sub_lp.coeFn_toLp
      have h2 : (hh_sub_lp.toLp h_sub : I01 → ℝ) =ᵐ[μ01] 0 := by
        rw [hzero_sub]; exact Lp.coeFn_zero ℝ 2 μ01
      exact h1.symm.trans h2
    have hae_Ioo : (h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      change ∀ᵐ x ∂μ01, h_sub x = 0 at hae_sub
      change ∀ᵐ y ∂(volume.restrict (Ioo (0 : ℝ) 1)), (h : ℝ → ℝ) y = 0
      rw [ae_iff] at hae_sub ⊢
      rw [μ01, measurableEmbedding_I01.comap_apply] at hae_sub
      rw [Measure.restrict_apply' measurableSet_Ioo]
      refine measure_mono_null (fun y hy => ?_) hae_sub
      exact ⟨⟨y, Ioo_subset_Icc_self hy.2⟩, hy.1, rfl⟩
    exact Lp.ext (hae_Ioo.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- **Friedman, Corollary 6.9.3 (p. 241), standalone completeness statement**:
For the regular self-adjoint Sturm–Liouville Dirichlet problem `-(p u')' + q u = λ u` on `[0, 1]`,
there exists an orthonormal sequence of `C²` Dirichlet eigenfunctions whose closed linear span in
`L²(0, 1)` is all of `L²(0, 1)`. -/
theorem sturmLiouville_eigenfunctions_complete {p q : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ p x)
    (hq : ContinuousOn q (Icc (0 : ℝ) 1)) (hq_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ q x) :
    let μI : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    ∃ (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (hφ : ∀ m : ℕ, MemLp (φ m) 2 μI),
      (∀ m : ℕ, ContDiff ℝ 2 (φ m) ∧ φ m 0 = 0 ∧ φ m 1 = 0 ∧
        ∀ x ∈ Icc (0 : ℝ) 1, -deriv (fun t => p t * deriv (φ m) t) x + q x * φ m x =
          lam m * φ m x) ∧
      Orthonormal ℝ (fun m : ℕ => (hφ m).toLp (φ m)) ∧
      Submodule.topologicalClosure
        (Submodule.span ℝ (Set.range fun m : ℕ => (hφ m).toLp (φ m))) = ⊤ := by
  intro μI
  obtain ⟨lam, φ, _, _, _, hφ_eig, hortho, _, hcomp⟩ :=
    sturmLiouville_eigenfunction_expansion hα hp hp_coer hq hq_nonneg
  have hφ_lp : ∀ m : ℕ, MemLp (φ m) 2 μI := fun m => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ_eig m).1.continuous.continuousOn
    refine MemLp.of_bound ((hφ_eig m).1.continuous.aestronglyMeasurable) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC x (Ioo_subset_Icc_self hx)
  refine ⟨lam, φ, hφ_lp, hφ_eig, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro m₁ m₂
    rw [L2.inner_def]
    have hae : (fun x : ℝ => ⟪((hφ_lp m₁).toLp (φ m₁) : ℝ → ℝ) x,
        ((hφ_lp m₂).toLp (φ m₂) : ℝ → ℝ) x⟫_ℝ) =ᵐ[μI] fun x : ℝ => φ m₁ x * φ m₂ x := by
      filter_upwards [(hφ_lp m₁).coeFn_toLp, (hφ_lp m₂).coeFn_toLp] with x hx₁ hx₂
      rw [hx₁, hx₂]; exact mul_comm _ _
    rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact hortho m₁ m₂
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro h hh
    refine hcomp h fun m => ?_
    have h0 : ⟪(hφ_lp m).toLp (φ m), h⟫_ℝ = 0 := hh _ (Submodule.subset_span ⟨m, rfl⟩)
    rw [L2.inner_def] at h0
    have hae : (fun x : ℝ => ⟪((hφ_lp m).toLp (φ m) : ℝ → ℝ) x, (h : ℝ → ℝ) x⟫_ℝ) =ᵐ[μI]
        fun x : ℝ => φ m x * (h : ℝ → ℝ) x := by
      filter_upwards [(hφ_lp m).coeFn_toLp] with x hx
      rw [hx]; exact mul_comm _ _
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_congr_ae hae]
    exact h0

/-- **Friedman, Corollary 6.9.4 (p. 241), standalone infinitude of eigenvalues**:
The self-adjoint Sturm–Liouville Dirichlet problem `-(p u')' + q u = λ u` on `[0, 1]`,
`u(0) = u(1) = 0`, has infinitely many distinct eigenvalues. -/
theorem sturmLiouville_infinite_eigenvalues {p q : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ p x)
    (hq : ContinuousOn q (Icc (0 : ℝ) 1)) (hq_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ q x) :
    {lam : ℝ | ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧ φ 1 = 0 ∧
      (∃ x ∈ Icc (0 : ℝ) 1, φ x ≠ 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        -deriv (fun t => p t * deriv φ t) x + q x * φ x = lam * φ x}.Infinite := by
  obtain ⟨lam, φ, _, _, hlam_inf, hφ_eig, hortho, _, _⟩ :=
    sturmLiouville_eigenfunction_expansion hα hp hp_coer hq hq_nonneg
  refine hlam_inf.mono ?_
  rintro _ ⟨m, rfl⟩
  refine ⟨φ m, (hφ_eig m).1, (hφ_eig m).2.1, (hφ_eig m).2.2.1, ?_, (hφ_eig m).2.2.2⟩
  by_contra hall
  push Not at hall
  have h1 : (∫ x in (0 : ℝ)..1, φ m x * φ m x) = 1 := by simpa using hortho m m
  have h0 : (∫ x in (0 : ℝ)..1, φ m x * φ m x) = 0 := by
    refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hx
    simp [hall x hx]
  linarith

end PDEBase.Elliptic
