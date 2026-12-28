/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.DualitySigmaFinite
import AnalysisBase.Sobolev.IntervalCalculus
import AnalysisBase.Sobolev.IntervalEmbedding
import AnalysisBase.Spec.Sobolev.Interval

/-!
# Dual Representation of Sobolev Spaces on an Interval

This module formalizes the representation of continuous linear functionals on the one-dimensional
Sobolev spaces `W_0^{1,p}(I)` and `W^{1,p}(I)` for `1 ≤ p < ∞`, following Haim Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Chapter 8,
Section 8.3:

* `AnalysisBase.Sobolev.IntervalJet`, `AnalysisBase.Sobolev.intervalSobolevGraph`, and
  `AnalysisBase.Sobolev.intervalSobolevZero`: the `ℓ¹`-normed `L^p(I) × L^p(I)` jet space and the
  closed subspaces `W^{1,p}(I)` (Section 8.2, pp. 202–203) and `W_0^{1,p}(I)` (Section 8.3,
  Definition, p. 217), together with the bounded-interval zero-endpoint characterization
  `AnalysisBase.Sobolev.mem_intervalSobolevZero_Ioo_iff` (Theorem 8.12, p. 217).
* `AnalysisBase.Sobolev.intervalSobolevZero_strongDual_representation` and
  `AnalysisBase.Sobolev.existsUnique_intervalSobolevZero_functional` (Proposition 8.14,
  pp. 219–220): representation of `W^{-1,p'}(I) = (W_0^{1,p}(I))^*` by pairs
  `(f₀, f₁) ∈ L^{p'}(I) × L^{p'}(I)` with `‖F‖ = max ‖f₀‖ ‖f₁‖`, and the converse boundedness
  statement.
* `AnalysisBase.Sobolev.intervalSobolevZero_strongDual_representation_bounded` (Proposition 8.14,
  bounded-interval specialization, p. 220): on a bounded open interval `(a, b)`, every
  `F ∈ (W_0^{1,p}(a, b))^*` admits a representation `v ↦ ∫ f₁ v'` with `f₀ = 0`, where `‖f₁‖` is
  the operator norm of `F` with respect to the equivalent gradient norm `‖v'‖_{L^p(a, b)}`.
* `AnalysisBase.Sobolev.intervalSobolevGraph_strongDual_representation` and
  `AnalysisBase.Sobolev.existsUnique_intervalSobolevGraph_functional` (Section 8.3, Remark 21,
  p. 220): analogous dual representation and norm identity for `W^{1,p}(I)`.
-/

open MeasureTheory Set Filter Topology
open TopologicalSpace (Opens)
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace AnalysisBase.Sobolev

/-! ### Interval Sobolev jet space and subspaces `W^{1,p}(I)` and `W_0^{1,p}(I)` -/

private lemma memLp_restrict_of_continuous_hasCompactSupport {I : Set ℝ} {q : ℝ≥0∞}
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    MemLp ψ q (volume.restrict (I : Set ℝ)) :=
  (hψ.memLp_of_hasCompactSupport hsupp (p := q) (μ := volume)).restrict I

private def jetFstL (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IntervalJet I p →L[ℝ] Lp ℝ p (volume.restrict (I : Set ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun x => x.fst
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      rw [one_mul, WithLp.prod_norm_eq_of_L1]
      exact le_add_of_nonneg_right (norm_nonneg _))

private def jetSndL (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IntervalJet I p →L[ℝ] Lp ℝ p (volume.restrict (I : Set ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun x => x.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      rw [one_mul, WithLp.prod_norm_eq_of_L1]
      exact le_add_of_nonneg_left (norm_nonneg _))

private def jetInlL (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume.restrict (I : Set ℝ)) →L[ℝ] IntervalJet I p :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 1 (u, 0)
      map_add' := fun u v => by
        apply WithLp.ofLp_injective
        ext <;> simp
      map_smul' := fun c u => by
        apply WithLp.ofLp_injective
        ext <;> simp }
    1 (fun u => by simp)

private def jetInrL (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume.restrict (I : Set ℝ)) →L[ℝ] IntervalJet I p :=
  LinearMap.mkContinuous
    { toFun := fun g => WithLp.toLp 1 (0, g)
      map_add' := fun g h => by
        apply WithLp.ofLp_injective
        ext <;> simp
      map_smul' := fun c g => by
        apply WithLp.ofLp_injective
        ext <;> simp }
    1 (fun g => by simp)

private lemma jet_eq_inl_add_inr {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : IntervalJet I p) :
    x = jetInlL I p x.fst + jetInrL I p x.snd := by
  apply WithLp.ofLp_injective
  ext <;> simp [jetInlL, jetInrL]

/-- Membership in `intervalSobolevGraph I p` unfolds directly to the integration-by-parts identity
against `C¹` functions compactly supported in `I` (`Brezis`, Section 8.2, pp. 202–203). -/
theorem mem_intervalSobolevGraph_iff {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : IntervalJet I p) :
    x ∈ intervalSobolevGraph I p ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ I →
        ∫ t in I, x.fst t * deriv φ t = -∫ t in I, x.snd t * φ t :=
  Iff.rfl

private def compactTestPairingL {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Lp ℝ p (volume.restrict (I : Set ℝ)) →L[ℝ] ℝ := by
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hmem : MemLp ψ q (volume.restrict (I : Set ℝ)) :=
    memLp_restrict_of_continuous_hasCompactSupport hψ hsupp
  exact ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (I : Set ℝ)) p q).flip
    (hmem.toLp ψ)

private lemma compactTestPairingL_apply {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ)
    (u : Lp ℝ p (volume.restrict (I : Set ℝ))) :
    compactTestPairingL hψ hsupp u = ∫ t in I, u t * ψ t := by
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  dsimp [compactTestPairingL]
  rw [(ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral]
  exact integral_congr_ae ((ae_eq_refl u).mul (MemLp.coeFn_toLp _))

/-- The Sobolev weak-derivative graph `W^{1,p}(I)` is a closed subspace of `IntervalJet I p`
(`Brezis`, Proposition 8.1, p. 203). -/
theorem isClosed_intervalSobolevGraph (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (intervalSobolevGraph I p : Set (IntervalJet I p)) := by
  let T := {φ : ℝ → ℝ // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ I}
  have heq : (intervalSobolevGraph I p : Set (IntervalJet I p)) =
      ⋂ φ : T, {x : IntervalJet I p |
        ((compactTestPairingL (φ.2.1.continuous_deriv le_rfl) φ.2.2.1.deriv).comp (jetFstL I p) +
          (compactTestPairingL φ.2.1.continuous φ.2.2.1).comp (jetSndL I p)) x = 0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, mem_intervalSobolevGraph_iff]
    have hpair (φ : T) :
        (((compactTestPairingL (φ.2.1.continuous_deriv le_rfl) φ.2.2.1.deriv).comp (jetFstL I p) +
          (compactTestPairingL φ.2.1.continuous φ.2.2.1).comp (jetSndL I p)) x = 0) ↔
          ∫ t in I, x.fst t * deriv φ.1 t = -∫ t in I, x.snd t * φ.1 t := by
      rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change compactTestPairingL _ _ x.fst + compactTestPairingL _ _ x.snd = 0 ↔ _
      rw [compactTestPairingL_apply, compactTestPairingL_apply, add_eq_zero_iff_eq_neg]
    exact ⟨fun h φ => (hpair φ).mpr (h φ.1 φ.2.1 φ.2.2.1 φ.2.2.2),
      fun h φ hφ hsupp hsub => (hpair ⟨φ, hφ, hsupp, hsub⟩).mp (h ⟨φ, hφ, hsupp, hsub⟩)⟩
  rw [heq]
  exact isClosed_iInter fun φ => isClosed_eq (ContinuousLinearMap.continuous _) continuous_const

instance instCompleteSpaceIntervalSobolevGraph (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (intervalSobolevGraph I p) :=
  (isClosed_intervalSobolevGraph I p).completeSpace_coe

/-- `W_0^{1,p}(I)` is a closed linear subspace of `IntervalJet I p` (`Brezis`, Section 8.3,
p. 217). -/
theorem isClosed_intervalSobolevZero (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (intervalSobolevZero I p : Set (IntervalJet I p)) :=
  Submodule.isClosed_topologicalClosure _

instance instCompleteSpaceIntervalSobolevZero (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (intervalSobolevZero I p) :=
  (isClosed_intervalSobolevZero I p).completeSpace_coe

private def testJetSet (I : Opens ℝ) (p : ℝ≥0∞) : Set (IntervalJet I p) :=
  {x : IntervalJet I p | ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ I ∧ (x.fst : ℝ → ℝ) =ᵐ[volume.restrict (I : Set ℝ)] φ ∧
    (x.snd : ℝ → ℝ) =ᵐ[volume.restrict (I : Set ℝ)] deriv φ}

private lemma span_testJetSet_eq_self (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (Submodule.span ℝ (testJetSet I p) : Set (IntervalJet I p)) = testJetSet I p := by
  let S : Submodule ℝ (IntervalJet I p) :=
    { carrier := testJetSet I p
      zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero,
        by simp,
        (Lp.coeFn_zero ℝ p (volume.restrict (I : Set ℝ))),
        by simpa [deriv_const'] using (Lp.coeFn_zero ℝ p (volume.restrict (I : Set ℝ)))⟩
      add_mem' := by
        rintro x y ⟨φ, hφ, hφs, hφI, hx1, hx2⟩ ⟨ψ, hψ, hψs, hψI, hy1, hy2⟩
        refine ⟨φ + ψ, hφ.add hψ, hφs.add hψs,
          (tsupport_add φ ψ).trans (union_subset hφI hψI),
          (Lp.coeFn_add x.fst y.fst).trans (hx1.add hy1), ?_⟩
        have hderiv : deriv (φ + ψ) = deriv φ + deriv ψ := by
          ext t
          exact deriv_add (hφ.differentiable one_ne_zero t) (hψ.differentiable one_ne_zero t)
        rw [hderiv]
        exact (Lp.coeFn_add x.snd y.snd).trans (hx2.add hy2)
      smul_mem' := by
        rintro c x ⟨φ, hφ, hφs, hφI, hx1, hx2⟩
        refine ⟨c • φ, hφ.const_smul c, hφs.smul_left,
          (tsupport_smul_subset_right (fun _ => c) φ).trans hφI,
          (Lp.coeFn_smul c x.fst).trans (hx1.const_smul c), ?_⟩
        have hderiv : deriv (c • φ) = c • deriv φ := by
          ext t
          exact deriv_const_smul c (hφ.differentiable one_ne_zero t)
        rw [hderiv]
        exact (Lp.coeFn_smul c x.snd).trans (hx2.const_smul c) }
  change (Submodule.span ℝ (S : Set (IntervalJet I p)) : Set (IntervalJet I p)) = S
  rw [Submodule.span_eq]

private lemma coe_intervalSobolevZero (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (intervalSobolevZero I p : Set (IntervalJet I p)) = closure (testJetSet I p) := by
  change ((Submodule.span ℝ (testJetSet I p)).topologicalClosure : Set (IntervalJet I p)) = _
  rw [Submodule.topologicalClosure_coe, span_testJetSet_eq_self]

/-- Every element of `W_0^{1,p}(I)` belongs to the Sobolev weak-derivative graph `W^{1,p}(I)`
(`Brezis`, Section 8.3, p. 217). -/
theorem intervalSobolevZero_le_intervalSobolevGraph (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    intervalSobolevZero I p ≤ intervalSobolevGraph I p := by
  rw [← SetLike.coe_subset_coe, coe_intervalSobolevZero]
  refine closure_minimal ?_ (isClosed_intervalSobolevGraph I p)
  rintro x ⟨φ, hφ, hφ_supp, hφ_sub, hx1, hx2⟩ ψ hψ hψ_supp hψ_sub
  have h1 : ∫ t in I, x.fst t * deriv ψ t = ∫ t in I, φ t * deriv ψ t :=
    integral_congr_ae (hx1.mul (ae_eq_refl _))
  have h2 : ∫ t in I, x.snd t * ψ t = ∫ t in I, deriv φ t * ψ t :=
    integral_congr_ae (hx2.mul (ae_eq_refl _))
  rw [h1, h2]
  have h_lhs_eq : (∫ t in I, φ t * deriv ψ t) = ∫ t, φ t * deriv ψ t := by
    have hsub : tsupport φ ⊆ I := hφ_sub
    have h_ind : (fun t => φ t * deriv ψ t) =
        (tsupport φ).indicator (fun s => φ s * deriv ψ s) := by
      ext t
      by_cases ht : t ∈ tsupport φ
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht, zero_mul]
    rw [h_ind, integral_indicator (isClosed_tsupport φ).measurableSet,
      integral_indicator (isClosed_tsupport φ).measurableSet,
      Measure.restrict_restrict_of_subset hsub]
  have h_rhs_eq : (∫ t in I, deriv φ t * ψ t) = ∫ t, deriv φ t * ψ t := by
    have hsub : tsupport (deriv φ) ⊆ I := tsupport_deriv_subset.trans hφ_sub
    have h_ind : (fun t => deriv φ t * ψ t) =
        (tsupport (deriv φ)).indicator (fun s => deriv φ s * ψ s) := by
      ext t
      by_cases ht : t ∈ tsupport (deriv φ)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht, zero_mul]
    rw [h_ind, integral_indicator (isClosed_tsupport (deriv φ)).measurableSet,
      integral_indicator (isClosed_tsupport (deriv φ)).measurableSet,
      Measure.restrict_restrict_of_subset hsub]
  rw [h_lhs_eq, h_rhs_eq]
  have hφd : ∀ t ∈ tsupport ψ, HasDerivAt φ (deriv φ t) t :=
    fun t _ => (hφ.differentiable one_ne_zero t).hasDerivAt
  have hψd : ∀ t ∈ tsupport φ, HasDerivAt ψ (deriv ψ t) t :=
    fun t _ => (hψ.differentiable one_ne_zero t).hasDerivAt
  have hint1 : Integrable (φ * deriv ψ) volume :=
    (hφ.continuous.mul (hψ.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      (hφ_supp.mul_right)
  have hint2 : Integrable (deriv φ * ψ) volume :=
    ((hφ.continuous_deriv le_rfl).mul hψ.continuous).integrable_of_hasCompactSupport
      (hφ_supp.deriv.mul_right)
  have hint3 : Integrable (φ * ψ) volume :=
    (hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (hφ_supp.mul_right)
  exact integral_mul_deriv_eq_deriv_mul_of_integrable hφd hψd hint1 hint2 hint3

/-- On a bounded open interval `(a, b)` (`a < b`) and for `1 ≤ p < ∞`, a jet belongs to
`W_0^{1,p}(a, b)` if and only if it belongs to `W^{1,p}(a, b)` and its continuous representative
on `[a, b]` vanishes at `a` and `b` (`Brezis`, Theorem 8.12, p. 217). -/
theorem mem_intervalSobolevZero_Ioo_iff {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (x : IntervalJet ⟨Set.Ioo a b, isOpen_Ioo⟩ p) :
    x ∈ intervalSobolevZero ⟨Set.Ioo a b, isOpen_Ioo⟩ p ↔
      x ∈ intervalSobolevGraph ⟨Set.Ioo a b, isOpen_Ioo⟩ p ∧
      ∃ u_tilde : ℝ → ℝ, ContinuousOn u_tilde (Set.Icc a b) ∧
        (x.fst : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] u_tilde ∧
        u_tilde a = 0 ∧ u_tilde b = 0 := by
  let μ := volume.restrict ((⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)
  have hp1 : 1 ≤ p := Fact.out
  have hweak_conv : x ∈ intervalSobolevGraph ⟨Set.Ioo a b, isOpen_Ioo⟩ p ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
        ∫ t in a..b, x.fst t * deriv φ t = -∫ t in a..b, x.snd t * φ t := by
    simp only [mem_intervalSobolevGraph_iff, TopologicalSpace.Opens.coe_mk,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  constructor
  · intro hx
    have hx_graph : x ∈ intervalSobolevGraph ⟨Set.Ioo a b, isOpen_Ioo⟩ p :=
      intervalSobolevZero_le_intervalSobolevGraph ⟨Set.Ioo a b, isOpen_Ioo⟩ p hx
    have hx_weak := hweak_conv.mp hx_graph
    obtain ⟨C, _, hsup⟩ := interval_sobolev_sup_bound (sub_pos.mpr hab)
    obtain ⟨⟨u_tilde, hu_cont, hu_ae⟩, _, _⟩ :=
      hsup rfl hp1 (Lp.memLp x.fst) (Lp.memLp x.snd) hx_weak
    have hx_cl : x ∈ closure (testJetSet ⟨Set.Ioo a b, isOpen_Ioo⟩ p) := by
      rwa [← coe_intervalSobolevZero]
    obtain ⟨w, hw_mem, hw_tendsto⟩ := mem_closure_iff_seq_limit.mp hx_cl
    choose φ hφ hφ_supp hφ_sub hw1 hw2 using hw_mem
    have h_dist : Tendsto (fun n => dist (w n) x) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hw_tendsto
    have h_fst_norm : Tendsto (fun n => ‖(w n).fst - x.fst‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h_dist
      rw [WithLp.prod_dist_eq_of_L1, dist_eq_norm, dist_eq_norm]
      exact le_add_of_nonneg_right (norm_nonneg _)
    have h_snd_norm : Tendsto (fun n => ‖(w n).snd - x.snd‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h_dist
      rw [WithLp.prod_dist_eq_of_L1, dist_eq_norm, dist_eq_norm]
      exact le_add_of_nonneg_left (norm_nonneg _)
    have h_fst_eLp : Tendsto (fun n => eLpNorm (fun t => φ n t - x.fst t) p μ) atTop (𝓝 0) := by
      have h_ofReal := (ENNReal.continuous_ofReal.tendsto 0).comp h_fst_norm
      rw [Function.comp_def, ENNReal.ofReal_zero] at h_ofReal
      refine h_ofReal.congr fun n => ?_
      have hae : ((w n).fst - x.fst : Lp ℝ p μ) =ᵐ[μ] fun t => φ n t - x.fst t := by
        filter_upwards [Lp.coeFn_sub (w n).fst x.fst, hw1 n] with t ht hwt
        rw [ht, Pi.sub_apply, hwt]
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae hae]
    have h_snd_eLp :
        Tendsto (fun n => eLpNorm (fun t => deriv (φ n) t - x.snd t) p μ) atTop (𝓝 0) := by
      have h_ofReal := (ENNReal.continuous_ofReal.tendsto 0).comp h_snd_norm
      rw [Function.comp_def, ENNReal.ofReal_zero] at h_ofReal
      refine h_ofReal.congr fun n => ?_
      have hae : ((w n).snd - x.snd : Lp ℝ p μ) =ᵐ[μ] fun t => deriv (φ n) t - x.snd t := by
        filter_upwards [Lp.coeFn_sub (w n).snd x.snd, hw2 n] with t ht hwt
        rw [ht, Pi.sub_apply, hwt]
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae hae]
    have hzero := (interval_sobolev_zero_boundary hab hp1 hp_top (Lp.memLp x.fst)
      (Lp.memLp x.snd) hx_weak hu_cont hu_ae).mpr
      ⟨φ, hφ, hφ_supp, hφ_sub, h_fst_eLp, h_snd_eLp⟩
    exact ⟨hx_graph, u_tilde, hu_cont, hu_ae, hzero.1, hzero.2⟩
  · rintro ⟨hx_graph, u_tilde, hu_cont, hu_ae, hua, hub⟩
    have hx_weak := hweak_conv.mp hx_graph
    obtain ⟨φ, hφ, hφ_supp, hφ_sub, h_fst_eLp, h_snd_eLp⟩ :=
      (interval_sobolev_zero_boundary hab hp1 hp_top (Lp.memLp x.fst) (Lp.memLp x.snd)
        hx_weak hu_cont hu_ae).mp ⟨hua, hub⟩
    have hφ_mem : ∀ n, MemLp (φ n) p μ := fun n =>
      memLp_restrict_of_continuous_hasCompactSupport (hφ n).continuous (hφ_supp n)
    have hdφ_mem : ∀ n, MemLp (deriv (φ n)) p μ := fun n =>
      memLp_restrict_of_continuous_hasCompactSupport ((hφ n).continuous_deriv le_rfl)
        (hφ_supp n).deriv
    let w : ℕ → IntervalJet ⟨Set.Ioo a b, isOpen_Ioo⟩ p :=
      fun n => WithLp.toLp 1 ((hφ_mem n).toLp (φ n), (hdφ_mem n).toLp (deriv (φ n)))
    have hw_mem : ∀ n, w n ∈ testJetSet ⟨Set.Ioo a b, isOpen_Ioo⟩ p := fun n =>
      ⟨φ n, hφ n, hφ_supp n, hφ_sub n, (hφ_mem n).coeFn_toLp, (hdφ_mem n).coeFn_toLp⟩
    have h_fst_lim : Tendsto (fun n => ‖(w n).fst - x.fst‖) atTop (𝓝 0) := by
      have h_toReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_fst_eLp
      rw [Function.comp_def, ENNReal.toReal_zero] at h_toReal
      refine h_toReal.congr fun n => ?_
      have hae : ((w n).fst - x.fst : Lp ℝ p μ) =ᵐ[μ] fun t => φ n t - x.fst t := by
        have hw1n : (w n).fst = (hφ_mem n).toLp (φ n) := rfl
        rw [hw1n]
        filter_upwards [Lp.coeFn_sub ((hφ_mem n).toLp (φ n)) x.fst, (hφ_mem n).coeFn_toLp] with
          t ht hwt
        rw [ht, Pi.sub_apply, hwt]
      rw [Lp.norm_def, eLpNorm_congr_ae hae]; rfl
    have h_snd_lim : Tendsto (fun n => ‖(w n).snd - x.snd‖) atTop (𝓝 0) := by
      have h_toReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_snd_eLp
      rw [Function.comp_def, ENNReal.toReal_zero] at h_toReal
      refine h_toReal.congr fun n => ?_
      have hae : ((w n).snd - x.snd : Lp ℝ p μ) =ᵐ[μ] fun t => deriv (φ n) t - x.snd t := by
        have hw2n : (w n).snd = (hdφ_mem n).toLp (deriv (φ n)) := rfl
        rw [hw2n]
        filter_upwards [Lp.coeFn_sub ((hdφ_mem n).toLp (deriv (φ n))) x.snd,
          (hdφ_mem n).coeFn_toLp] with t ht hwt
        rw [ht, Pi.sub_apply, hwt]
      rw [Lp.norm_def, eLpNorm_congr_ae hae]; rfl
    have hw_lim : Tendsto w atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h_add := h_fst_lim.add h_snd_lim
      rw [add_zero] at h_add
      refine h_add.congr fun n => ?_
      rw [WithLp.prod_dist_eq_of_L1, dist_eq_norm, dist_eq_norm]
    have hx_cl : x ∈ closure (testJetSet ⟨Set.Ioo a b, isOpen_Ioo⟩ p) :=
      mem_closure_of_tendsto hw_lim (Eventually.of_forall hw_mem)
    rwa [← coe_intervalSobolevZero] at hx_cl

/-! ### Core duality helpers for subspaces of `IntervalJet I p` -/

private theorem submodule_intervalJet_strongDual_representation {I : Opens ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (M : Submodule ℝ (IntervalJet I p)) (F : StrongDual ℝ M) :
    ∃ f₀ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (I : Set ℝ)),
      (∀ v : M,
        Integrable (fun x => f₀ x * (v : IntervalJet I p).fst x) (volume.restrict (I : Set ℝ)) ∧
        Integrable (fun x => f₁ x * (v : IntervalJet I p).snd x) (volume.restrict (I : Set ℝ)) ∧
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) ∧
      ‖F‖ = max ‖f₀‖ ‖f₁‖ := by
  let μ := volume.restrict (I : Set ℝ)
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have : ENNReal.HolderConjugate q p := ENNReal.HolderConjugate.symm
  obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq M F
  obtain ⟨f₀, hf₀_norm, hf₀_rep, _⟩ :=
    AnalysisBase.Lp.exists_representer_of_sigmaFinite (μ := μ) (q := q) hp_top
      (Φ.comp (jetInlL I p))
  obtain ⟨f₁, hf₁_norm, hf₁_rep, _⟩ :=
    AnalysisBase.Lp.exists_representer_of_sigmaFinite (μ := μ) (q := q) hp_top
      (Φ.comp (jetInrL I p))
  have hΦ_apply : ∀ x : IntervalJet I p,
      Φ x = (∫ t in I, f₀ t * x.fst t) + ∫ t in I, f₁ t * x.snd t := by
    intro x
    conv_lhs => rw [jet_eq_inl_add_inr x]
    rw [map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      hf₀_rep x.fst, hf₁_rep x.snd]
  have hnorm_max : ‖Φ‖ = max ‖f₀‖ ‖f₁‖ := by
    apply le_antisymm
    · refine Φ.opNorm_le_bound (le_max_of_le_left (norm_nonneg f₀)) fun x => ?_
      rw [Real.norm_eq_abs, hΦ_apply x, WithLp.prod_norm_eq_of_L1]
      have h0 : |∫ t in I, f₀ t * x.fst t| ≤ ‖f₀‖ * ‖x.fst‖ := by
        rw [← Real.norm_eq_abs, ← hf₀_rep x.fst, hf₀_norm]
        exact (Φ.comp (jetInlL I p)).le_opNorm x.fst
      have h1 : |∫ t in I, f₁ t * x.snd t| ≤ ‖f₁‖ * ‖x.snd‖ := by
        rw [← Real.norm_eq_abs, ← hf₁_rep x.snd, hf₁_norm]
        exact (Φ.comp (jetInrL I p)).le_opNorm x.snd
      calc
        |(∫ t in I, f₀ t * x.fst t) + ∫ t in I, f₁ t * x.snd t|
            ≤ |∫ t in I, f₀ t * x.fst t| + |∫ t in I, f₁ t * x.snd t| := abs_add_le _ _
        _ ≤ ‖f₀‖ * ‖x.fst‖ + ‖f₁‖ * ‖x.snd‖ := add_le_add h0 h1
        _ ≤ max ‖f₀‖ ‖f₁‖ * ‖x.fst‖ + max ‖f₀‖ ‖f₁‖ * ‖x.snd‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        _ = max ‖f₀‖ ‖f₁‖ * (‖x.fst‖ + ‖x.snd‖) := (mul_add _ _ _).symm
    · refine max_le ?_ ?_
      · rw [hf₀_norm]
        refine (Φ.comp (jetInlL I p)).opNorm_le_bound (norm_nonneg Φ) fun u => ?_
        simpa [jetInlL] using Φ.le_opNorm (WithLp.toLp 1 (u, 0))
      · rw [hf₁_norm]
        refine (Φ.comp (jetInrL I p)).opNorm_le_bound (norm_nonneg Φ) fun g => ?_
        simpa [jetInrL] using Φ.le_opNorm (WithLp.toLp 1 (0, g))
  refine ⟨f₀, f₁, fun v => ?_, hΦ_norm.symm.trans hnorm_max⟩
  refine ⟨(Lp.memLp f₀).integrable_mul (Lp.memLp (v : IntervalJet I p).fst),
    (Lp.memLp f₁).integrable_mul (Lp.memLp (v : IntervalJet I p).snd), ?_⟩
  rw [← hΦ_ext v, hΦ_apply (v : IntervalJet I p)]

private theorem existsUnique_submodule_intervalJet_functional {I : Opens ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (M : Submodule ℝ (IntervalJet I p))
    (f₀ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (I : Set ℝ))) :
    (∃! F : StrongDual ℝ M,
      ∀ v : M,
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) ∧
    ∀ F : StrongDual ℝ M,
      (∀ v : M,
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) →
      ‖F‖ ≤ max ‖f₀‖ ‖f₁‖ := by
  let μ := volume.restrict (I : Set ℝ)
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let L₀ : Lp ℝ p μ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p f₀
  let L₁ : Lp ℝ p μ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p f₁
  let Φ : StrongDual ℝ (IntervalJet I p) :=
    L₀.comp (jetFstL I p) + L₁.comp (jetSndL I p)
  let F₀ : StrongDual ℝ M := Φ.comp M.subtypeL
  have hL₀_eq : ∀ u : Lp ℝ p μ, L₀ u = ∫ x in I, f₀ x * u x := fun u =>
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral f₀ u
  have hL₁_eq : ∀ g : Lp ℝ p μ, L₁ g = ∫ x in I, f₁ x * g x := fun g =>
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral f₁ g
  have hF₀ : ∀ v : M,
      F₀ v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
        ∫ x in I, f₁ x * (v : IntervalJet I p).snd x := by
    intro v
    change L₀ (v : IntervalJet I p).fst + L₁ (v : IntervalJet I p).snd = _
    rw [hL₀_eq, hL₁_eq]
  have hbound : ∀ F : StrongDual ℝ M,
      (∀ v : M,
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) →
      ‖F‖ ≤ max ‖f₀‖ ‖f₁‖ := by
    intro F hF
    refine F.opNorm_le_bound (le_max_of_le_left (norm_nonneg f₀)) fun v => ?_
    rw [hF v]
    have h0 : ‖∫ x in I, f₀ x * (v : IntervalJet I p).fst x‖ ≤
        ‖f₀‖ * ‖(v : IntervalJet I p).fst‖ := by
      rw [← hL₀_eq (v : IntervalJet I p).fst]
      exact (L₀.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (AnalysisBase.Lp.norm_lpPairing_le f₀) (norm_nonneg _))
    have h1 : ‖∫ x in I, f₁ x * (v : IntervalJet I p).snd x‖ ≤
        ‖f₁‖ * ‖(v : IntervalJet I p).snd‖ := by
      rw [← hL₁_eq (v : IntervalJet I p).snd]
      exact (L₁.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (AnalysisBase.Lp.norm_lpPairing_le f₁) (norm_nonneg _))
    have hv_norm : ‖(v : IntervalJet I p).fst‖ + ‖(v : IntervalJet I p).snd‖ = ‖v‖ := by
      rw [← WithLp.prod_norm_eq_of_L1]
      rfl
    calc
      ‖(∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x‖
          ≤ ‖∫ x in I, f₀ x * (v : IntervalJet I p).fst x‖ +
              ‖∫ x in I, f₁ x * (v : IntervalJet I p).snd x‖ := norm_add_le _ _
      _ ≤ ‖f₀‖ * ‖(v : IntervalJet I p).fst‖ + ‖f₁‖ * ‖(v : IntervalJet I p).snd‖ :=
        add_le_add h0 h1
      _ ≤ max ‖f₀‖ ‖f₁‖ * ‖(v : IntervalJet I p).fst‖ +
            max ‖f₀‖ ‖f₁‖ * ‖(v : IntervalJet I p).snd‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = max ‖f₀‖ ‖f₁‖ * ‖v‖ := by rw [← mul_add, hv_norm]
  refine ⟨⟨F₀, hF₀, fun G hG => ?_⟩, hbound⟩
  ext v
  exact (hG v).trans (hF₀ v).symm

/-! ### Proposition 8.14: Dual of `W_0^{1,p}(I)` and bounded-interval specialization -/

/-- **Proposition 8.14 (Brezis, pp. 219–220)**: for every open set `I ⊆ ℝ` (in particular, any
open interval, bounded or unbounded), `1 ≤ p < ∞`, and every continuous linear functional
`F ∈ W^{-1,p'}(I) = (W_0^{1,p}(I))^*`, there exist `f₀, f₁ ∈ L^{p'}(I)` representing `F` as
`v ↦ ∫_I f₀ v + ∫_I f₁ v'` with `‖F‖ = max ‖f₀‖ ‖f₁‖`. -/
theorem intervalSobolevZero_strongDual_representation {I : Opens ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (F : StrongDual ℝ (intervalSobolevZero I p)) :
    ∃ f₀ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (I : Set ℝ)),
      (∀ v : intervalSobolevZero I p,
        Integrable (fun x => f₀ x * (v : IntervalJet I p).fst x) (volume.restrict (I : Set ℝ)) ∧
        Integrable (fun x => f₁ x * (v : IntervalJet I p).snd x) (volume.restrict (I : Set ℝ)) ∧
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) ∧
      ‖F‖ = max ‖f₀‖ ‖f₁‖ := by
  exact submodule_intervalJet_strongDual_representation hp_top (intervalSobolevZero I p) F

/-- Converse direction to **Proposition 8.14 (Brezis, p. 219)**: for any open set `I ⊆ ℝ` and
`1 ≤ p ≤ ∞`, any pair `f₀, f₁ ∈ L^{p'}(I)` defines a unique continuous linear functional on
`W_0^{1,p}(I)` via `v ↦ ∫_I f₀ v + ∫_I f₁ v'`, satisfying `‖F‖ ≤ max ‖f₀‖ ‖f₁‖`. -/
theorem existsUnique_intervalSobolevZero_functional {I : Opens ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f₀ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (I : Set ℝ))) :
    (∃! F : StrongDual ℝ (intervalSobolevZero I p),
      ∀ v : intervalSobolevZero I p,
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) ∧
    ∀ F : StrongDual ℝ (intervalSobolevZero I p),
      (∀ v : intervalSobolevZero I p,
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) →
      ‖F‖ ≤ max ‖f₀‖ ‖f₁‖ := by
  exact existsUnique_submodule_intervalJet_functional (intervalSobolevZero I p) f₀ f₁

/-- **Proposition 8.14, bounded-interval case (Brezis, p. 220)**: on a bounded open interval
`I = (a, b)` (`a < b`) and for `1 ≤ p < ∞`, one can take `f₀ = 0` in Proposition 8.14; that is,
every `F ∈ (W_0^{1,p}(a, b))^*` is represented as `v ↦ ∫_a^b f₁ v'` for some `f₁ ∈ L^{p'}(a, b)`,
and `‖f₁‖` is the operator norm of `F` with respect to the equivalent gradient norm
`‖v'‖_{L^p(a, b)}` (stated via `IsLeast`). -/
theorem intervalSobolevZero_strongDual_representation_bounded {a b : ℝ} (hab : a < b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (F : StrongDual ℝ (intervalSobolevZero ⟨Set.Ioo a b, isOpen_Ioo⟩ p)) :
    ∃ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (Set.Ioo a b)),
      (∀ v : intervalSobolevZero ⟨Set.Ioo a b, isOpen_Ioo⟩ p,
        Integrable (fun x => f₁ x * (v : IntervalJet ⟨Set.Ioo a b, isOpen_Ioo⟩ p).snd x)
          (volume.restrict (Set.Ioo a b)) ∧
        F v = ∫ x in Set.Ioo a b, f₁ x * (v : IntervalJet ⟨Set.Ioo a b, isOpen_Ioo⟩ p).snd x) ∧
      IsLeast {M : ℝ | 0 ≤ M ∧ ∀ v : intervalSobolevZero ⟨Set.Ioo a b, isOpen_Ioo⟩ p,
        |F v| ≤ M * ‖(v : IntervalJet ⟨Set.Ioo a b, isOpen_Ioo⟩ p).snd‖} ‖f₁‖ := by
  let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  let μ := volume.restrict (I : Set ℝ)
  let q := ENNReal.conjExponent p
  have hp1 : 1 ≤ p := Fact.out
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have : ENNReal.HolderConjugate q p := ENNReal.HolderConjugate.symm
  obtain ⟨C, hC_pos, hpoinc⟩ := interval_sobolev_poincare (sub_pos.mpr hab)
  have hv_poinc : ∀ v : intervalSobolevZero I p,
      ‖v‖ ≤ C * ‖(v : IntervalJet I p).snd‖ := by
    intro v
    obtain ⟨hv_graph, u_tilde, hu_cont, hu_ae, hua, hub⟩ :=
      (mem_intervalSobolevZero_Ioo_iff hab hp_top v.1).mp v.2
    have hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ (I : Set ℝ) →
        ∫ x in a..b, (v : IntervalJet I p).fst x * deriv φ x =
          -∫ x in a..b, (v : IntervalJet I p).snd x * φ x := by
      intro φ hφ hsupp hsub
      simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      exact hv_graph φ hφ hsupp hsub
    have h_est := (hpoinc rfl hp1 hp_top (Lp.memLp (v : IntervalJet I p).fst)
      (Lp.memLp (v : IntervalJet I p).snd) hweak hu_cont hu_ae hua hub).2
    change ‖(v : IntervalJet I p)‖ ≤ _
    rw [WithLp.prod_norm_eq_of_L1, Lp.norm_def, Lp.norm_def]
    exact h_est
  let D : intervalSobolevZero I p →ₗ[ℝ] Lp ℝ p μ :=
    ((jetSndL I p).comp (intervalSobolevZero I p).subtypeL).toLinearMap
  have hD_apply : ∀ v : intervalSobolevZero I p, D v = (v : IntervalJet I p).snd :=
    fun _ => rfl
  have hD_inj : Function.Injective D := by
    intro v₁ v₂ h
    have hsub : D (v₁ - v₂) = 0 := by rw [map_sub, h, sub_self]
    have hnorm : ‖v₁ - v₂‖ ≤ 0 := by
      calc
        ‖v₁ - v₂‖ ≤ C * ‖(↑(v₁ - v₂) : IntervalJet I p).snd‖ := hv_poinc (v₁ - v₂)
        _ = C * ‖D (v₁ - v₂)‖ := rfl
        _ = 0 := by rw [hsub, norm_zero, mul_zero]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  let G : Submodule ℝ (Lp ℝ p μ) := LinearMap.range D
  let e : intervalSobolevZero I p ≃ₗ[ℝ] G := LinearEquiv.ofInjective D hD_inj
  have he_coe : ∀ v : intervalSobolevZero I p, (e v : Lp ℝ p μ) = D v := fun _ => rfl
  let L₀ : G →ₗ[ℝ] ℝ := F.toLinearMap.comp e.symm.toLinearMap
  have hL₀_bound : ∀ y : G, ‖L₀ y‖ ≤ (‖F‖ * C) * ‖y‖ := by
    intro y
    let v := e.symm y
    have hy : y = e v := (e.apply_symm_apply y).symm
    have hL₀_eq : L₀ y = F v := rfl
    have hy_norm : ‖y‖ = ‖(v : IntervalJet I p).snd‖ := by
      change ‖(y : Lp ℝ p μ)‖ = _
      rw [hy, he_coe, hD_apply]
    rw [hL₀_eq, hy_norm]
    calc
      ‖F v‖ ≤ ‖F‖ * ‖v‖ := F.le_opNorm v
      _ ≤ ‖F‖ * (C * ‖(v : IntervalJet I p).snd‖) :=
        mul_le_mul_of_nonneg_left (hv_poinc v) (norm_nonneg F)
      _ = (‖F‖ * C) * ‖(v : IntervalJet I p).snd‖ := (mul_assoc _ _ _).symm
  let L : StrongDual ℝ G := L₀.mkContinuous (‖F‖ * C) hL₀_bound
  have hL_apply : ∀ v : intervalSobolevZero I p, L (e v) = F v := by
    intro v
    change F (e.symm (e v)) = F v
    rw [e.symm_apply_apply]
  obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq G L
  obtain ⟨f₁, hf₁_norm, hf₁_rep, _⟩ :=
    AnalysisBase.Lp.exists_representer_of_sigmaFinite (μ := μ) (q := q) hp_top Φ
  have hF_eq : ∀ v : intervalSobolevZero I p,
      F v = ∫ x in (I : Set ℝ), f₁ x * (v : IntervalJet I p).snd x := by
    intro v
    rw [← hL_apply v, ← hΦ_ext (e v), he_coe, hD_apply, hf₁_rep]
  refine ⟨f₁, fun v => ⟨(Lp.memLp f₁).integrable_mul (Lp.memLp (v : IntervalJet I p).snd),
    hF_eq v⟩, ?_⟩
  refine ⟨⟨norm_nonneg f₁, fun v => ?_⟩, fun M ⟨hM_nonneg, hM⟩ => ?_⟩
  · rw [← Real.norm_eq_abs, ← hL_apply v, hf₁_norm, hΦ_norm]
    exact L.le_opNorm (e v)
  · rw [hf₁_norm, hΦ_norm]
    refine L.opNorm_le_bound hM_nonneg fun y => ?_
    let v := e.symm y
    have hy : y = e v := (e.apply_symm_apply y).symm
    rw [hy, hL_apply v, Real.norm_eq_abs]
    exact hM v

/-! ### Remark 21: Dual of `W^{1,p}(I)` -/

/-- **Section 8.3, Remark 21 (Brezis, p. 220)**: for every open set `I ⊆ ℝ` (in particular, any
open interval, bounded or unbounded), `1 ≤ p < ∞`, and every continuous linear functional
`F ∈ (W^{1,p}(I))^*`, there exist `f₀, f₁ ∈ L^{p'}(I)` representing `F` as
`v ↦ ∫_I f₀ v + ∫_I f₁ v'` with `‖F‖ = max ‖f₀‖ ‖f₁‖`. -/
theorem intervalSobolevGraph_strongDual_representation {I : Opens ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (F : StrongDual ℝ (intervalSobolevGraph I p)) :
    ∃ f₀ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (I : Set ℝ)),
      (∀ v : intervalSobolevGraph I p,
        Integrable (fun x => f₀ x * (v : IntervalJet I p).fst x) (volume.restrict (I : Set ℝ)) ∧
        Integrable (fun x => f₁ x * (v : IntervalJet I p).snd x) (volume.restrict (I : Set ℝ)) ∧
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) ∧
      ‖F‖ = max ‖f₀‖ ‖f₁‖ := by
  exact submodule_intervalJet_strongDual_representation hp_top (intervalSobolevGraph I p) F

/-- Converse direction to **Section 8.3, Remark 21 (Brezis, p. 220)**: for any open set `I ⊆ ℝ`
and `1 ≤ p ≤ ∞`, any pair `f₀, f₁ ∈ L^{p'}(I)` defines a unique continuous linear functional on
`W^{1,p}(I)` via `v ↦ ∫_I f₀ v + ∫_I f₁ v'`, satisfying `‖F‖ ≤ max ‖f₀‖ ‖f₁‖`. -/
theorem existsUnique_intervalSobolevGraph_functional {I : Opens ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f₀ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict (I : Set ℝ))) :
    (∃! F : StrongDual ℝ (intervalSobolevGraph I p),
      ∀ v : intervalSobolevGraph I p,
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) ∧
    ∀ F : StrongDual ℝ (intervalSobolevGraph I p),
      (∀ v : intervalSobolevGraph I p,
        F v = (∫ x in I, f₀ x * (v : IntervalJet I p).fst x) +
          ∫ x in I, f₁ x * (v : IntervalJet I p).snd x) →
      ‖F‖ ≤ max ‖f₀‖ ‖f₁‖ := by
  exact existsUnique_submodule_intervalJet_functional (intervalSobolevGraph I p) f₀ f₁

end AnalysisBase.Sobolev
