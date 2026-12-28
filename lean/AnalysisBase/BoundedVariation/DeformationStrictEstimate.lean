/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationStrictAssembly
import AnalysisBase.BoundedVariation.DeformationC1Field

/-!
# The tensor pairing identity for the mollified partition

The pairing of the assembly `Σᵢ ζᵢ (ηᵢ ⋆ u)` of a vector field with a symmetric tensor test field
`Φ` equals the pairing of `u` with the symmetric tensor field `Σᵢ ηᵢ ⋆ (ζᵢ Φ)`, up to the cutoff
errors `Σₐᵦ ((ηᵢ ⋆ u) - u)ₐ ∂ᵦζᵢ Φₐᵦ`. This is `finite_pairing` applied to every component, with
the vector mollification taken componentwise.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Convolution ContDiff

namespace AnalysisBase.BoundedVariation.DeformationStrict

variable {d : ℕ}

theorem finsum_smul_apply {N : ℕ} {ζ : ℕ → E d → ℝ} {w : ℕ → E d → E d} {x : E d} (a : Fin d)
    (h : ∀ i, N ≤ i → ζ i x = 0) :
    (∑ᶠ i, ζ i x • w i x) a = ∑ᶠ i, ζ i x * w i x a := by
  classical
  have hs : Function.support (fun i => ζ i x • w i x) ⊆ ↑(Finset.range N) := by
    intro i hi
    by_contra hn
    have hiN : N ≤ i := Nat.le_of_not_gt (by simpa using hn)
    exact hi (by simp [h i hiN])
  have hs' : Function.support (fun i => ζ i x * w i x a) ⊆ ↑(Finset.range N) := by
    intro i hi
    by_contra hn
    have hiN : N ≤ i := Nat.le_of_not_gt (by simpa using hn)
    exact hi (by simp [h i hiN])
  rw [finsum_eq_sum_of_support_subset _ hs, finsum_eq_sum_of_support_subset _ hs']
  simp [WithLp.ofLp_sum, Finset.sum_apply]

/-- **The tensor pairing identity.** -/
theorem pairing_identity {Ω : Set (E d)} {u₀ : E d → E d} (hu₀ : Integrable u₀ volume) {N : ℕ}
    {ζ : ℕ → E d → ℝ} (hζ : ∀ i, ContDiff ℝ 1 (ζ i)) (hζc : ∀ i, HasCompactSupport (ζ i))
    (η : ℕ → ContDiffBump (0 : E d)) (Φ : SymUnitTensorField d Ω)
    (hN : ∀ᶠ y in 𝓝ˢ (⋃ a, ⋃ b, tsupport (Φ.val a b)),
      (∀ i, N ≤ i → ζ i y = 0) ∧ (∑ i ∈ Finset.range N, ζ i y) = 1)
    (hv : Integrable (fun x => ∑ᶠ i, ζ i x • ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      volume] u₀) x) (volume.restrict Ω)) :
    (∫ x in Ω, ∑ a, ∑ b, (∑ᶠ i, ζ i x • ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] u₀) x) a * coordDeriv (Φ.val a b) b x) =
      (∑ a, ∑ b, ∫ x, u₀ x a * coordDeriv (fun y => ∑ i ∈ Finset.range N,
        ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun z => ζ i z * Φ.val a b z)) y) b x) -
      ∑ i ∈ Finset.range N, ∑ a, ∑ b, ∫ x,
        ((((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₀) x) a - u₀ x a) *
          (coordDeriv (ζ i) b x * Φ.val a b x) := by
  classical
  let w := fun i => (η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₀
  let v : E d → E d := fun x => ∑ᶠ i, ζ i x • w i x
  change (∫ x in Ω, ∑ a, ∑ b, v x a * coordDeriv (Φ.val a b) b x) = _
  rw [integral_pairing_eq_sum hv Φ]
  have hcomp (a b : Fin d) :
      (∫ x in Ω, v x a * coordDeriv (Φ.val a b) b x) =
        (∫ x, u₀ x a * coordDeriv (fun y => ∑ i ∈ Finset.range N,
          ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun z => ζ i z * Φ.val a b z)) y) b x) -
        ∑ i ∈ Finset.range N, ∫ x,
          ((w i x) a - u₀ x a) * (coordDeriv (ζ i) b x * Φ.val a b x) := by
    have hsub : tsupport (Φ.val a b) ⊆ ⋃ a, ⋃ b, tsupport (Φ.val a b) := fun x hx =>
      Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, hx⟩⟩
    have hN' := hN.filter_mono (nhdsSet_mono hsub)
    have hu_a : Integrable (fun y => u₀ y a) volume :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp hu₀
    have hfp := finite_pairing hu_a hζ hζc (Φ.contDiff_one a b) (Φ.compact a b) η b hN'
    have hL : (∫ x in Ω, v x a * coordDeriv (Φ.val a b) b x) =
        ∫ x, (∑ᶠ i, ζ i x * ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun y => u₀ y a) x) * coordDeriv (Φ.val a b) b x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ tsupport (Φ.val a b)
        · have hy := (eventually_nhdsSet_iff_forall.mp hN' x hx).self_of_nhds
          change (∑ᶠ i, ζ i x • w i x) a * _ = _
          rw [finsum_smul_apply a hy.1]
          exact congrArg (· * coordDeriv (Φ.val a b) b x)
            (finsum_congr fun i => by simp only [w]; rw [conv_apply hu₀])
        · simp [coordDeriv_eq_zero_of_notMem_tsupport hx b]
      · intro x hx
        simp [coordDeriv_eq_zero_of_notMem_tsupport (fun h => hx (Φ.inside a b h)) b]
    rw [hL, hfp]
    congr 1
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards with x
    rw [conv_apply hu₀]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hcomp a b).trans ?_
  simp_rw [Finset.sum_sub_distrib]
  congr 1
  exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

theorem coordDeriv_const_mul {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (b : Fin d) (x : E d) :
    coordDeriv (fun y => c * f y) b x = c * coordDeriv f b x := by
  unfold coordDeriv
  rw [fderiv_const_mul (hf.differentiable (by simp) x)]
  simp

/-- One smooth approximant with a prescribed `L¹` error and deformation excess. -/
theorem approximation_estimate {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : MemBD Ω u) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E d → E d, MemBD Ω v ∧ ContDiffOn ℝ ∞ v Ω ∧
      eLpNorm (v - u) 1 (volume.restrict Ω) ≤ ENNReal.ofReal ε ∧
      deformationVariation Ω v ≤
        ENNReal.ofReal ((1 + ε) * (deformationVariation Ω u).toReal + ε) := by
  classical
  let u₀ : E d → E d := Ω.indicator u
  have hu₀ : Integrable u₀ volume := (integrable_indicator_iff hΩ.measurableSet).mpr hu.1
  obtain ⟨ζ, hζ, hsum, hloc⟩ := SmoothVariationLemmas.smooth_open_partition hΩ
  have hζs (i : ℕ) := (hζ i).1
  have hζ1 (i : ℕ) : ContDiff ℝ 1 (ζ i) := (hζs i).of_le (by simp)
  have hζc (i : ℕ) := (hζ i).2.1
  have hζin (i : ℕ) := (hζ i).2.2.1
  have hζnn (i : ℕ) := (hζ i).2.2.2
  obtain ⟨η, q, M, hq, hqsum, hqsumE, hM, hηin, hηunif, hηerr⟩ :=
    partition_choice hΩ hu₀ hζ1 hζc hζin hε
  let w := fun i => (η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₀
  let v : E d → E d := fun x => ∑ᶠ i, ζ i x • w i x
  have hw (i : ℕ) : ContDiff ℝ ∞ (w i) :=
    (η i).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((η i).contDiff_normed (n := (⊤ : ℕ∞))) hu₀.locallyIntegrable
  have hwint (i : ℕ) : Integrable (w i) volume :=
    (η i).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hu₀
  have hvs : ContDiffOn ℝ ∞ v Ω := by
    apply smooth_sum hζs hw
    intro x hx
    obtain ⟨N, hN⟩ := hloc x hx
    exact ⟨N, hN.mono fun _ hy => hy.1⟩
  have hL1 := l1_bound hΩ hζs hw hζnn hsum hloc hu₀
    (fun i => (hηerr i).2) (by rw [hqsumE]; exact ENNReal.ofReal_lt_top)
  have hL1u : eLpNorm (v - u) 1 (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
    have heq : v - u =ᵐ[volume.restrict Ω] v - u₀ := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      simp [u₀, hx]
    rw [eLpNorm_congr_ae heq]
    exact hL1.2.trans_eq hqsumE
  have hqfinite (N : ℕ) : (∑ i ∈ Finset.range N, q i) ≤ ε := by
    simpa only [hqsum.tsum_eq] using
      hqsum.summable.sum_le_tsum (Finset.range N) (fun i _ => (hq i).le)
  have hvar : deformationVariation Ω v ≤
      ENNReal.ofReal ((1 + ε) * (deformationVariation Ω u).toReal + ε) := by
    refine iSup_le fun Φ => ?_
    have hKc : IsCompact (⋃ a, ⋃ b, tsupport (Φ.val a b)) :=
      isCompact_iUnion fun a => isCompact_iUnion fun b => (Φ.compact a b).isCompact
    have hKΩ : (⋃ a, ⋃ b, tsupport (Φ.val a b)) ⊆ Ω :=
      iUnion_subset fun a => iUnion_subset fun b => Φ.inside a b
    obtain ⟨N, hN⟩ := SmoothVariationLemmas.partition_compact_range hKc hKΩ hloc
    let Ψ : Fin d → Fin d → E d → ℝ := fun a b x => ∑ i ∈ Finset.range N,
      ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun z => ζ i z * Φ.val a b z)) x
    have hgc (a b : Fin d) (i : ℕ) : HasCompactSupport (fun z => ζ i z * Φ.val a b z) :=
      (hζc i).mul_right
    have hΨs (a b : Fin d) : ContDiff ℝ ∞ (Ψ a b) :=
      ContDiff.sum fun i _ => (hgc a b i).contDiff_convolution_right
        (ContinuousLinearMap.lsmul ℝ ℝ) (η i).integrable_normed.locallyIntegrable
        ((hζs i).mul (Φ.smooth a b))
    have hΨc (a b : Fin d) : HasCompactSupport (Ψ a b) := by
      have hFc (i : ℕ) : HasCompactSupport
          ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun z => ζ i z * Φ.val a b z)) :=
        (η i).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
          (hgc a b i)
      convert (HasCompactSupport.finset_sum (s := Finset.range N) fun i _ => hFc i) using 1
      ext x
      simp only [Finset.sum_apply, Ψ]
    have hΨin (a b : Fin d) : tsupport (Ψ a b) ⊆ Ω := by
      have h : ∀ n, tsupport (fun x => ∑ i ∈ Finset.range n,
          ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun z => ζ i z * Φ.val a b z)) x) ⊆ Ω := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          simp only [Finset.sum_range_succ]
          exact (tsupport_add _ _).trans (union_subset ih
            (hηin n _ (tsupport_mul_subset_left.trans (subset_refl _))))
      exact h N
    have hΨsym (a b : Fin d) : Ψ a b = Ψ b a := by
      simp only [Ψ, Φ.symm a b]
    have hΨb (x : E d) : ∑ a, ∑ b, Ψ a b x ^ 2 ≤ (1 + ε) ^ 2 := by
      refine (tensor_bound (fun i => (hζ1 i).continuous) hζc hζnn (hsum N)
        (fun a b => (Φ.contDiff_one a b).continuous) Φ.bound η hηunif x).trans ?_
      exact pow_le_pow_left₀ (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range N) =>
        (hq i).le]) (add_le_add le_rfl (hqfinite N)) 2
    let Ψ' : SymUnitTensorField d Ω :=
      ofBound (C := 1 + ε) (by linarith) Ψ hΨs hΨc hΨin hΨsym hΨb
    have hp := le_deformationVariation Ψ' u
    have hV : deformationVariation Ω u ≠ ⊤ := hu.2.ne
    have hp' : (∫ x in Ω, ∑ a, ∑ b, u x a * coordDeriv (Ψ'.val a b) b x) ≤
        (deformationVariation Ω u).toReal := (ENNReal.ofReal_le_iff_le_toReal hV).mp hp
    have hA : (∑ a, ∑ b, ∫ x, u₀ x a * coordDeriv (Ψ a b) b x) =
        (1 + ε) * ∫ x in Ω, ∑ a, ∑ b, u x a * coordDeriv (Ψ'.val a b) b x := by
      rw [integral_pairing_eq_sum hu.1 Ψ', Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 : (∫ x, u₀ x a * coordDeriv (Ψ a b) b x) =
          ∫ x in Ω, u x a * coordDeriv (Ψ a b) b x := by
        rw [← integral_indicator hΩ.measurableSet]
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ Ω <;> simp [u₀, hx]
      have h2 : (∫ x in Ω, u x a * coordDeriv (Ψ'.val a b) b x) =
          (1 + ε)⁻¹ * ∫ x in Ω, u x a * coordDeriv (Ψ a b) b x := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        change u x a * coordDeriv (fun y => (1 + ε)⁻¹ * Ψ a b y) b x = _
        rw [coordDeriv_const_mul ((hΨs a b).of_le (by simp)) _ b x]
        ring
      rw [h1, h2]
      field_simp
    have herr (i : ℕ) : ‖∑ a, ∑ b, ∫ x, ((w i x) a - u₀ x a) *
        (coordDeriv (ζ i) b x * Φ.val a b x)‖ ≤ q i :=
      cutoff_error (hζ1 i) ((hwint i).sub hu₀) (hM i).1 (hq i).le (hM i).2 Φ (hηerr i).1
    have hid := pairing_identity hu₀ hζ1 hζc η Φ hN hL1.1
    have herrsum : -(∑ i ∈ Finset.range N, ∑ a, ∑ b, ∫ x,
        ((w i x) a - u₀ x a) * (coordDeriv (ζ i) b x * Φ.val a b x)) ≤ ε := by
      rw [← Finset.sum_neg_distrib]
      exact (Finset.sum_le_sum fun i _ => (neg_le_abs _).trans (herr i)).trans (hqfinite N)
    apply ENNReal.ofReal_le_ofReal
    change (∫ x in Ω, ∑ a, ∑ b, v x a * coordDeriv (Φ.val a b) b x) ≤ _
    rw [hid]
    change (∑ a, ∑ b, ∫ x, u₀ x a * coordDeriv (Ψ a b) b x) -
      (∑ i ∈ Finset.range N, ∑ a, ∑ b, ∫ x, ((w i x) a - u₀ x a) *
        (coordDeriv (ζ i) b x * Φ.val a b x)) ≤ _
    rw [hA]
    have hmul := mul_le_mul_of_nonneg_left hp' (show 0 ≤ 1 + ε by linarith)
    linarith
  exact ⟨v, ⟨hL1.1, hvar.trans_lt ENNReal.ofReal_lt_top⟩, hvs, hL1u, hvar⟩

end AnalysisBase.BoundedVariation.DeformationStrict
