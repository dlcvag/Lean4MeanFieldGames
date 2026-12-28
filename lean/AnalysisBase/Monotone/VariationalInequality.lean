/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

/-!
# Variational inequalities for monotone operators

This module proves existence and Minty-type upgrade results for variational inequalities associated
with monotone operators on real normed spaces:

* `AnalysisBase.Monotone.exists_weak_vi_convexHull`: the Debrunner–Flor weak variational inequality
  on the convex hull of a nonempty finite set, proved via Sion's minimax theorem and compactness.
* `AnalysisBase.Monotone.exists_weak_vi`: existence of a weak variational inequality solution in
  `closure K` for a monotone, coercive operator on a convex subset `K` of a reflexive normed space.
* `AnalysisBase.Monotone.strong_vi_of_weak_vi`: Minty's lemma upgrading a weak variational
  inequality solution in `K` to a strong solution when the operator is hemicontinuous on `K`.
* `AnalysisBase.Monotone.exists_strong_vi`: the Browder–Minty existence theorem for strong
  variational inequalities on a closed convex subset `K` of a reflexive normed space.

Source: `StationaryMFG/Monotone/{AbstractWeak,Coercive,CoerciveBound,FiniteConvexHullWeakVI,
FiniteVI,HemicontUpgrade,Hemicontinuous,Operator,WeakTopology}.lean` (Diogo Gomes, Apache 2.0). This
file is modified from it (refactored onto Mathlib). Source commit: `StationaryMFG` commit `5fda4fb`
(2026-06-04) for `Coercive`, `Hemicontinuous` and `Operator`, and `e191c98` (2026-05-10) for the
other six. See `NOTICE.md`.
-/

open Filter NormedSpace Set
open scoped BigOperators Topology

namespace AnalysisBase.Monotone

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Finite-dimensional polytope variational inequality via Sion's minimax theorem -/

private def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  { f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 }

private lemma convex_simplex (ι : Type*) [Fintype ι] : Convex ℝ (simplex ι) := by
  refine fun f hf g hg a b ha hb hab => ⟨fun i => add_nonneg (mul_nonneg ha (hf.1 i))
    (mul_nonneg hb (hg.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hf.2, hg.2, mul_one, hab]

private lemma single_mem_simplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Pi.single i (1 : ℝ) ∈ simplex ι :=
  ⟨le_update_iff.2 ⟨zero_le_one, fun _ _ => le_rfl⟩, by simp⟩

private lemma isCompact_simplex (ι : Type*) [Fintype ι] : IsCompact (simplex ι) := by
  have hsub : simplex ι ⊆ Set.pi univ fun _ => Icc (0 : ℝ) 1 := fun f hf i _ =>
    ⟨hf.1 i, hf.2 ▸ Finset.single_le_sum (fun j _ => hf.1 j) (Finset.mem_univ i)⟩
  have hcl : IsClosed (simplex ι) := by
    have heq : simplex ι = (⋂ i, { f : ι → ℝ | 0 ≤ f i }) ∩ { f : ι → ℝ | ∑ i, f i = 1 } := by
      ext f
      simp [simplex]
    rw [heq]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
    exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hcl hsub

private def samplePayoff {ι : Type*} [Fintype ι]
    (p : ι → X) (A : X → StrongDual ℝ X) (lam : ι → ℝ) (u : X) : ℝ :=
  ∑ i, lam i * (A (p i)) (p i - u)

private lemma samplePayoff_left_affine {ι : Type*} [Fintype ι]
    (p : ι → X) (A : X → StrongDual ℝ X) (u : X) (lam μ : ι → ℝ) (a b : ℝ) :
    samplePayoff p A (a • lam + b • μ) u =
      a • samplePayoff p A lam u + b • samplePayoff p A μ u := by
  simp only [samplePayoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma samplePayoff_eq_const_sub {ι : Type*} [Fintype ι]
    (p : ι → X) (A : X → StrongDual ℝ X) (lam : ι → ℝ) (u : X) :
    samplePayoff p A lam u =
      (∑ i, lam i * (A (p i)) (p i)) - (∑ i, lam i * (A (p i)) u) := by
  simp only [samplePayoff, map_sub, mul_sub, Finset.sum_sub_distrib]

private lemma continuous_samplePayoff_left {ι : Type*} [Fintype ι]
    (p : ι → X) (A : X → StrongDual ℝ X) (u : X) :
    Continuous (fun lam : ι → ℝ => samplePayoff p A lam u) := by
  unfold samplePayoff
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_apply i).mul continuous_const

private lemma continuous_samplePayoff_right {ι : Type*} [Fintype ι]
    (p : ι → X) (A : X → StrongDual ℝ X) (lam : ι → ℝ) :
    Continuous (fun u : X => samplePayoff p A lam u) := by
  unfold samplePayoff
  refine continuous_finsetSum _ fun i _ => ?_
  exact continuous_const.mul ((A (p i)).continuous.comp (continuous_const.sub continuous_id))

private lemma convexOn_samplePayoff_left {ι : Type*} [Fintype ι]
    (p : ι → X) (A : X → StrongDual ℝ X) (u : X) :
    ConvexOn ℝ (simplex ι) (fun lam => samplePayoff p A lam u) := by
  refine ⟨convex_simplex ι, fun lam _ μ _ a b _ _ _ => ?_⟩
  change samplePayoff p A (a • lam + b • μ) u ≤
    a • samplePayoff p A lam u + b • samplePayoff p A μ u
  rw [samplePayoff_left_affine]

private lemma samplePayoff_right_affine {ι : Type*} [Fintype ι]
    (p : ι → X) (A : X → StrongDual ℝ X) (lam : ι → ℝ) (u v : X)
    {a b : ℝ} (hab : a + b = 1) :
    samplePayoff p A lam (a • u + b • v) =
      a • samplePayoff p A lam u + b • samplePayoff p A lam v := by
  rw [samplePayoff_eq_const_sub, samplePayoff_eq_const_sub p A lam u,
    samplePayoff_eq_const_sub p A lam v]
  set c : ℝ := ∑ i, lam i * (A (p i)) (p i)
  have hL : (∑ i, lam i * (A (p i)) (a • u + b • v)) =
      a * (∑ i, lam i * (A (p i)) u) + b * (∑ i, lam i * (A (p i)) v) := by
    have hterm : ∀ i, lam i * (A (p i)) (a • u + b • v) =
        a * (lam i * (A (p i)) u) + b * (lam i * (A (p i)) v) := by
      intro i
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hL]
  have habc : a * c + b * c = c := by
    calc a * c + b * c = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  linarith

private lemma concaveOn_samplePayoff_right {ι : Type*} [Fintype ι]
    {C : Set X} (hC : Convex ℝ C) (p : ι → X) (A : X → StrongDual ℝ X) (lam : ι → ℝ) :
    ConcaveOn ℝ C (fun u => samplePayoff p A lam u) := by
  refine ⟨hC, fun u _ v _ a b _ _ hab => ?_⟩
  change a • samplePayoff p A lam u + b • samplePayoff p A lam v ≤
    samplePayoff p A lam (a • u + b • v)
  rw [samplePayoff_right_affine p A lam u v hab]

private lemma samplePayoff_vertex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → X) (A : X → StrongDual ℝ X) (i : ι) (u : X) :
    samplePayoff p A (Pi.single i 1) u = (A (p i)) (p i - u) := by
  unfold samplePayoff
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma barycenter_mem_convex {ι : Type*} [Fintype ι]
    {p : ι → X} {C : Set X} (hp : ∀ i, p i ∈ C) (hC : Convex ℝ C)
    (lam : ι → ℝ) (hlam : lam ∈ simplex ι) :
    (∑ i, lam i • p i) ∈ C :=
  hC.sum_mem (fun i _ => hlam.1 i) hlam.2 (fun i _ => hp i)

private lemma samplePayoff_nonneg_at_barycenter {ι : Type*} [Fintype ι]
    {C : Set X} (hC : Convex ℝ C) (p : ι → X) (hp : ∀ i, p i ∈ C)
    (A : X → StrongDual ℝ X) (hA : IsMonotoneOperator C A)
    (lam : ι → ℝ) (hlam : lam ∈ simplex ι) :
    0 ≤ samplePayoff p A lam (∑ i, lam i • p i) := by
  set y := ∑ i, lam i • p i with hy
  have hy_mem : y ∈ C := barycenter_mem_convex hp hC lam hlam
  have hmono : ∀ i, (A y) (p i - y) ≤ (A (p i)) (p i - y) := by
    intro i
    have h := hA hy_mem (hp i)
    have hexp : (A y - A (p i)) (y - p i) = (A (p i)) (p i - y) - (A y) (p i - y) := by
      simp only [sub_apply, map_sub]
      ring
    linarith [hexp ▸ h]
  have hsum_le : ∑ i, lam i * (A y) (p i - y) ≤ ∑ i, lam i * (A (p i)) (p i - y) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmono i) (hlam.1 i)
  have hzero : ∑ i, lam i • (p i - y) = (0 : X) := by
    have hsplit : ∑ i, lam i • (p i - y) = (∑ i, lam i • p i) - (∑ i, lam i) • y := by
      simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [hsplit, ← hy, hlam.2, one_smul, sub_self]
  have hLHS : ∑ i, lam i * (A y) (p i - y) = 0 := by
    have hlin : (∑ i, lam i * (A y) (p i - y)) = (A y) (∑ i, lam i • (p i - y)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hlin, hzero, map_zero]
  exact hLHS ▸ hsum_le

private lemma exists_weak_vi_finset_of_compact
    {C : Set X} (hC_cvx : Convex ℝ C) (hC_cpt : IsCompact C) (hC_ne : C.Nonempty)
    {G : Finset C} (hG_ne : G.Nonempty)
    {A : X → StrongDual ℝ X} (hA : IsMonotoneOperator C A) :
    ∃ u₀ ∈ C, ∀ v ∈ G, 0 ≤ (A v.val) (v.val - u₀) := by
  classical
  let ι := {v // v ∈ G}
  have : Nonempty ι := by
    obtain ⟨v, hv⟩ := hG_ne
    exact ⟨⟨v, hv⟩⟩
  let p : ι → X := fun i => i.val.val
  have hp : ∀ i : ι, p i ∈ C := fun i => i.val.property
  set f : (ι → ℝ) → X → ℝ := samplePayoff p A
  set XS : Set (ι → ℝ) := simplex ι
  have ne_X : XS.Nonempty := ⟨Pi.single (Classical.arbitrary ι) 1, single_mem_simplex _⟩
  have cX : Convex ℝ XS := convex_simplex ι
  have kX : IsCompact XS := isCompact_simplex ι
  have hfy : ∀ u ∈ C, LowerSemicontinuousOn (fun lam : ι → ℝ => f lam u) XS :=
    fun u _ => (continuous_samplePayoff_left p A u).continuousOn.lowerSemicontinuousOn
  have hfy' : ∀ u ∈ C, QuasiconvexOn ℝ XS (fun lam : ι → ℝ => f lam u) :=
    fun u _ => (convexOn_samplePayoff_left p A u).quasiconvexOn
  have hfx : ∀ lam ∈ XS, UpperSemicontinuousOn (fun u : X => f lam u) C :=
    fun lam _ => (continuous_samplePayoff_right p A lam).continuousOn.upperSemicontinuousOn
  have hfx' : ∀ lam ∈ XS, QuasiconcaveOn ℝ C (fun u : X => f lam u) :=
    fun lam _ => (concaveOn_samplePayoff_right hC_cvx p A lam).quasiconcaveOn
  obtain ⟨lam₀, hlam₀, u₀, hu₀, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn (X := XS) (Y := C) (f := f)
      ne_X cX kX hfy hfy' hC_cvx hC_ne hC_cpt hfx hfx'
  refine ⟨u₀, hu₀, fun v hv => ?_⟩
  let i : ι := ⟨v, hv⟩
  set y_lam : X := ∑ j : ι, lam₀ j • p j
  have hy_lam_mem : y_lam ∈ C := barycenter_mem_convex hp hC_cvx lam₀ hlam₀
  have hLHS : 0 ≤ f lam₀ y_lam :=
    samplePayoff_nonneg_at_barycenter hC_cvx p hp A hA lam₀ hlam₀
  have hsad := hsaddle (Pi.single i 1) (single_mem_simplex i) y_lam hy_lam_mem
  have hcollapse : f (Pi.single i 1) u₀ = (A (p i)) (p i - u₀) :=
    samplePayoff_vertex p A i u₀
  linarith [hcollapse ▸ hsad]

end

/-- **Debrunner–Flor on a polytope.** A monotone operator on the convex hull of a finite nonempty
set has a solution of the weak variational inequality there. -/
theorem exists_weak_vi_convexHull {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Finset X} (hF : F.Nonempty) {A : X → StrongDual ℝ X}
    (hA : IsMonotoneOperator (convexHull ℝ (F : Set X)) A) :
    ∃ u ∈ convexHull ℝ (F : Set X), ∀ v ∈ convexHull ℝ (F : Set X), 0 ≤ A v (v - u) := by
  classical
  set C := convexHull ℝ (F : Set X)
  have hC_cvx : Convex ℝ C := convex_convexHull ℝ (F : Set X)
  have hC_cpt : IsCompact C := F.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨x₀, hx₀⟩ := hF
  have hx₀_C : x₀ ∈ C := subset_convexHull ℝ (F : Set X) hx₀
  have hC_ne : C.Nonempty := ⟨x₀, hx₀_C⟩
  let S : C → Set X := fun v => {u : X | 0 ≤ (A v.val) (v.val - u)}
  have hS_closed : ∀ v : C, IsClosed (S v) := fun v =>
    isClosed_le continuous_const ((A v.val).continuous.comp (continuous_const.sub continuous_id))
  have h_finset : ∀ G : Finset C, (C ∩ ⋂ v ∈ G, S v).Nonempty := by
    intro G
    let G' : Finset C := insert ⟨x₀, hx₀_C⟩ G
    have hG'_ne : G'.Nonempty := Finset.insert_nonempty _ _
    obtain ⟨u, hu_C, hu_G'⟩ := exists_weak_vi_finset_of_compact hC_cvx hC_cpt hC_ne hG'_ne hA
    refine ⟨u, hu_C, ?_⟩
    simp only [Set.mem_iInter]
    intro v hv
    exact hu_G' v (Finset.mem_insert_of_mem hv)
  obtain ⟨u, hu_C, hu_inter⟩ := hC_cpt.inter_iInter_nonempty S hS_closed h_finset
  refine ⟨u, hu_C, fun v hv => ?_⟩
  simp only [Set.mem_iInter] at hu_inter
  exact hu_inter ⟨v, hv⟩

/-! ### Weak compactness and coercivity helpers for reflexive spaces -/

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma inclusionInDoubleDualWeak_surjective_of_reflexive
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ X) := by
  intro Φ
  let Ψ : StrongDual ℝ (StrongDual ℝ X) := WeakDual.toStrongDual Φ
  obtain ⟨x, hx⟩ := hX Ψ
  refine ⟨x, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  have h1 : f x = Ψ f := by
    have := congr_arg (fun g : StrongDual ℝ (StrongDual ℝ X) => g f) hx
    simpa using this
  change f x = Φ f
  exact h1

private lemma isCompact_compactCoreW
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) (R : ℝ) (K : Set X) :
    IsCompact (closure ((toWeakSpace ℝ X) '' (Metric.closedBall (0 : X) R ∩ closure K))) := by
  have hbdd : Bornology.IsBounded (Metric.closedBall (0 : X) R ∩ closure K) :=
    Metric.isBounded_closedBall.subset Set.inter_subset_left
  refine NormedSpace.isCompact_closure_of_isBounded
    (𝕜 := ℝ) (X := X) ((toWeakSpace ℝ X) '' (Metric.closedBall (0 : X) R ∩ closure K)) ?_ ?_
  · rw [Set.preimage_image_eq _ (toWeakSpace ℝ X).injective]
    exact hbdd
  · rw [(inclusionInDoubleDualWeak_surjective_of_reflexive hX).range_eq]
    exact Set.subset_univ _

private lemma isClosed_viHalfspaceW' (Av : X →L[ℝ] ℝ) (v : X) :
    IsClosed ((toWeakSpace ℝ X) '' {u : X | 0 ≤ Av (v - u)}) := by
  have hset : (toWeakSpace ℝ X) '' {u : X | 0 ≤ Av (v - u)} =
      {u : WeakSpace ℝ X | 0 ≤ Av (v - (toWeakSpace ℝ X).symm u)} := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hu
      exact ⟨(toWeakSpace ℝ X).symm u, hu, by simp⟩
  rw [hset]
  have hAv_cont : Continuous fun u : WeakSpace ℝ X => Av ((toWeakSpace ℝ X).symm u) :=
    WeakBilin.eval_continuous (topDualPairing ℝ X).flip Av
  have hsub_cont : Continuous fun u : WeakSpace ℝ X => Av (v - (toWeakSpace ℝ X).symm u) := by
    have hdiff : Continuous fun u : WeakSpace ℝ X => Av v - Av ((toWeakSpace ℝ X).symm u) :=
      continuous_const.sub hAv_cont
    convert hdiff using 1
    funext u
    rw [map_sub]
  exact isClosed_le continuous_const hsub_cont

private lemma exists_radius_for_single_midpoint
    {K : Set X} {A : X → StrongDual ℝ X} {v₀ : X}
    (hv₀ : Tendsto (fun v : X => (A v - A v₀) (v - v₀) / ‖v‖)
      (Bornology.cobounded X ⊓ 𝓟 K) atTop) :
    ∃ R : ℝ, ∀ u ∈ K,
      ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀ ∈ K) →
      (0 ≤ A ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀)
            (((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀) - u)) →
      ‖u‖ ≤ R := by
  have hev : ∀ᶠ v in Bornology.cobounded X ⊓ 𝓟 K,
      ‖A v₀‖ + 1 ≤ (A v - A v₀) (v - v₀) / ‖v‖ :=
    hv₀.eventually_ge_atTop (‖A v₀‖ + 1)
  rw [eventually_inf_principal, Filter.hasBasis_cobounded_norm.eventually_iff] at hev
  obtain ⟨R₀, -, hR₀⟩ := hev
  set M : ℝ := max (max R₀ (‖A v₀‖ * ‖v₀‖)) 0
  refine ⟨2 * M + ‖v₀‖, ?_⟩
  intro u _ hm_K hVIm
  set m : X := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀
  have hid : m - u = -(m - v₀) := by
    change ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀) - u =
      -(((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀) - v₀)
    module
  have hid_u : u = (2 : ℝ) • m - v₀ := by
    change u = (2 : ℝ) • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀) - v₀
    module
  have hAm_le : A m (m - v₀) ≤ 0 := by
    have hAm_eq : A m (m - u) = -A m (m - v₀) := by rw [hid, map_neg]
    linarith
  have hpair : (A m - A v₀) (m - v₀) ≤ ‖A v₀‖ * ‖m - v₀‖ := by
    have hsplit : (A m - A v₀) (m - v₀) = A m (m - v₀) - A v₀ (m - v₀) := by simp
    have hop : |A v₀ (m - v₀)| ≤ ‖A v₀‖ * ‖m - v₀‖ := by
      simpa [Real.norm_eq_abs] using (A v₀).le_opNorm (m - v₀)
    linarith [(abs_le.mp hop).1]
  have hM_R₀ : R₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_prod : ‖A v₀‖ * ‖v₀‖ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm_norm_le_M : ‖m‖ ≤ M := by
    by_cases hcase : R₀ ≤ ‖m‖
    · have hquot := hR₀ hcase hm_K
      have hmnn : 0 ≤ ‖m‖ := norm_nonneg _
      have hlhs : (‖A v₀‖ + 1) * ‖m‖ ≤ (A m - A v₀) (m - v₀) := by
        rcases lt_or_ge 0 ‖m‖ with hpos | hzero
        · rwa [le_div_iff₀ hpos] at hquot
        · have hmz : ‖m‖ = 0 := le_antisymm hzero hmnn
          rw [hmz, div_zero] at hquot
          linarith [norm_nonneg (A v₀)]
      have hrhs : (A m - A v₀) (m - v₀) ≤ ‖A v₀‖ * (‖m‖ + ‖v₀‖) :=
        hpair.trans (mul_le_mul_of_nonneg_left (norm_sub_le m v₀) (norm_nonneg (A v₀)))
      have habs' : ‖m‖ ≤ ‖A v₀‖ * ‖v₀‖ := by linarith
      exact le_trans habs' hM_prod
    · exact le_trans (lt_of_not_ge hcase).le hM_R₀
  have hu_norm : ‖u‖ ≤ 2 * ‖m‖ + ‖v₀‖ := by
    rw [hid_u]
    calc ‖(2 : ℝ) • m - v₀‖
        ≤ ‖(2 : ℝ) • m‖ + ‖v₀‖ := norm_sub_le _ _
      _ = 2 * ‖m‖ + ‖v₀‖ := by rw [norm_smul]; simp
  linarith

end

/-- **Weak variational inequality.** On a reflexive space, a monotone coercive operator on a convex
set `K` has a solution of the weak variational inequality in the closure of `K`. -/
theorem exists_weak_vi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : Convex ℝ K) {A : X → StrongDual ℝ X}
    (hmono : IsMonotoneOperator K A) (hcoer : IsCoerciveOperator K A) :
    ∃ u ∈ closure K, ∀ v ∈ K, 0 ≤ A v (v - u) := by
  obtain ⟨v₀, hv₀_K, hv₀_tendsto⟩ := hcoer
  obtain ⟨R, hR⟩ := exists_radius_for_single_midpoint hv₀_tendsto
  set Rball : ℝ := max R ‖v₀‖
  have hRball_R : R ≤ Rball := le_max_left _ _
  set Tw : Set (WeakSpace ℝ X) :=
    closure ((toWeakSpace ℝ X) '' (Metric.closedBall (0 : X) Rball ∩ closure K))
  have hTw_compact : IsCompact Tw := isCompact_compactCoreW hX Rball K
  have hSw_closed : ∀ v : ↥K,
      IsClosed ((toWeakSpace ℝ X) '' {u : X | 0 ≤ A v.val (v.val - u)}) :=
    fun v => isClosed_viHalfspaceW' (A v.val) v.val
  have hFI : ∀ F : Finset (↥K),
      (Tw ∩ ⋂ i ∈ F, (toWeakSpace ℝ X) '' {u : X | 0 ≤ A i.val (i.val - u)}).Nonempty := by
    intro F
    classical
    let G : Finset X := insert v₀ (F.image Subtype.val)
    have hG_ne : G.Nonempty := ⟨v₀, Finset.mem_insert_self _ _⟩
    have hG_subset_K : (G : Set X) ⊆ K := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact hv₀_K
      · obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hxF
        exact hy
    have hHull_subset_K : convexHull ℝ (G : Set X) ⊆ K := convexHull_min hG_subset_K hK
    have hA_mono_hull : IsMonotoneOperator (convexHull ℝ (G : Set X)) A :=
      fun _ hv₁ _ hv₂ => hmono (hHull_subset_K hv₁) (hHull_subset_K hv₂)
    obtain ⟨u, hu_mem, hu_VI⟩ := exists_weak_vi_convexHull hG_ne hA_mono_hull
    have hHull_cvx : Convex ℝ (convexHull ℝ (G : Set X)) := convex_convexHull ℝ (G : Set X)
    have hv₀_hull : v₀ ∈ convexHull ℝ (G : Set X) :=
      subset_convexHull ℝ (G : Set X) (Finset.mem_insert_self _ _)
    have hu_K : u ∈ K := hHull_subset_K hu_mem
    set m : X := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀
    have hm_hull : m ∈ convexHull ℝ (G : Set X) :=
      hHull_cvx hu_mem hv₀_hull (by norm_num) (by norm_num) (by norm_num)
    have hm_K : m ∈ K := hHull_subset_K hm_hull
    have hu_norm_Rball : ‖u‖ ≤ Rball := (hR u hu_K hm_K (hu_VI m hm_hull)).trans hRball_R
    have hu_B : u ∈ Metric.closedBall (0 : X) Rball ∩ closure K :=
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu_norm_Rball, subset_closure hu_K⟩
    refine ⟨(toWeakSpace ℝ X) u, subset_closure ⟨u, hu_B, rfl⟩, ?_⟩
    simp only [mem_iInter]
    intro i hi
    refine ⟨u, hu_VI i.val (subset_convexHull ℝ (G : Set X) ?_), rfl⟩
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  obtain ⟨x, hxTw, hxInter⟩ := hTw_compact.inter_iInter_nonempty
    (fun v : ↥K => (toWeakSpace ℝ X) '' {u : X | 0 ≤ A v.val (v.val - u)}) hSw_closed hFI
  refine ⟨(toWeakSpace ℝ X).symm x, ?_, ?_⟩
  · have hB_conv : Convex ℝ (Metric.closedBall (0 : X) Rball ∩ closure K) :=
      (convex_closedBall (0 : X) Rball).inter hK.closure
    have hB_closed : IsClosed (Metric.closedBall (0 : X) Rball ∩ closure K) :=
      Metric.isClosed_closedBall.inter isClosed_closure
    have hMazur := hB_conv.toWeakSpace_closure ℝ
    rw [hB_closed.closure_eq] at hMazur
    have hxB : x ∈ (toWeakSpace ℝ X) '' (Metric.closedBall (0 : X) Rball ∩ closure K) :=
      hMazur ▸ hxTw
    obtain ⟨u₀, hu₀B, rfl⟩ := hxB
    simpa using hu₀B.2
  · intro v hv
    simp only [mem_iInter] at hxInter
    obtain ⟨u₁, hu₁_VI, rfl⟩ := hxInter ⟨v, hv⟩
    simpa using hu₁_VI

/-! ### Minty's lemma and strong variational inequality -/

/-- **Minty's lemma.** For a hemicontinuous operator on a convex set, a solution in the set of the
weak variational inequality also solves the strong one. -/
theorem strong_vi_of_weak_vi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK : Convex ℝ K) {A : X → StrongDual ℝ X}
    (hA : IsHemicontinuousOperator K A) {u : X} (hu : u ∈ K)
    (hweak : ∀ v ∈ K, 0 ≤ A v (v - u)) :
    ∀ v ∈ K, 0 ≤ A u (v - u) := by
  intro v hv
  set seg : ℝ → X := fun t => (1 - t) • u + t • v with hseg_def
  have hseg_mem : ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → seg t ∈ K := by
    intro t ht
    have hrewrite : seg t = u + t • (v - u) := by
      simp only [hseg_def]
      match_scalars <;> ring
    rw [hrewrite]
    exact hK.add_smul_sub_mem hu hv ht
  set g : ℝ → ℝ := fun t => A (seg t) (v - u) with hg_def
  have hg_pos : ∀ ⦃t : ℝ⦄, t ∈ Ioc (0 : ℝ) 1 → 0 ≤ g t := by
    intro t ⟨ht_pos, ht_le⟩
    have hwk : 0 ≤ A (seg t) (seg t - u) := hweak (seg t) (hseg_mem ⟨ht_pos.le, ht_le⟩)
    have hsub : seg t - u = t • (v - u) := by
      simp only [hseg_def]
      match_scalars <;> ring
    rw [hsub, ContinuousLinearMap.map_smul, smul_eq_mul] at hwk
    exact (mul_nonneg_iff_of_pos_left ht_pos).1 hwk
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := hA hu hv (v - u)
  have hcwa : ContinuousWithinAt g (Ioc (0 : ℝ) 1) 0 :=
    (hg_cont 0 ⟨le_rfl, zero_le_one⟩).mono Ioc_subset_Icc_self
  have hNeBot : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioc_neBot zero_lt_one
  have hge : 0 ≤ g 0 :=
    ge_of_tendsto hcwa (eventually_of_mem self_mem_nhdsWithin fun t ht => hg_pos ht)
  simpa [hg_def, hseg_def] using hge

/-- **Strong variational inequality.** On a reflexive space, a monotone, coercive, hemicontinuous
operator on a closed convex set `K` has a solution of the strong variational inequality in `K`. -/
theorem exists_strong_vi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K) {A : X → StrongDual ℝ X}
    (hmono : IsMonotoneOperator K A) (hcoer : IsCoerciveOperator K A)
    (hhemi : IsHemicontinuousOperator K A) :
    ∃ u ∈ K, ∀ v ∈ K, 0 ≤ A u (v - u) := by
  obtain ⟨u, hu_cl, hweak⟩ := exists_weak_vi hX hK hmono hcoer
  have hu : u ∈ K := by rwa [hK_closed.closure_eq] at hu_cl
  exact ⟨u, hu, strong_vi_of_weak_vi hK hhemi hu hweak⟩

end AnalysisBase.Monotone
