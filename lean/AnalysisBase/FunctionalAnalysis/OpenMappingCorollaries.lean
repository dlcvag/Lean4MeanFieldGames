/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Corollaries of the Uniform Boundedness Principle and Open Mapping Theorem

This file formalizes basic corollaries of the Banach-Steinhaus theorem (Uniform Boundedness
Principle) and the Banach Open Mapping theorem in real Banach spaces, following Chapter 2 of
Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011):

* `AnalysisBase.FunctionalAnalysis.exists_continuousLinearMap_of_tendsto_pointwise`:
  Corollary 2.3 (printed p. 33), note `Pointwise-Limit-Of-Continuous-Linear-Maps` — a pointwise
  limit of continuous linear operators on a Banach space is a continuous linear operator, the
  sequence is uniformly bounded in operator norm, and the limit operator norm is bounded by the
  `liminf` of the sequence's operator norms.
* `AnalysisBase.FunctionalAnalysis.isBounded_iff_forall_isBounded_image_and_dual`:
  Corollaries 2.4 and 2.5 (printed pp. 33–34), note `Weakly-Bounded-Set-Is-Bounded` — a subset of
  a Banach space is norm-bounded if and only if its image under every continuous linear functional
  is bounded, and a subset of the strong dual of a Banach space is norm-bounded if and only if its
  evaluations at every vector are bounded.
* `AnalysisBase.FunctionalAnalysis.comparable_complete_norms_equivalent`:
  Corollary 2.8 (printed p. 35), note `Comparable-Complete-Norms-Equivalent` — if a real vector
  space is complete with respect to two norms and one norm is bounded by a constant multiple of
  the other, then the two norms are equivalent.
* `AnalysisBase.FunctionalAnalysis.closedComplemented_iff_and_hasRightInverse_iff`:
  Theorem 2.12 and preceding discussion (printed pp. 38–39), note
  `Complemented-Iff-Continuous-Projection` — a closed subspace of a Banach space has a closed
  topological complement if and only if it is the range of a continuous linear projection, and a
  surjective continuous linear operator between Banach spaces admits a continuous linear right
  inverse if and only if its kernel has a closed complement.
-/

open Filter Topology
open scoped NNReal

namespace AnalysisBase.FunctionalAnalysis

/-- **Pointwise limit of continuous linear maps** (Brezis, Corollary 2.3, p. 33):
let $E$ be a real Banach space, $F$ be a real normed space, and $(T_n)_{n \in \mathbb{N}}$ be a
sequence of continuous linear operators from $E$ to $F$ converging pointwise to $T_0 : E \to F$.
Then:
1. the sequence $(T_n)$ is bounded in $\mathcal{L}(E, F)$,
2. $T_0$ is represented by a continuous linear operator $T' : E \to_L[\mathbb{R}] F$, and
3. $\|T'\| \le \liminf_{n \to \infty} \|T_n\|$. -/
theorem exists_continuousLinearMap_of_tendsto_pointwise
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℕ → E →L[ℝ] F) (T₀ : E → F)
    (hT : ∀ x, Filter.Tendsto (fun n => T n x) Filter.atTop (nhds (T₀ x))) :
    Bornology.IsBounded (Set.range T) ∧
      ∃ T' : E →L[ℝ] F, (∀ x, T' x = T₀ x) ∧
        ‖T'‖ ≤ Filter.liminf (fun n => ‖T n‖) Filter.atTop := by
  have hpoint : ∀ x : E, ∃ C : ℝ, ∀ n : ℕ, ‖T n x‖ ≤ C := by
    intro x
    rcases (hT x).norm.isBoundedUnder_le with ⟨C, hC⟩
    rw [eventually_map, eventually_atTop] at hC
    rcases hC with ⟨N, hN⟩
    let M := Finset.sup (Finset.range (N + 1)) (fun n => ‖T n x‖₊)
    refine ⟨max C (M : ℝ), fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact le_trans (hN n hn) (le_max_left _ _)
    · have hn' : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hle : ‖T n x‖₊ ≤ M := Finset.le_sup (f := fun k => ‖T k x‖₊) hn'
      exact le_trans (by exact_mod_cast hle) (le_max_right _ _)
  rcases banach_steinhaus hpoint with ⟨C, hC⟩
  have hrange : Bornology.IsBounded (Set.range T) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E →L[ℝ] F)]
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [hC n]
  refine ⟨hrange, ?_⟩
  have h_add : ∀ x y : E, T₀ (x + y) = T₀ x + T₀ y := by
    intro x y
    have h1 : Tendsto (fun n => T n (x + y)) atTop (nhds (T₀ (x + y))) := hT (x + y)
    have h2 : Tendsto (fun n => T n (x + y)) atTop (nhds (T₀ x + T₀ y)) := by
      simpa [map_add] using (hT x).add (hT y)
    exact tendsto_nhds_unique h1 h2
  have h_smul : ∀ (c : ℝ) (x : E), T₀ (c • x) = c • T₀ x := by
    intro c x
    have h1 : Tendsto (fun n => T n (c • x)) atTop (nhds (T₀ (c • x))) := hT (c • x)
    have h2 : Tendsto (fun n => T n (c • x)) atTop (nhds (c • T₀ x)) := by
      simpa [map_smul] using (hT x).const_smul c
    exact tendsto_nhds_unique h1 h2
  let L₀ : E →ₗ[ℝ] F :=
    { toFun := T₀
      map_add' := h_add
      map_smul' := h_smul }
  have h_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖T n‖) :=
    ⟨C, eventually_map.mpr (Eventually.of_forall hC)⟩
  have h_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n => ‖T n‖) :=
    h_bdd_above.isCobounded_ge
  have h_bdd_liminf : ∀ x : E, ‖L₀ x‖ ≤ Filter.liminf (fun n => ‖T n‖) atTop * ‖x‖ := by
    intro x
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
    · have hx : x = 0 := norm_eq_zero.mp hx0.symm
      subst hx
      simp
    · rw [← div_le_iff₀ hxpos]
      have hdiv_tendsto : Tendsto (fun n => ‖T n x‖ / ‖x‖) atTop (nhds (‖L₀ x‖ / ‖x‖)) :=
        ((hT x).norm).div_const ‖x‖
      have hdiv_le : ∀ n, ‖T n x‖ / ‖x‖ ≤ ‖T n‖ := fun n =>
        (div_le_iff₀ hxpos).mpr ((T n).le_opNorm x)
      rw [← hdiv_tendsto.liminf_eq]
      refine Filter.liminf_le_liminf (Eventually.of_forall hdiv_le) ?_ h_cobdd
      exact ⟨0, eventually_map.mpr (Eventually.of_forall fun n =>
        div_nonneg (norm_nonneg (T n x)) (norm_nonneg x))⟩
  have h_liminf_nonneg : 0 ≤ Filter.liminf (fun n => ‖T n‖) atTop :=
    le_liminf_of_le h_cobdd (Eventually.of_forall fun n => norm_nonneg (T n))
  let T' : E →L[ℝ] F := L₀.mkContinuous (Filter.liminf (fun n => ‖T n‖) atTop) h_bdd_liminf
  refine ⟨T', fun _ => rfl, ?_⟩
  exact T'.opNorm_le_bound h_liminf_nonneg h_bdd_liminf

/-- **Weakly bounded sets and weak-* bounded sets are norm-bounded**
(Brezis, Corollaries 2.4 and 2.5, pp. 33–34):
in a real Banach space $E$, a subset $B \subseteq E$ is bounded in norm if and only if its image
$f(B)$ under every continuous linear functional $f \in E^*$ is bounded in $\mathbb{R}$, and a
subset $B' \subseteq E^*$ is bounded in dual norm if and only if $\{f(x) : f \in B'\}$ is bounded
in $\mathbb{R}$ for every $x \in E$. -/
theorem isBounded_iff_forall_isBounded_image_and_dual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : Set E) (B' : Set (StrongDual ℝ E)) :
    (Bornology.IsBounded B ↔
      ∀ f : StrongDual ℝ E, Bornology.IsBounded (f '' B)) ∧
    (Bornology.IsBounded B' ↔
      ∀ x : E, Bornology.IsBounded ((fun f : StrongDual ℝ E => f x) '' B')) := by
  constructor
  · constructor
    · intro hB f
      exact f.lipschitzWith.isBounded_image hB
    · intro hB
      let J := NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)
      have hpoint : ∀ f : StrongDual ℝ E, ∃ C : ℝ, ∀ x : B, ‖(J (x : E)) f‖ ≤ C := by
        intro f
        rcases (hB f).exists_pos_norm_le with ⟨C, _, hC⟩
        refine ⟨C, fun x => hC (f (x : E)) ⟨(x : E), x.2, rfl⟩⟩
      rcases banach_steinhaus hpoint with ⟨C, hC⟩
      rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
      refine ⟨C, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← J.norm_map x]
      exact hC ⟨x, hx⟩
  · constructor
    · intro hB' x
      let evx : StrongDual ℝ E →L[ℝ] ℝ := NormedSpace.inclusionInDoubleDual ℝ E x
      exact evx.lipschitzWith.isBounded_image hB'
    · intro hB'
      have hpoint : ∀ x : E, ∃ C : ℝ, ∀ f : B', ‖(f : StrongDual ℝ E) x‖ ≤ C := by
        intro x
        rcases (hB' x).exists_pos_norm_le with ⟨C, _, hC⟩
        refine ⟨C, fun f => hC ((f : StrongDual ℝ E) x) ⟨(f : StrongDual ℝ E), f.2, rfl⟩⟩
      rcases banach_steinhaus hpoint with ⟨C, hC⟩
      rw [Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)]
      refine ⟨C, fun f hf => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hC ⟨f, hf⟩

private def NormedCopy (E : Type*) := E

private theorem comparable_complete_norms_equivalent_aux
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) {C : ℝ} (hC : ∀ x : E₁, ‖e x‖ ≤ C * ‖x‖) :
    ∃ c > 0, ∀ x : E₁, ‖x‖ ≤ c * ‖e x‖ := by
  let L : E₁ →L[ℝ] E₂ := e.toLinearMap.mkContinuous C hC
  let E_equiv : E₁ ≃L[ℝ] E₂ := e.toContinuousLinearEquivOfContinuous L.continuous
  refine ⟨‖(E_equiv.symm : E₂ →L[ℝ] E₁)‖ + 1, by positivity, fun x => ?_⟩
  have hx : E_equiv.symm (e x) = x := E_equiv.symm_apply_apply x
  calc
    ‖x‖ = ‖(E_equiv.symm : E₂ →L[ℝ] E₁) (e x)‖ := by
      congr 1
      exact hx.symm
    _ ≤ ‖(E_equiv.symm : E₂ →L[ℝ] E₁)‖ * ‖e x‖ := (E_equiv.symm : E₂ →L[ℝ] E₁).le_opNorm (e x)
    _ ≤ (‖(E_equiv.symm : E₂ →L[ℝ] E₁)‖ + 1) * ‖e x‖ := by
      gcongr
      linarith

/-- **Comparable complete norms on a real vector space are equivalent**
(Brezis, Corollary 2.8, p. 35):
let $E$ be a real vector space equipped with two complete norms $\|\cdot\|_1$ and $\|\cdot\|_2$
sharing the same underlying additive group and real scalar multiplication. If there is a constant
$C \ge 0$ such that $\|x\|_2 \le C \|x\|_1$ for all $x \in E$, then there is a constant $c > 0$
such that $\|x\|_1 \le c \|x\|_2$ for all $x \in E$. -/
theorem comparable_complete_norms_equivalent
    {E : Type*} (n₁ n₂ : NormedAddCommGroup E)
    (hadd : n₁.toAddCommGroup = n₂.toAddCommGroup)
    (hns₁ : @NormedSpace ℝ E _ n₁.toSeminormedAddCommGroup)
    (hns₂ : @NormedSpace ℝ E _ n₂.toSeminormedAddCommGroup)
    (hsmul : hns₁.toSMul = hns₂.toSMul)
    (hc₁ : @CompleteSpace E n₁.toUniformSpace)
    (hc₂ : @CompleteSpace E n₂.toUniformSpace)
    {C : ℝ} (hC : ∀ x : E, n₂.norm x ≤ C * n₁.norm x) :
    ∃ c > 0, ∀ x : E, n₁.norm x ≤ c * n₂.norm x := by
  let : NormedAddCommGroup E := n₁
  let : NormedSpace ℝ E := hns₁
  have : CompleteSpace E := hc₁
  let : NormedAddCommGroup (NormedCopy E) := n₂
  let : NormedSpace ℝ (NormedCopy E) := hns₂
  have : CompleteSpace (NormedCopy E) := hc₂
  have hadd' : n₁.toAdd = n₂.toAdd :=
    congr_arg (fun g : AddCommGroup E => g.toAdd) hadd
  let e : E ≃ₗ[ℝ] NormedCopy E :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun x y => by
        change @Add.add E n₁.toAdd x y = @Add.add E n₂.toAdd x y
        rw [hadd']
      map_smul' := fun c x => by
        change @SMul.smul ℝ E hns₁.toSMul c x = @SMul.smul ℝ E hns₂.toSMul c x
        rw [hsmul] }
  exact comparable_complete_norms_equivalent_aux e hC

/-- **Closed complement via continuous projections and right inverses of surjections**
(Brezis, Theorem 2.12 and pp. 38–39):
for a closed subspace $G$ of a real Banach space $E$, $G$ admits a closed topological complement
if and only if $G$ is the range of a continuous linear projection $P : E \to_L[\mathbb{R}] E$ with
$P \circ P = P$; moreover, for any surjective continuous linear operator
$T : E \to_L[\mathbb{R}] F$ into a real Banach space $F$, $T$ admits a continuous linear right
inverse $S : F \to_L[\mathbb{R}] E$ ($T \circ S = \mathrm{id}_F$) if and only if $\ker T$ admits a
closed topological complement in $E$. -/
theorem closedComplemented_iff_and_hasRightInverse_iff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : Submodule ℝ E) (hG : IsClosed (G : Set E))
    (T : E →L[ℝ] F) (hT : Function.Surjective T) :
    ((∃ L : Submodule ℝ E, IsClosed (L : Set E) ∧ IsCompl G L) ↔
      ∃ P : E →L[ℝ] E, P.comp P = P ∧ LinearMap.range P.toLinearMap = G) ∧
    ((∃ S : F →L[ℝ] E, T.comp S = ContinuousLinearMap.id ℝ F) ↔
      ∃ L : Submodule ℝ E, IsClosed (L : Set E) ∧ IsCompl (LinearMap.ker T.toLinearMap) L) := by
  constructor
  · constructor
    · rintro ⟨L, hL, hGL⟩
      have htop : G.IsTopCompl L := Submodule.IsCompl.isTopCompl_of_isClosed hGL hG hL
      refine ⟨G.projectionL L htop, ?_, G.range_projectionL htop⟩
      exact G.isIdempotentElem_projectionL htop
    · rintro ⟨P, hP, rfl⟩
      have hidem : IsIdempotentElem P := hP
      have htop : P.range.IsTopCompl P.ker := ContinuousLinearMap.IsIdempotentElem.isTopCompl hidem
      exact ⟨P.ker, htop.isClosed', htop.isCompl⟩
  · constructor
    · rintro ⟨S, hS⟩
      have hright : Function.RightInverse S T := fun y => by
        simpa using congr_arg (fun g : F →L[ℝ] F => g y) hS
      exact (T.closedComplemented_ker_of_rightInverse S hright).exists_isClosed_isCompl
    · rintro ⟨L, hL, hKL⟩
      have : CompleteSpace L := hL.completeSpace_coe
      let TL : L →L[ℝ] F := T.comp L.subtypeL
      have hinj : Function.Injective TL := by
        intro x y hxy
        have hsub : ((x - y : L) : E) ∈ LinearMap.ker T.toLinearMap ⊓ L := by
          refine ⟨?_, (x - y).2⟩
          change TL (x - y) = 0
          rw [map_sub, sub_eq_zero]
          exact hxy
        rw [hKL.inf_eq_bot, Submodule.mem_bot] at hsub
        exact sub_eq_zero.mp (Subtype.ext hsub)
      have hsurj : Function.Surjective TL := by
        intro y
        rcases hT y with ⟨z, rfl⟩
        have hz : z ∈ LinearMap.ker T.toLinearMap ⊔ L := by
          rw [hKL.sup_eq_top]
          trivial
        rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
        refine ⟨⟨v, hv⟩, ?_⟩
        have hu0 : T u = 0 := hu
        simp [TL, map_add, hu0]
      let e_lin : L ≃ₗ[ℝ] F := LinearEquiv.ofBijective TL.toLinearMap ⟨hinj, hsurj⟩
      let e : L ≃L[ℝ] F := e_lin.toContinuousLinearEquivOfContinuous TL.continuous
      refine ⟨L.subtypeL.comp (e.symm : F →L[ℝ] L), ?_⟩
      ext y
      exact e_lin.apply_symm_apply y

end AnalysisBase.FunctionalAnalysis
