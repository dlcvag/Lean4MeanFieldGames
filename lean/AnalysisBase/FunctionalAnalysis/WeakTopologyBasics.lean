/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.WeakConvergence

/-!
# Basic properties of the weak and weak-* topologies

This module states and proves basic structural results on the weak topology `WeakSpace ℝ E` and the
weak-* topology `WeakDual ℝ E` from Chapter 3 of Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations* (printed pp. 56–65):

* `AnalysisBase.FunctionalAnalysis.weakSpace_isTopologicalBasis` (**Brezis, Lemma 3.1**, p. 56):
  the finite intersections of preimages of open sets under finitely many continuous linear
  functionals form a topological basis of the weak topology `WeakSpace ℝ E`.
* `AnalysisBase.FunctionalAnalysis.finiteDimensional_weak_eq_norm` (**Brezis, Proposition 3.6**,
  p. 58): on a finite-dimensional real normed space, the weak topology and the norm topology
  coincide, and weak sequential convergence is equivalent to norm convergence.
* `AnalysisBase.FunctionalAnalysis.weakStar_convergence_properties` (**Brezis, Proposition 3.13**,
  p. 63): on the dual of a real Banach space, weak-* convergence is characterized by pointwise
  convergence on `E`, is implied by strong and weak convergence in `StrongDual ℝ E`, implies norm
  boundedness and the lower-semicontinuity bound `‖f₀‖ ≤ liminf ‖f n‖`, and pairs continuously
  with strongly convergent sequences in `E`.
* `AnalysisBase.FunctionalAnalysis.weakStar_hyperplane_isClosed_iff` and
  `AnalysisBase.FunctionalAnalysis.weakStar_ker_isClosed_iff` (**Brezis, Corollary 3.15**, p. 65):
  an affine hyperplane (or kernel of a linear functional) in the dual space is weak-* closed if and
  only if the defining functional is evaluation at an element of `E`.
-/

open Filter NormedSpace Set Topology
open scoped BigOperators

namespace AnalysisBase.FunctionalAnalysis

/-! ### Lemma 3.1: Topological basis of the weak topology -/

/-- **Brezis, Lemma 3.1** (printed p. 56): the finite intersections of preimages of open sets under
finitely many continuous linear functionals form a topological basis for the weak topology on
`WeakSpace ℝ E`. -/
theorem weakSpace_isTopologicalBasis
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace.IsTopologicalBasis
      { S : Set (WeakSpace ℝ E) |
        ∃ (U : StrongDual ℝ E → Set ℝ) (F : Finset (StrongDual ℝ E)),
          (∀ f ∈ F, IsOpen (U f)) ∧ S = ⋂ f ∈ F, (fun x : WeakSpace ℝ E => f x) ⁻¹' U f } := by
  let evalMap : WeakSpace ℝ E → StrongDual ℝ E → ℝ :=
    fun x f => (topDualPairing ℝ E).flip x f
  have hpi :
      TopologicalSpace.IsTopologicalBasis
        { T : Set (StrongDual ℝ E → ℝ) |
          ∃ (U : StrongDual ℝ E → Set ℝ) (F : Finset (StrongDual ℝ E)),
            (∀ f ∈ F, IsOpen (U f)) ∧ T = (F : Set (StrongDual ℝ E)).pi U } :=
    isTopologicalBasis_pi fun _ => TopologicalSpace.isTopologicalBasis_opens
  have hind :
      TopologicalSpace.IsTopologicalBasis
        (Set.preimage evalMap ''
          { T : Set (StrongDual ℝ E → ℝ) |
            ∃ (U : StrongDual ℝ E → Set ℝ) (F : Finset (StrongDual ℝ E)),
              (∀ f ∈ F, IsOpen (U f)) ∧ T = (F : Set (StrongDual ℝ E)).pi U }) :=
    hpi.induced evalMap
  convert hind using 1
  ext S
  simp only [mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨U, F, hU, rfl⟩
    refine ⟨(F : Set (StrongDual ℝ E)).pi U, ⟨U, F, hU, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iInter]
    rfl
  · rintro ⟨_, ⟨U, F, hU, rfl⟩, rfl⟩
    refine ⟨U, F, hU, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iInter]
    rfl

/-! ### Proposition 3.6: Weak and norm topologies in finite dimensions -/

/-- On a finite-dimensional real normed space `E`, the inverse of `toWeakSpace ℝ E` is continuous
from the weak topology to the norm topology. -/
theorem continuous_toWeakSpace_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Continuous (toWeakSpace ℝ E).symm := by
  let b := Module.finBasis ℝ E
  let φ : Fin (Module.finrank ℝ E) → StrongDual ℝ E :=
    fun i => ⟨b.coord i, LinearMap.continuous_of_finiteDimensional (b.coord i)⟩
  have h_eq :
      ((toWeakSpace ℝ E).symm : WeakSpace ℝ E → E) =
        fun y => ∑ i : Fin (Module.finrank ℝ E), φ i ((toWeakSpace ℝ E).symm y) • b i := by
    ext y
    exact (b.sum_repr ((toWeakSpace ℝ E).symm y)).symm
  rw [h_eq]
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  have h_eval : Continuous fun y : WeakSpace ℝ E => φ i ((toWeakSpace ℝ E).symm y) :=
    WeakBilin.eval_continuous (topDualPairing ℝ E).flip (φ i)
  exact h_eval.smul continuous_const

/-- **Brezis, Proposition 3.6** (printed p. 58): when `E` is finite-dimensional, the weak topology
and the norm topology on `E` coincide, and a sequence `(u n)` in `E` converges weakly if and only if
it converges strongly. -/
theorem finiteDimensional_weak_eq_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    TopologicalSpace.induced (toWeakSpace ℝ E) inferInstance =
      (inferInstance : TopologicalSpace E) ∧
    ∀ (u : ℕ → E) (x : E),
      (∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) ↔
        Tendsto u atTop (𝓝 x) := by
  constructor
  · rw [TopologicalSpace.ext_iff]
    intro s
    rw [isOpen_induced_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht.preimage (toWeakSpaceCLM ℝ E).continuous
    · intro hs
      refine ⟨(toWeakSpace ℝ E).symm ⁻¹' s, hs.preimage continuous_toWeakSpace_symm, ?_⟩
      ext x
      simp
  · intro u x
    constructor
    · intro hweak
      let b := Module.finBasis ℝ E
      let φ : Fin (Module.finrank ℝ E) → StrongDual ℝ E :=
        fun i => ⟨b.coord i, LinearMap.continuous_of_finiteDimensional (b.coord i)⟩
      have h_sum :
          Tendsto (fun n => ∑ i : Fin (Module.finrank ℝ E), φ i (u n) • b i) atTop
            (𝓝 (∑ i : Fin (Module.finrank ℝ E), φ i x • b i)) :=
        tendsto_finsetSum Finset.univ fun i _ => (hweak (φ i)).smul_const (b i)
      have hu_eq : (fun n => ∑ i : Fin (Module.finrank ℝ E), φ i (u n) • b i) = u := by
        ext n
        exact b.sum_repr (u n)
      have hx_eq : (∑ i : Fin (Module.finrank ℝ E), φ i x • b i) = x := b.sum_repr x
      rwa [hu_eq, hx_eq] at h_sum
    · intro hu f
      exact (f.continuous.tendsto x).comp hu

/-! ### Proposition 3.13: Properties of weak-* convergence -/

/-- **Brezis, Proposition 3.13** (printed p. 63): let `E` be a real Banach space and `(f n)` be a
sequence in `StrongDual ℝ E`. Then:
1. `f n` converges weak-* to `f₀` in `WeakDual ℝ E` if and only if `f n x → f₀ x` for all `x : E`;
2. if `f n → f₀` strongly, then `f n` converges weakly to `f₀` in `WeakSpace ℝ (StrongDual ℝ E)`,
   and if `f n` converges weakly to `f₀` in `WeakSpace ℝ (StrongDual ℝ E)`, then `f n` converges
   weak-* to `f₀` in `WeakDual ℝ E`;
3. if `f n` converges weak-* to `f₀`, then `(f n)` is bounded in operator norm and
   `‖f₀‖ ≤ liminf (fun n => ‖f n‖) atTop`;
4. if `f n` converges weak-* to `f₀` and `u n → x` strongly in `E`, then `f n (u n) → f₀ x`. -/
theorem weakStar_convergence_properties
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℕ → StrongDual ℝ E) (f₀ : StrongDual ℝ E) :
    (Tendsto (fun n => StrongDual.toWeakDual (f n)) atTop (𝓝 (StrongDual.toWeakDual f₀)) ↔
      ∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) ∧
    (Tendsto f atTop (𝓝 f₀) →
      Tendsto (fun n => toWeakSpace ℝ (StrongDual ℝ E) (f n)) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) f₀))) ∧
    (Tendsto (fun n => toWeakSpace ℝ (StrongDual ℝ E) (f n)) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) f₀)) →
      Tendsto (fun n => StrongDual.toWeakDual (f n)) atTop (𝓝 (StrongDual.toWeakDual f₀))) ∧
    ((∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) →
      Bornology.IsBounded (Set.range f) ∧ ‖f₀‖ ≤ liminf (fun n => ‖f n‖) atTop) ∧
    (∀ (u : ℕ → E) (x : E),
      (∀ y : E, Tendsto (fun n => f n y) atTop (𝓝 (f₀ y))) →
      Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => f n (u n)) atTop (𝓝 (f₀ x))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_iff_forall_eval_tendsto_topDualPairing
  · intro hf
    exact ((toWeakSpaceCLM ℝ (StrongDual ℝ E)).continuous.tendsto f₀).comp hf
  · intro hweak
    rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
    intro x
    let Jx : StrongDual ℝ (StrongDual ℝ E) := NormedSpace.inclusionInDoubleDual ℝ E x
    have hcont : Continuous fun y : WeakSpace ℝ (StrongDual ℝ E) =>
        (topDualPairing ℝ (StrongDual ℝ E)).flip y Jx :=
      WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ E)).flip Jx
    exact (hcont.tendsto (toWeakSpace ℝ (StrongDual ℝ E) f₀)).comp hweak
  · intro hweak
    exact ⟨isBounded_range_of_weakStar_tendsto hweak,
      norm_le_liminf_of_weakStar_tendsto hweak⟩
  · intro u x hweak hu
    exact tendsto_apply_of_weakStar_tendsto_of_tendsto hweak hu

/-! ### Corollary 3.15: Weak-* closed hyperplanes in the dual space -/

/-- A linear functional `φ : StrongDual ℝ E →ₗ[ℝ] ℝ` has weak-* closed kernel if and only if it is
given by evaluation at some point `x₀ : E`. -/
theorem weakStar_ker_isClosed_iff
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : StrongDual ℝ E →ₗ[ℝ] ℝ) :
    IsClosed (WeakDual.toStrongDual ⁻¹' (LinearMap.ker φ : Set (StrongDual ℝ E))) ↔
      ∃ x₀ : E, ∀ f : StrongDual ℝ E, φ f = f x₀ := by
  let ψ : WeakDual ℝ E →ₗ[ℝ] ℝ := φ.comp WeakDual.toStrongDual.toLinearMap
  have hker :
      (LinearMap.ker ψ : Set (WeakDual ℝ E)) =
        WeakDual.toStrongDual ⁻¹' (LinearMap.ker φ : Set (StrongDual ℝ E)) := rfl
  rw [← hker, ← LinearMap.continuous_iff_isClosed_ker]
  constructor
  · intro hψ
    let Ψ : StrongDual ℝ (WeakDual ℝ E) := ⟨ψ, hψ⟩
    obtain ⟨x₀, hx₀⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) Ψ
    refine ⟨x₀, fun f => ?_⟩
    have h1 := congr_arg (fun L : StrongDual ℝ (WeakDual ℝ E) => L (StrongDual.toWeakDual f)) hx₀
    exact h1.symm
  · rintro ⟨x₀, hx₀⟩
    have hψ_eq : (ψ : WeakDual ℝ E → ℝ) = fun f : WeakDual ℝ E => f x₀ := by
      ext f
      exact hx₀ (WeakDual.toStrongDual f)
    rw [hψ_eq]
    exact WeakDual.eval_continuous x₀

/-- **Brezis, Corollary 3.15** (printed p. 65): for a nonzero linear functional
`φ : StrongDual ℝ E →ₗ[ℝ] ℝ` and a scalar `α : ℝ`, the affine hyperplane
`{f : WeakDual ℝ E | φ (WeakDual.toStrongDual f) = α}` is weak-* closed if and only if there exists
`x₀ : E` with `x₀ ≠ 0` such that `φ f = f x₀` for all `f : StrongDual ℝ E` (so the hyperplane has
the form `{f | f x₀ = α}`). -/
theorem weakStar_hyperplane_isClosed_iff
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : StrongDual ℝ E →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (α : ℝ) :
    IsClosed {f : WeakDual ℝ E | φ (WeakDual.toStrongDual f) = α} ↔
      ∃ x₀ : E, x₀ ≠ 0 ∧ ∀ f : StrongDual ℝ E, φ f = f x₀ := by
  have h_exists_g : ∃ g : StrongDual ℝ E, φ g ≠ 0 := by
    by_contra! hzero
    exact hφ (LinearMap.ext hzero)
  obtain ⟨g, hg⟩ := h_exists_g
  let f₁ : StrongDual ℝ E := (α / φ g) • g
  have hf₁ : φ f₁ = α := by
    simp [f₁, map_smul, smul_eq_mul, div_mul_cancel₀ α hg]
  have h_shift :
      IsClosed {f : WeakDual ℝ E | φ (WeakDual.toStrongDual f) = α} ↔
        IsClosed (WeakDual.toStrongDual ⁻¹' (LinearMap.ker φ : Set (StrongDual ℝ E))) := by
    constructor
    · intro hclosed
      have hpre :
          (WeakDual.toStrongDual ⁻¹' (LinearMap.ker φ : Set (StrongDual ℝ E))) =
            (fun f : WeakDual ℝ E => f + StrongDual.toWeakDual f₁) ⁻¹'
              {f : WeakDual ℝ E | φ (WeakDual.toStrongDual f) = α} := by
        ext f
        simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, mem_ofPred_eq,
          map_add, StrongDual.toStrongDual_toWeakDual, hf₁]
        exact ⟨fun h0 => by linarith, fun hα => by linarith⟩
      rw [hpre]
      exact hclosed.preimage (continuous_id.add continuous_const)
    · intro hclosed
      have hpre :
          {f : WeakDual ℝ E | φ (WeakDual.toStrongDual f) = α} =
            (fun f : WeakDual ℝ E => f - StrongDual.toWeakDual f₁) ⁻¹'
              (WeakDual.toStrongDual ⁻¹' (LinearMap.ker φ : Set (StrongDual ℝ E))) := by
        ext f
        simp only [mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
          map_sub, StrongDual.toStrongDual_toWeakDual, hf₁]
        exact ⟨fun hα => by linarith, fun h0 => by linarith⟩
      rw [hpre]
      exact hclosed.preimage (continuous_id.sub continuous_const)
  rw [h_shift, weakStar_ker_isClosed_iff]
  constructor
  · rintro ⟨x₀, hx₀⟩
    refine ⟨x₀, ?_, hx₀⟩
    rintro rfl
    apply hg
    rw [hx₀ g, map_zero]
  · rintro ⟨x₀, -, hx₀⟩
    exact ⟨x₀, hx₀⟩

end AnalysisBase.FunctionalAnalysis
