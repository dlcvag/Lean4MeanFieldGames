/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.HilbertBasisCountable
import AnalysisBase.FunctionalAnalysis.HilbertProjection

/-!
# Reflexivity, Sesquilinear Lax–Milgram, and Isomorphism to `L²(0, 1)` for Hilbert Spaces

Following Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 6, Sections 6.2
and 6.4 (printed pp. 207–208 and p. 216), for a Hilbert space `H` over `𝕜 = ℝ` or `ℂ`
(`[RCLike 𝕜]`):

* `AnalysisBase.FunctionalAnalysis.hilbert_reflexive_and_weakly_seqCompact_iff`
  (**Corollary 6.2.6**, printed p. 207): every Hilbert space `H` is reflexive, weakly sequentially
  complete, and has the property that a subset `K ⊆ H` is weakly sequentially compact if and only
  if `K` is norm-bounded and weakly sequentially closed.
* `AnalysisBase.FunctionalAnalysis.existsUnique_sesquilinear_lax_milgram` (**Theorem 6.2.7**,
  printed pp. 207–208, Lax–Milgram theorem): for a continuous sesquilinear form
  `B : H →L[𝕜] H →L⋆[𝕜] 𝕜` satisfying `|B(x, x)| ≥ c ‖x‖²` (`c > 0`), every `f ∈ H*` is uniquely
  represented as `f(x) = B(x, z)`.
* `AnalysisBase.FunctionalAnalysis.nonempty_linearIsometryEquiv_L2_Ioo` (**Corollary 6.4.9**,
  printed p. 216): every infinite-dimensional separable Hilbert space over `𝕜` is isometrically
  isomorphic to `L²((0, 1); 𝕜)`.

Theorem 6.4.8 (printed p. 216, isometric isomorphism between any two infinite-dimensional separable
Hilbert spaces) is already proved in
`AnalysisBase.FunctionalAnalysis.FourierBestApproximation`
(`nonempty_linearIsometryEquiv_of_separable`).

Friedman defines Hilbert spaces over `ℂ` in Definition 6.1.1 (p. 201) and notes there that all
results of Sections 6.1–6.4 extend to real Hilbert spaces; `[RCLike 𝕜]` covers both cases at once.
-/

open Filter Topology
open scoped InnerProductSpace NNReal ENNReal

namespace AnalysisBase.FunctionalAnalysis

/-! ### Corollary 6.2.6: Reflexivity, weak completeness, and weak sequential compactness -/

/-- Every Hilbert space over `𝕜` (`[RCLike 𝕜]`) is reflexive, proved directly from the
Fréchet–Riesz isomorphism `InnerProductSpace.toDual 𝕜 H` as in Friedman, Corollary 6.2.6
(p. 207). -/
private theorem hilbert_reflexive
    {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 H) := by
  intro Φ
  let σ := InnerProductSpace.toDual 𝕜 H
  let ℓ_lin : H →ₗ[𝕜] 𝕜 :=
    { toFun := fun x => starRingEnd 𝕜 (Φ (σ x))
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun c x => by
        simp only [map_smulₛₗ, smul_eq_mul, map_mul, starRingEnd_self_apply, RingHom.id_apply] }
  let ℓ : StrongDual 𝕜 H :=
    ℓ_lin.mkContinuous ‖Φ‖ fun x => by
      simp only [ℓ_lin, LinearMap.coe_mk, AddHom.coe_mk, RCLike.norm_conj]
      calc
        ‖Φ (σ x)‖ ≤ ‖Φ‖ * ‖σ x‖ := Φ.le_opNorm (σ x)
        _ = ‖Φ‖ * ‖x‖ := by rw [σ.norm_map]
  refine ⟨σ.symm ℓ, ?_⟩
  ext f
  let x : H := σ.symm f
  have hσx : σ x = f := σ.apply_symm_apply f
  have hyx : ⟪σ.symm ℓ, x⟫_𝕜 = starRingEnd 𝕜 (Φ f) := by
    calc
      ⟪σ.symm ℓ, x⟫_𝕜 = ℓ x := InnerProductSpace.toDual_symm_apply
      _ = starRingEnd 𝕜 (Φ (σ x)) := rfl
      _ = starRingEnd 𝕜 (Φ f) := by rw [hσx]
  calc
    NormedSpace.inclusionInDoubleDual 𝕜 H (σ.symm ℓ) f = f (σ.symm ℓ) := rfl
    _ = (σ x) (σ.symm ℓ) := by rw [hσx]
    _ = ⟪x, σ.symm ℓ⟫_𝕜 := rfl
    _ = starRingEnd 𝕜 ⟪σ.symm ℓ, x⟫_𝕜 := (inner_conj_symm _ _).symm
    _ = starRingEnd 𝕜 (starRingEnd 𝕜 (Φ f)) := by rw [hyx]
    _ = Φ f := starRingEnd_self_apply (Φ f)

/-- Every Hilbert space over `𝕜` (`[RCLike 𝕜]`) is weakly sequentially complete: every weak Cauchy
sequence has a weak limit. -/
private theorem hilbert_weakly_seqComplete
    {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (u : ℕ → H) (hu : ∀ f : StrongDual 𝕜 H, CauchySeq (fun n => f (u n))) :
    ∃ x : H, ∀ f : StrongDual 𝕜 H, Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) := by
  choose L hL using fun f => cauchySeq_tendsto_of_complete (hu f)
  let J := NormedSpace.inclusionInDoubleDual 𝕜 H
  have hpoint : ∀ f : StrongDual 𝕜 H, ∃ C : ℝ, ∀ n : ℕ, ‖J (u n) f‖ ≤ C := by
    intro f
    obtain ⟨C, hC⟩ :=
      isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ (hL f))
    exact ⟨C, fun n => hC (f (u n)) ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpoint
  let M : ℝ := max C 0
  have hL_bound : ∀ f : StrongDual 𝕜 H, ‖L f‖ ≤ M * ‖f‖ := by
    intro f
    refine le_of_tendsto ((continuous_norm.tendsto (L f)).comp (hL f)) (Eventually.of_forall ?_)
    intro n
    calc
      ‖f (u n)‖ = ‖J (u n) f‖ := rfl
      _ ≤ ‖J (u n)‖ * ‖f‖ := (J (u n)).le_opNorm f
      _ ≤ M * ‖f‖ :=
        mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0)) (norm_nonneg f)
  let Φ_lin : StrongDual 𝕜 H →ₗ[𝕜] 𝕜 :=
    { toFun := L
      map_add' := fun f g => tendsto_nhds_unique (hL (f + g)) ((hL f).add (hL g))
      map_smul' := fun c f => by
        simpa using tendsto_nhds_unique (hL (c • f)) ((hL f).const_smul c) }
  let Φ : StrongDual 𝕜 (StrongDual 𝕜 H) := Φ_lin.mkContinuous M hL_bound
  obtain ⟨x, hx⟩ := hilbert_reflexive (𝕜 := 𝕜) (H := H) Φ
  refine ⟨x, fun f => ?_⟩
  have hfx : f x = L f := by
    change J x f = Φ f
    rw [hx]
  rw [hfx]
  exact hL f

/-- Upgrade `ℝ`-weak convergence to `𝕜`-weak convergence on an inner product space over `𝕜`
(`[RCLike 𝕜]`) equipped with `InnerProductSpace.rclikeToReal 𝕜 H`. -/
private theorem tendsto_strongDual_of_real
    {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {v : ℕ → H} {x : H}
    (hwR :
      let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
      ∀ g : StrongDual ℝ H, Tendsto (fun n => g (v n)) atTop (𝓝 (g x)))
    (f : StrongDual 𝕜 H) :
    Tendsto (fun n => f (v n)) atTop (𝓝 (f x)) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  let _ : IsScalarTower ℝ 𝕜 H := IsScalarTower.restrictScalars ℝ 𝕜 H
  let f_re : StrongDual ℝ H := RCLike.reCLM.comp (f.restrictScalars ℝ)
  let f_im : StrongDual ℝ H := RCLike.imCLM.comp (f.restrictScalars ℝ)
  have hre : Tendsto (fun n => (RCLike.re (f (v n)) : 𝕜)) atTop (𝓝 (RCLike.re (f x) : 𝕜)) :=
    (RCLike.continuous_ofReal.tendsto _).comp (hwR f_re)
  have him :
      Tendsto (fun n => (RCLike.im (f (v n)) : 𝕜) * RCLike.I) atTop
        (𝓝 ((RCLike.im (f x) : 𝕜) * RCLike.I)) :=
    ((RCLike.continuous_ofReal.tendsto _).comp (hwR f_im)).mul_const RCLike.I
  simpa only [RCLike.re_add_im] using hre.add him

/-- **Friedman, Corollary 6.2.6** (printed p. 207): let `H` be a Hilbert space over `𝕜`
(`𝕜 = ℝ` or `ℂ`). Then:
1. `H` is reflexive (`Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 H)`);
2. `H` is weakly complete (every weak Cauchy sequence in `H` has a weak limit in `H`);
3. a subset `K ⊆ H` is weakly sequentially compact if and only if `K` is bounded and weakly
   sequentially closed.

In Friedman's Section 4.10 (Definition 4.10.2, printed p. 161), "weakly complete" is defined as weak
sequential completeness, "weakly closed" is defined as closure under weak limits of weakly
convergent sequences, and the "Thus, in particular" deduction in Corollary 6.2.6 specializes
Theorems 4.10.8 and 4.10.9 (printed pp. 162–163), where compactness of subsets is weak sequential
compactness. -/
theorem hilbert_reflexive_and_weakly_seqCompact_iff
    {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 H) ∧
      (∀ u : ℕ → H, (∀ f : StrongDual 𝕜 H, CauchySeq (fun n => f (u n))) →
        ∃ x : H, ∀ f : StrongDual 𝕜 H, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) ∧
      ∀ K : Set H,
        (∀ u : ℕ → H, (∀ n, u n ∈ K) →
          ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∀ f : StrongDual 𝕜 H, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x))) ↔
          Bornology.IsBounded K ∧
            ∀ (u : ℕ → H) (x : H), (∀ n, u n ∈ K) →
              (∀ f : StrongDual 𝕜 H, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) → x ∈ K := by
  refine ⟨hilbert_reflexive, hilbert_weakly_seqComplete, fun K => ⟨fun hK => ⟨?_, ?_⟩, ?_⟩⟩
  · by_contra hnot_bdd
    rw [isBounded_iff_forall_norm_le] at hnot_bdd
    push Not at hnot_bdd
    choose u huK hun using fun n : ℕ => hnot_bdd (n : ℝ)
    obtain ⟨x, -, φ, hφ, hw⟩ := hK u huK
    let J := NormedSpace.inclusionInDoubleDual 𝕜 H
    have hpoint : ∀ f : StrongDual 𝕜 H, ∃ C : ℝ, ∀ k : ℕ, ‖J (u (φ k)) f‖ ≤ C := by
      intro f
      obtain ⟨C, hC⟩ :=
        isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ (hw f))
      exact ⟨C, fun k => hC (f (u (φ k))) ⟨k, rfl⟩⟩
    obtain ⟨C, hC⟩ := banach_steinhaus hpoint
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hnorm_le : ‖u (φ k)‖ ≤ C := by
      rw [← (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map (u (φ k))]
      exact hC k
    have hk_le : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
    linarith [hun (φ k)]
  · intro u x huK hw
    obtain ⟨y, hyK, φ, hφ, hwy⟩ := hK u huK
    have hxy : x = y := by
      refine ext_inner_left 𝕜 fun z => ?_
      let f : StrongDual 𝕜 H := InnerProductSpace.toDual 𝕜 H z
      exact tendsto_nhds_unique ((hw f).comp hφ.tendsto_atTop) (hwy f)
    rwa [hxy]
  · rintro ⟨hKbdd, hKclosed⟩ u huK
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
    have hu_bdd : Bornology.IsBounded (Set.range u) :=
      hKbdd.subset (Set.range_subset_iff.mpr huK)
    obtain ⟨x, φ, hφ, hwR⟩ :=
      exists_subseq_weakly_tendsto_of_reflexive hilbert_uniformConvexSpace_and_reflexive.2 hu_bdd
    have hwK : ∀ f : StrongDual 𝕜 H, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x)) :=
      tendsto_strongDual_of_real hwR
    exact ⟨x, hKclosed (fun n => u (φ n)) x (fun n => huK (φ n)) hwK, φ, hφ, hwK⟩

/-! ### Theorem 6.2.7: The Lax–Milgram theorem for sesquilinear forms -/

/-- **Friedman, Theorem 6.2.7** (printed pp. 207–208, Lax–Milgram theorem): let `H` be a Hilbert
space over `𝕜` (`𝕜 = ℝ` or `ℂ`) and `B : H →L[𝕜] H →L⋆[𝕜] 𝕜` a continuous sesquilinear form
satisfying the modulus coercivity estimate `c * ‖x‖ ^ 2 ≤ ‖B x x‖` (`c > 0`) for all `x ∈ H`. Then
for every bounded linear functional `f ∈ H*` there exists a unique `z ∈ H` such that
`f x = B x z` for all `x ∈ H`.

Friedman's hypotheses that `B(x, y)` is linear in `x`, `conj(B(x, y))` is linear in `y`, and
`|B(x, y)| ≤ C ‖x‖ ‖y‖` (`C > 0`) are equivalent to giving the bundled continuous sesquilinear map
`B : H →L[𝕜] H →L⋆[𝕜] 𝕜`. -/
theorem existsUnique_sesquilinear_lax_milgram
    {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (B : H →L[𝕜] H →L⋆[𝕜] 𝕜) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x : H, c * ‖x‖ ^ 2 ≤ ‖B x x‖) (f : StrongDual 𝕜 H) :
    ∃! z : H, ∀ x : H, f x = B x z := by
  let σ := InnerProductSpace.toDual 𝕜 H
  let ℓ : H → StrongDual 𝕜 H := fun y =>
    LinearMap.mkContinuous
      { toFun := fun x => B x y
        map_add' := fun x₁ x₂ => by simp
        map_smul' := fun a x => by simp }
      (‖B‖ * ‖y‖)
      (fun x => by
        calc
          ‖B x y‖ ≤ ‖B x‖ * ‖y‖ := (B x).le_opNorm y
          _ ≤ ‖B‖ * ‖x‖ * ‖y‖ := mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y)
          _ = ‖B‖ * ‖y‖ * ‖x‖ := by ring)
  have hℓ_add : ∀ y₁ y₂ : H, ℓ (y₁ + y₂) = ℓ y₁ + ℓ y₂ := by
    intro y₁ y₂
    ext x
    simp [ℓ, map_add]
  have hℓ_smul : ∀ (a : 𝕜) (y : H), ℓ (a • y) = starRingEnd 𝕜 a • ℓ y := by
    intro a y
    ext x
    simp [ℓ, map_smulₛₗ, smul_eq_mul]
  let T_lin : H →ₗ[𝕜] H :=
    { toFun := fun y => σ.symm (ℓ y)
      map_add' := fun y₁ y₂ => by rw [hℓ_add, map_add]
      map_smul' := fun a y => by
        rw [hℓ_smul, map_smulₛₗ, starRingEnd_self_apply, RingHom.id_apply] }
  let T : H →L[𝕜] H :=
    T_lin.mkContinuous ‖B‖ fun y => by
      simp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk, σ.symm.norm_map]
      exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hT_inner : ∀ x y : H, ⟪T y, x⟫_𝕜 = B x y := fun x y =>
    InnerProductSpace.toDual_symm_apply
  have hT_bij : Function.Bijective T := by
    rw [← ContinuousLinearMap.isUnit_iff_bijective]
    exact ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map T
      (c := ⟨c, hc.le⟩) (by exact_mod_cast hc) fun x => by
        change ‖x‖ ^ 2 * c ≤ ‖⟪T x, x⟫_𝕜‖
        rw [mul_comm, hT_inner]
        exact hcoer x
  obtain ⟨z, hz⟩ := hT_bij.2 (σ.symm f)
  have hz_sol : ∀ x : H, f x = B x z := by
    intro x
    calc
      f x = ⟪σ.symm f, x⟫_𝕜 := InnerProductSpace.toDual_symm_apply.symm
      _ = ⟪T z, x⟫_𝕜 := by rw [hz]
      _ = B x z := hT_inner x z
  refine ⟨z, hz_sol, fun z' hz' => hT_bij.1 ?_⟩
  refine ext_inner_right 𝕜 fun x => ?_
  rw [hT_inner, hT_inner, ← hz' x, hz_sol x]

/-! ### Corollary 6.4.9: Isometric isomorphism to `L²(0, 1)` -/

/-- Every infinite-dimensional separable Hilbert space admits a Hilbert basis indexed by `ℕ`
(without restricting the universe of `E`). -/
private theorem exists_nat_hilbertBasis
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hE : ¬ FiniteDimensional 𝕜 E) :
    Nonempty (HilbertBasis ℕ 𝕜 E) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis 𝕜 E
  have hon : Orthonormal 𝕜 ((↑) : w → E) := hb ▸ b.orthonormal
  have hcount : Countable w := (countable_of_orthonormal_set hon).to_subtype
  have hinf : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have := hfin
    apply hE
    have hspan : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range b)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range b)
    have hcl : IsClosed (Submodule.span 𝕜 (Set.range b) : Set E) :=
      Submodule.closed_of_finiteDimensional _
    have htop : Submodule.span 𝕜 (Set.range b) = ⊤ := by
      have hd := b.dense_span
      rwa [hcl.submodule_topologicalClosure_eq] at hd
    rw [htop] at hspan
    exact LinearEquiv.finiteDimensional (Submodule.topEquiv (R := 𝕜) (M := E))
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ w) := nonempty_equiv_of_countable
  refine ⟨HilbertBasis.mk (b.orthonormal.comp σ σ.injective) ?_⟩
  have hr : Set.range (⇑b ∘ ⇑σ) = Set.range b := σ.surjective.range_comp b
  rw [hr]
  exact b.dense_span.ge

/-- The Hilbert space `L²((0, 1); 𝕜)` is infinite-dimensional over `𝕜`, witnessed by the pairwise
orthogonal indicators of `(1 / (n + 2), 1 / (n + 1)) ⊆ (0, 1)`. -/
private theorem not_finiteDimensional_L2_Ioo (𝕜 : Type*) [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜
        (MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hμ_fin : MeasureTheory.IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  let s : ℕ → Set ℝ := fun n => Set.Ioo (1 / (n + 2 : ℝ)) (1 / (n + 1 : ℝ))
  have hs_sub : ∀ n : ℕ, s n ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro n x hx
    refine ⟨lt_trans (by positivity) hx.1, hx.2.trans_le ?_⟩
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hs_meas : ∀ n : ℕ, MeasurableSet (s n) := fun _ => measurableSet_Ioo
  have hs_ne_top : ∀ n : ℕ, μ (s n) ≠ ⊤ := fun n => MeasureTheory.measure_ne_top μ (s n)
  let v : ℕ → MeasureTheory.Lp 𝕜 2 μ :=
    fun n => MeasureTheory.indicatorConstLp 2 (hs_meas n) (hs_ne_top n) (1 : 𝕜)
  have hv_ortho : ∀ {m n : ℕ}, m ≠ n → ⟪v m, v n⟫_𝕜 = 0 := by
    intro m n hmn
    have hdisj : s m ∩ s n = ∅ := by
      ext x
      simp only [s, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hxm1, hxm2⟩ hxn1 hxn2
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hle : (m + 1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hdiv : 1 / (n + 1 : ℝ) ≤ 1 / (m + 2 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · have hle : (n + 1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
        have hdiv : 1 / (m + 1 : ℝ) ≤ 1 / (n + 2 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
    rw [MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one
      (hs_meas m) (hs_meas n) (hs_ne_top m) (hs_ne_top n), hdisj]
    simp
  have hv_self_ne : ∀ n : ℕ, ⟪v n, v n⟫_𝕜 ≠ 0 := by
    intro n
    rw [MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one
      (hs_meas n) (hs_meas n) (hs_ne_top n) (hs_ne_top n), Set.inter_self]
    have hμ_eq : μ (s n) = ENNReal.ofReal (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by
      rw [MeasureTheory.Measure.restrict_apply (hs_meas n),
        Set.inter_eq_left.mpr (hs_sub n), Real.volume_Ioo]
    have hpos : 0 < 1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ) := by
      refine sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) ?_)
      linarith
    have hreal_pos : 0 < μ.real (s n) := by
      rw [MeasureTheory.measureReal_def, hμ_eq, ENNReal.toReal_ofReal hpos.le]
      exact hpos
    exact_mod_cast hreal_pos.ne'
  have hli : LinearIndependent 𝕜 v := by
    rw [linearIndependent_iff']
    intro F g hsum i hi
    have h0 : ⟪v i, ∑ j ∈ F, g j • v j⟫_𝕜 = 0 := by rw [hsum, inner_zero_right]
    rw [inner_sum] at h0
    have hsingle :
        (∑ j ∈ F, ⟪v i, g j • v j⟫_𝕜) = g i * ⟪v i, v i⟫_𝕜 := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right]
      · intro j _ hji
        rw [inner_smul_right, hv_ortho hji.symm, mul_zero]
      · intro hiF
        exact False.elim (hiF hi)
    rw [hsingle] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hv_self_ne i)
  intro hfd
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

/-- **Friedman, Corollary 6.4.9** (printed p. 216): any infinite-dimensional separable Hilbert space
`H` over `𝕜` (`𝕜 = ℝ` or `ℂ`) is isometrically isomorphic to `L²((0, 1); 𝕜)`.

Infinite-dimensionality is expressed as `¬ FiniteDimensional 𝕜 H` (matching
`nonempty_linearIsometryEquiv_of_separable`), and `L²(0, 1)` is Mathlib's
`MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))`. -/
theorem nonempty_linearIsometryEquiv_L2_Ioo
    {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional 𝕜 H) :
    Nonempty
      (H ≃ₗᵢ[𝕜] MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : ProperSpace 𝕜 := FiniteDimensional.proper_real 𝕜
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (MeasureTheory.Lp 𝕜 2 μ) :=
    MeasureTheory.Lp.SecondCountableTopology
  obtain ⟨bH⟩ := exists_nat_hilbertBasis hH
  obtain ⟨bL2⟩ := exists_nat_hilbertBasis (not_finiteDimensional_L2_Ioo 𝕜)
  exact ⟨bH.repr.trans bL2.repr.symm⟩

end AnalysisBase.FunctionalAnalysis
