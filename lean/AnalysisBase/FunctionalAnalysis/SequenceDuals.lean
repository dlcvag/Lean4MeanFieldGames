/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Annihilator Dimensions, Separability of Sequence Spaces, and the Dual of $c$

This file formalizes results from Chapter 11 (Sections 11.2 and 11.3, pp. 355–360) of Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011):

* `annihilator_finiteDimensional_and_finrank_eq` (Proposition 11.13, p. 355):
  For a closed subspace $M \subset E$ of a Banach space $E$ and its annihilator
  $M^\perp \subset E^*$,
  (a) $\dim M < \infty \iff \operatorname{codim} M^\perp < \infty$, with
      $\dim M = \operatorname{codim} M^\perp$;
  (b) $\operatorname{codim} M < \infty \iff \dim M^\perp < \infty$, with
      $\operatorname{codim} M = \dim M^\perp$.
* `preannihilator_finiteDimensional_and_finrank_eq` (Proposition 11.14, p. 356):
  For a closed subspace $N \subset E^*$ and its preannihilator $N^\perp \subset E$,
  $\dim N < \infty \iff \operatorname{codim} N^\perp < \infty$, with
  $\dim N = \operatorname{codim} N^\perp$; moreover, if $\operatorname{codim} N < \infty$, then
  $\dim N^\perp < \infty$ and $\dim N^\perp \le \operatorname{codim} N$.
* `separableSpace_lp_and_c0_and_c` (Proposition 11.16, p. 358):
  The sequence spaces $\ell^p$ ($1 \le p < \infty$), $c_0$ (sequences converging to $0$), and
  $c$ (convergent sequences) are separable.
* `convergentSequences_strongDual_representation` (Proposition 11.20, p. 359):
  Every continuous linear functional $\varphi \in c^*$ is uniquely represented by a pair
  $(u, l_0) \in \ell^1 \times \mathbb{R}$ via
  $\langle \varphi, x \rangle = \sum_{k=0}^\infty u_k x_k + l_0 \lim_{k \to \infty} x_k$ for all
  $x \in c$, and $\|u\|_{\ell^1} + |l_0| = \|\varphi\|_{c^*}$.
-/

open Filter Set TopologicalSpace
open scoped Topology ENNReal NNReal

namespace AnalysisBase.FunctionalAnalysis

/-! ### Section 11.1–11.2: Dimension and codimension of annihilators and preannihilators -/

/-- **Brezis Proposition 11.3** (p. 349): A normed space $X$ is finite-dimensional if and only if
its strong dual $X^*$ is finite-dimensional, and their `finrank`s agree. -/
theorem finiteDimensional_and_finrank_eq_strongDual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (FiniteDimensional ℝ X ↔ FiniteDimensional ℝ (StrongDual ℝ X)) ∧
      Module.finrank ℝ X = Module.finrank ℝ (StrongDual ℝ X) := by
  have hiff : FiniteDimensional ℝ X ↔ FiniteDimensional ℝ (StrongDual ℝ X) := by
    constructor
    · intro hX
      exact LinearMap.toContinuousLinearMap.finiteDimensional
    · intro hDual
      have hBidual : FiniteDimensional ℝ (StrongDual ℝ (StrongDual ℝ X)) :=
        LinearMap.toContinuousLinearMap.finiteDimensional
      exact FiniteDimensional.of_injective
        (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).toLinearMap
        (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).injective
  refine ⟨hiff, ?_⟩
  by_cases hX : FiniteDimensional ℝ X
  · have hDual : FiniteDimensional ℝ (StrongDual ℝ X) := hiff.mp hX
    rw [← LinearMap.toContinuousLinearMap.finrank_eq, Subspace.dual_finrank_eq]
  · have hDual : ¬ FiniteDimensional ℝ (StrongDual ℝ X) := fun h => hX (hiff.mpr h)
    rw [Module.finrank_of_not_finite hX, Module.finrank_of_not_finite hDual]

/-- When $M \subset E$ is a subspace of a normed space and $M^\perp \subset E^*$ is its
annihilator, the quotient $E^* / M^\perp$ is linearly equivalent to $M^*$. -/
noncomputable def strongDualQuotAnnihilatorLinearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Submodule ℝ E) (Mperp : Submodule ℝ (StrongDual ℝ E))
    (hMperp : ∀ f : StrongDual ℝ E, f ∈ Mperp ↔ ∀ x ∈ M, f x = 0) :
    (StrongDual ℝ E ⧸ Mperp) ≃ₗ[ℝ] StrongDual ℝ M := by
  let R : StrongDual ℝ E →ₗ[ℝ] StrongDual ℝ M :=
    { toFun := fun f => f.comp M.subtypeL
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl }
  have hker : Mperp = LinearMap.ker R := by
    ext f
    rw [hMperp f, LinearMap.mem_ker]
    constructor
    · intro hf
      ext ⟨x, hx⟩
      exact hf x hx
    · intro hf x hx
      exact DFunLike.congr_fun hf ⟨x, hx⟩
  have hsurj : Function.Surjective R := by
    intro g
    obtain ⟨f, hfg, -⟩ := exists_extension_norm_eq M g
    refine ⟨f, ?_⟩
    ext x
    exact hfg x
  exact (Submodule.quotEquivOfEq Mperp (LinearMap.ker R) hker).trans
    (R.quotKerEquivOfSurjective hsurj)

/-- When $M \subset E$ is a closed subspace of a normed space and $M^\perp \subset E^*$ is its
annihilator, the strong dual $(E / M)^*$ is linearly equivalent to $M^\perp$. -/
noncomputable def strongDualQuotientLinearEquivAnnihilator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Submodule ℝ E) (hM : IsClosed (M : Set E))
    (Mperp : Submodule ℝ (StrongDual ℝ E))
    (hMperp : ∀ f : StrongDual ℝ E, f ∈ Mperp ↔ ∀ x ∈ M, f x = 0) :
    haveI : IsClosed (M : Set E) := hM
    StrongDual ℝ (E ⧸ M) ≃ₗ[ℝ] Mperp := by
  letI : IsClosed (M : Set E) := hM
  let mkQCLM : E →L[ℝ] E ⧸ M :=
    M.mkQ.mkContinuous 1 fun x => by
      change ‖(Submodule.Quotient.mk x : E ⧸ M)‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using Submodule.Quotient.norm_mk_le M x
  let L : StrongDual ℝ (E ⧸ M) →ₗ[ℝ] Mperp :=
    { toFun := fun g =>
        ⟨g.comp mkQCLM, (hMperp (g.comp mkQCLM)).mpr fun x hx => by
          change g (Submodule.Quotient.mk x) = 0
          rw [(Submodule.Quotient.mk_eq_zero M).mpr hx]
          exact map_zero g⟩
      map_add' := fun g₁ g₂ => by ext x; rfl
      map_smul' := fun c g => by ext x; rfl }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro g₁ g₂ hg
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective M q
    exact DFunLike.congr_fun (congrArg Subtype.val hg) x
  · rintro ⟨f, hf⟩
    have hfM : M ≤ LinearMap.ker (f : E →ₗ[ℝ] ℝ) := fun x hx => (hMperp f).mp hf x hx
    let g₀ : (E ⧸ M) →ₗ[ℝ] ℝ := M.liftQ (f : E →ₗ[ℝ] ℝ) hfM
    have hg₀ : ∀ q : E ⧸ M, ‖g₀ q‖ ≤ ‖f‖ * ‖q‖ := by
      intro q
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hδ : 0 < ε / (‖f‖ + 1) := div_pos hε (by positivity)
      obtain ⟨x, rfl, hx⟩ := Submodule.Quotient.norm_mk_lt q hδ
      have hfx : ‖g₀ (Submodule.Quotient.mk x)‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      have h1 : ‖f‖ * ‖x‖ ≤ ‖f‖ * (‖(Submodule.Quotient.mk x : E ⧸ M)‖ + ε / (‖f‖ + 1)) :=
        mul_le_mul_of_nonneg_left hx.le (norm_nonneg f)
      have h2 : ‖f‖ * (ε / (‖f‖ + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith
      linarith
    refine ⟨g₀.mkContinuous ‖f‖ hg₀, ?_⟩
    ext x
    rfl

/-- **Brezis Proposition 11.13** (p. 355): Let $E$ be a Banach space, $M \subset E$ a closed
subspace, and $M^\perp \subset E^*$ its annihilator. Then:
(a) $\dim M < \infty \iff \operatorname{codim} M^\perp < \infty$, and
    $\dim M = \operatorname{codim} M^\perp$;
(b) $\operatorname{codim} M < \infty \iff \dim M^\perp < \infty$, and
    $\operatorname{codim} M = \dim M^\perp$. -/
theorem annihilator_finiteDimensional_and_finrank_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (M : Submodule ℝ E) (hM : IsClosed (M : Set E))
    (Mperp : Submodule ℝ (StrongDual ℝ E))
    (hMperp : ∀ f : StrongDual ℝ E, f ∈ Mperp ↔ ∀ x ∈ M, f x = 0) :
    ((FiniteDimensional ℝ M ↔ FiniteDimensional ℝ (StrongDual ℝ E ⧸ Mperp)) ∧
      Module.finrank ℝ M = Module.finrank ℝ (StrongDual ℝ E ⧸ Mperp)) ∧
    ((FiniteDimensional ℝ (E ⧸ M) ↔ FiniteDimensional ℝ Mperp) ∧
      Module.finrank ℝ (E ⧸ M) = Module.finrank ℝ Mperp) := by
  have : IsClosed (M : Set E) := hM
  let e₁ := strongDualQuotAnnihilatorLinearEquiv M Mperp hMperp
  let e₂ := strongDualQuotientLinearEquivAnnihilator M hM Mperp hMperp
  have hM_dual := finiteDimensional_and_finrank_eq_strongDual (X := M)
  have hQ_dual := finiteDimensional_and_finrank_eq_strongDual (X := E ⧸ M)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact hM_dual.1.trans ⟨fun _ => e₁.symm.finiteDimensional, fun _ => e₁.finiteDimensional⟩
  · exact hM_dual.2.trans e₁.symm.finrank_eq
  · exact hQ_dual.1.trans ⟨fun _ => e₂.finiteDimensional, fun _ => e₂.symm.finiteDimensional⟩
  · exact hQ_dual.2.trans e₂.finrank_eq

/-- **Brezis Proposition 11.14** (p. 356): Let $E$ be a Banach space, $N \subset E^*$ a closed
subspace of the strong dual, and $N^\perp \subset E$ its preannihilator. Then
$\dim N < \infty \iff \operatorname{codim} N^\perp < \infty$ and
$\dim N = \operatorname{codim} N^\perp$. Moreover, if $\operatorname{codim} N < \infty$, then
$\dim N^\perp < \infty$ and $\dim N^\perp \le \operatorname{codim} N$. -/
theorem preannihilator_finiteDimensional_and_finrank_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (N : Submodule ℝ (StrongDual ℝ E)) (hN : IsClosed (N : Set (StrongDual ℝ E)))
    (Nperp : Submodule ℝ E)
    (hNperp : ∀ x : E, x ∈ Nperp ↔ ∀ f ∈ N, f x = 0) :
    ((FiniteDimensional ℝ N ↔ FiniteDimensional ℝ (E ⧸ Nperp)) ∧
      Module.finrank ℝ N = Module.finrank ℝ (E ⧸ Nperp)) ∧
    (FiniteDimensional ℝ (StrongDual ℝ E ⧸ N) →
      FiniteDimensional ℝ Nperp ∧
        Module.finrank ℝ Nperp ≤ Module.finrank ℝ (StrongDual ℝ E ⧸ N)) := by
  have _ := hN
  let evalQ : E →ₗ[ℝ] Module.Dual ℝ N :=
    { toFun := fun x =>
        { toFun := fun f => f.1 x
          map_add' := fun f g => rfl
          map_smul' := fun c f => rfl }
      map_add' := fun x y => by ext f; exact map_add f.1 x y
      map_smul' := fun c x => by ext f; exact map_smul f.1 c x }
  have hker_evalQ : Nperp = LinearMap.ker evalQ := by
    ext x
    rw [hNperp x, LinearMap.mem_ker]
    constructor
    · intro hx
      ext ⟨f, hf⟩
      exact hx f hf
    · intro hx f hf
      exact DFunLike.congr_fun hx ⟨f, hf⟩
  let Φ : (E ⧸ Nperp) →ₗ[ℝ] Module.Dual ℝ N :=
    Nperp.liftQ evalQ (le_of_eq hker_evalQ)
  have hΦ_inj : Function.Injective Φ :=
    LinearMap.ker_eq_bot.mp (by
      rw [Submodule.ker_liftQ, ← hker_evalQ, Submodule.mkQ_map_self])
  let Ψ : N →ₗ[ℝ] Module.Dual ℝ (E ⧸ Nperp) :=
    { toFun := fun f =>
        Nperp.liftQ (f.1 : E →ₗ[ℝ] ℝ) (fun x hx => (hNperp x).mp hx f.1 f.2)
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl }
  have hΨ_inj : Function.Injective Ψ := by
    intro f g hfg
    ext x
    exact DFunLike.congr_fun hfg (Submodule.Quotient.mk x)
  have hiff : FiniteDimensional ℝ N ↔ FiniteDimensional ℝ (E ⧸ Nperp) := by
    constructor
    · intro hN_fin
      exact FiniteDimensional.of_injective Φ hΦ_inj
    · intro hQ_fin
      exact FiniteDimensional.of_injective Ψ hΨ_inj
  have hfinrank : Module.finrank ℝ N = Module.finrank ℝ (E ⧸ Nperp) := by
    by_cases hN_fin : FiniteDimensional ℝ N
    · have hQ_fin : FiniteDimensional ℝ (E ⧸ Nperp) := hiff.mp hN_fin
      have hle₁ : Module.finrank ℝ (E ⧸ Nperp) ≤ Module.finrank ℝ N := by
        calc
          Module.finrank ℝ (E ⧸ Nperp) ≤ Module.finrank ℝ (Module.Dual ℝ N) :=
            LinearMap.finrank_le_finrank_of_injective hΦ_inj
          _ = Module.finrank ℝ N := Subspace.dual_finrank_eq
      have hle₂ : Module.finrank ℝ N ≤ Module.finrank ℝ (E ⧸ Nperp) := by
        calc
          Module.finrank ℝ N ≤ Module.finrank ℝ (Module.Dual ℝ (E ⧸ Nperp)) :=
            LinearMap.finrank_le_finrank_of_injective hΨ_inj
          _ = Module.finrank ℝ (E ⧸ Nperp) := Subspace.dual_finrank_eq
      exact le_antisymm hle₂ hle₁
    · have hQ_fin : ¬ FiniteDimensional ℝ (E ⧸ Nperp) := fun h => hN_fin (hiff.mpr h)
      rw [Module.finrank_of_not_finite hN_fin, Module.finrank_of_not_finite hQ_fin]
  refine ⟨⟨hiff, hfinrank⟩, ?_⟩
  intro hQN_fin
  let Ω : Nperp →ₗ[ℝ] Module.Dual ℝ (StrongDual ℝ E ⧸ N) :=
    { toFun := fun x =>
        N.liftQ ((NormedSpace.inclusionInDoubleDualLi ℝ (E := E) x.1 :
          StrongDual ℝ (StrongDual ℝ E)) : StrongDual ℝ E →ₗ[ℝ] ℝ)
          (fun f hf => (hNperp x.1).mp x.2 f hf)
      map_add' := fun x y => by
        ext f
        exact map_add f x.1 y.1
      map_smul' := fun c x => by
        ext f
        exact map_smul f c x.1 }
  have hΩ_inj : Function.Injective Ω := by
    intro x y hxy
    ext1
    apply (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).injective
    ext f
    exact DFunLike.congr_fun hxy (Submodule.Quotient.mk f)
  have hNperp_fin : FiniteDimensional ℝ Nperp :=
    FiniteDimensional.of_injective Ω hΩ_inj
  have hNperp_le : Module.finrank ℝ Nperp ≤ Module.finrank ℝ (StrongDual ℝ E ⧸ N) := by
    calc
      Module.finrank ℝ Nperp ≤ Module.finrank ℝ (Module.Dual ℝ (StrongDual ℝ E ⧸ N)) :=
        LinearMap.finrank_le_finrank_of_injective hΩ_inj
      _ = Module.finrank ℝ (StrongDual ℝ E ⧸ N) := Subspace.dual_finrank_eq
  exact ⟨hNperp_fin, hNperp_le⟩

/-! ### Section 11.3: Separability of $\ell^p$, $c_0$, and $c$, and the dual of $c$ -/

/-- For $1 \le p < \infty$, the sequence space $\ell^p(\mathbb{N}, \mathbb{R})$ is separable. -/
theorem separableSpace_lp_nat
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) p) := by
  let Φ : ∀ n : ℕ, (Fin n → ℝ) → lp (fun _ : ℕ => ℝ) p :=
    fun n g => ∑ k : Fin n, lp.single p k.val (g k)
  have hΦ_cont : ∀ n : ℕ, Continuous (Φ n) := fun n =>
    continuous_finsetSum Finset.univ fun k _ =>
      (lp.isometry_single (E := fun _ : ℕ => ℝ) k.val).continuous.comp (continuous_apply k)
  have hsep : IsSeparable (closure (⋃ n : ℕ, Set.range (Φ n))) :=
    (IsSeparable.iUnion fun n => isSeparable_range (hΦ_cont n)).closure
  have huniv : (Set.univ : Set (lp (fun _ : ℕ => ℝ) p)) ⊆ closure (⋃ n : ℕ, Set.range (Φ n)) := by
    intro x _
    have hsum : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, lp.single p k (x k)) atTop (𝓝 x) :=
      (lp.hasSum_single hp x).tendsto_sum_nat
    refine mem_closure_of_tendsto hsum (Eventually.of_forall fun n => ?_)
    refine Set.mem_iUnion.mpr ⟨n, fun k : Fin n => x k.val, ?_⟩
    simpa [Φ] using (Fin.sum_univ_eq_sum_range (fun k => lp.single p k (x k)) n)
  exact isSeparable_univ_iff.mp (hsep.mono huniv)

/-- Every convergent sequence $x \in \ell^\infty(\mathbb{N}, \mathbb{R})$ with
$\lim_{k \to \infty} x_k = l$ is the $\ell^\infty$-norm limit of its finite-rank truncations
$l \cdot \mathbf{1} + \sum_{k < n} (x_k - l) e^{(k)}$. -/
theorem tendsto_lp_top_truncation_of_tendsto
    {x : lp (fun _ : ℕ => ℝ) ⊤} {l : ℝ}
    (hx : Tendsto (fun n : ℕ => x n) atTop (𝓝 l)) :
    Tendsto
      (fun n : ℕ =>
        l • (1 : lp (fun _ : ℕ => ℝ) ⊤) +
          ∑ k ∈ Finset.range n, lp.single ⊤ k (x k - l))
      atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hx) (ε / 2) hε2
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  let y : lp (fun _ : ℕ => ℝ) ⊤ :=
    l • (1 : lp (fun _ : ℕ => ℝ) ⊤) + ∑ k ∈ Finset.range n, lp.single ⊤ k (x k - l)
  have hle : ‖y - x‖ ≤ ε / 2 := by
    refine lp.norm_le_of_forall_le hε2.le fun m => ?_
    change ‖(l • (1 : lp (fun _ : ℕ => ℝ) ⊤) +
      ∑ k ∈ Finset.range n, lp.single ⊤ k (x k - l)) m - x m‖ ≤ ε / 2
    simp only [lp.coeFn_add, lp.coeFn_smul, lp.infty_coeFn_one, lp.coeFn_sum, lp.coeFn_single,
      Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply,
      Finset.sum_pi_single]
    by_cases hmn : m < n
    · have hm : m ∈ Finset.range n := Finset.mem_range.mpr hmn
      simp [hm, hε2.le]
    · have hm : m ∉ Finset.range n := Finset.mem_range.not.mpr hmn
      simp only [hm, ↓reduceIte, add_zero]
      have hmN : N ≤ m := le_trans hn (not_lt.mp hmn)
      have hdist := hN m hmN
      rw [Real.dist_eq, abs_sub_comm] at hdist
      simpa [Real.norm_eq_abs] using hdist.le
  exact lt_of_le_of_lt hle (half_lt_self hε)

/-- **Brezis Proposition 11.16** (p. 358): The sequence spaces $\ell^p$ ($1 \le p < \infty$),
$c_0$ (sequences converging to $0$), and $c$ (convergent sequences) are separable. -/
theorem separableSpace_lp_and_c0_and_c
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) p) ∧
      TopologicalSpace.SeparableSpace
        {x : lp (fun _ : ℕ => ℝ) ⊤ // Tendsto (fun n : ℕ => x n) atTop (𝓝 0)} ∧
      TopologicalSpace.SeparableSpace
        {x : lp (fun _ : ℕ => ℝ) ⊤ // ∃ l : ℝ, Tendsto (fun n : ℕ => x n) atTop (𝓝 l)} := by
  let Ψ : ∀ n : ℕ, ((Fin n → ℝ) × ℝ) → lp (fun _ : ℕ => ℝ) ⊤ :=
    fun n gl =>
      gl.2 • (1 : lp (fun _ : ℕ => ℝ) ⊤) +
        ∑ k : Fin n, lp.single ⊤ k.val (gl.1 k)
  have hΨ_cont : ∀ n : ℕ, Continuous (Ψ n) := fun n =>
    (continuous_snd.smul continuous_const).add
      (continuous_finsetSum Finset.univ fun k _ =>
        (lp.isometry_single (E := fun _ : ℕ => ℝ) k.val).continuous.comp
          ((continuous_apply k).comp continuous_fst))
  have hsep_closure : IsSeparable (closure (⋃ n : ℕ, Set.range (Ψ n))) :=
    (IsSeparable.iUnion fun n => isSeparable_range (hΨ_cont n)).closure
  have hc_sub :
      {x : lp (fun _ : ℕ => ℝ) ⊤ | ∃ l : ℝ, Tendsto (fun n : ℕ => x n) atTop (𝓝 l)} ⊆
        closure (⋃ n : ℕ, Set.range (Ψ n)) := by
    rintro x ⟨l, hxl⟩
    refine mem_closure_of_tendsto (tendsto_lp_top_truncation_of_tendsto hxl)
      (Eventually.of_forall fun n => ?_)
    refine Set.mem_iUnion.mpr ⟨n, (fun k : Fin n => x k.val - l, l), ?_⟩
    simpa [Ψ] using congrArg (l • (1 : lp (fun _ : ℕ => ℝ) ⊤) + ·)
      (Fin.sum_univ_eq_sum_range (fun k => lp.single ⊤ k (x k - l)) n)
  have hc0_sub :
      {x : lp (fun _ : ℕ => ℝ) ⊤ | Tendsto (fun n : ℕ => x n) atTop (𝓝 0)} ⊆
        closure (⋃ n : ℕ, Set.range (Ψ n)) :=
    fun x hx => hc_sub ⟨0, hx⟩
  exact ⟨separableSpace_lp_nat p hp,
    (hsep_closure.mono hc0_sub).separableSpace,
    (hsep_closure.mono hc_sub).separableSpace⟩

/-- **Brezis Proposition 11.20** (p. 359): Let $C \subset \ell^\infty(\mathbb{N}, \mathbb{R})$ be
the subspace of convergent sequences. Given any $\varphi \in C^*$, there exist a unique
$u \in \ell^1(\mathbb{N}, \mathbb{R})$ and a unique $l_0 \in \mathbb{R}$ such that
$$\langle \varphi, x \rangle = \sum_{k=0}^\infty u_k x_k + l_0 \lim_{k \to \infty} x_k$$
for all $x \in C$, and furthermore $\|u\|_{\ell^1} + |l_0| = \|\varphi\|_{C^*}$. -/
theorem convergentSequences_strongDual_representation
    (C : Submodule ℝ (lp (fun _ : ℕ => ℝ) ⊤))
    (hC : ∀ x : lp (fun _ : ℕ => ℝ) ⊤,
      x ∈ C ↔ ∃ l : ℝ, Tendsto (fun n : ℕ => x n) atTop (𝓝 l))
    (φ : StrongDual ℝ C) :
    ∃ u : lp (fun _ : ℕ => ℝ) 1, ∃ l₀ : ℝ,
      (∀ (x : C) (l : ℝ),
        Tendsto (fun n : ℕ => (x : lp (fun _ : ℕ => ℝ) ⊤) n) atTop (𝓝 l) →
        φ x = (∑' k : ℕ, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k) + l₀ * l) ∧
      ‖u‖ + |l₀| = ‖φ‖ ∧
      ∀ (u' : lp (fun _ : ℕ => ℝ) 1) (l₀' : ℝ),
        (∀ (x : C) (l : ℝ),
          Tendsto (fun n : ℕ => (x : lp (fun _ : ℕ => ℝ) ⊤) n) atTop (𝓝 l) →
          φ x = (∑' k : ℕ, u' k * (x : lp (fun _ : ℕ => ℝ) ⊤) k) + l₀' * l) →
        u' = u ∧ l₀' = l₀ := by
  have he_tendsto : ∀ n : ℕ, Tendsto (fun k : ℕ => (lp.single ⊤ n (1 : ℝ) :
      lp (fun _ : ℕ => ℝ) ⊤) k) atTop (𝓝 0) := by
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n] with k hk
    exact (lp.single_apply_ne (E := fun _ : ℕ => ℝ) ⊤ n (1 : ℝ) hk.ne').symm
  have he_mem : ∀ n : ℕ, (lp.single ⊤ n (1 : ℝ) : lp (fun _ : ℕ => ℝ) ⊤) ∈ C :=
    fun n => (hC _).mpr ⟨0, he_tendsto n⟩
  have hone_tendsto : Tendsto (fun k : ℕ => ((1 : lp (fun _ : ℕ => ℝ) ⊤) k)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have hone_mem : (1 : lp (fun _ : ℕ => ℝ) ⊤) ∈ C :=
    (hC _).mpr ⟨1, hone_tendsto⟩
  let eC : ℕ → C := fun n => ⟨lp.single ⊤ n (1 : ℝ), he_mem n⟩
  let oneC : C := ⟨1, hone_mem⟩
  let u_seq : ℕ → ℝ := fun n => φ (eC n)
  let sgn : ℝ → ℝ := fun t => if 0 ≤ t then 1 else -1
  have hsgn_mul : ∀ t : ℝ, sgn t * t = |t| := by
    intro t
    dsimp [sgn]
    split_ifs with ht
    · rw [one_mul, abs_of_nonneg ht]
    · rw [neg_one_mul, abs_of_neg (not_le.mp ht)]
  have hsgn_abs : ∀ t : ℝ, |sgn t| = 1 := by
    intro t
    dsimp [sgn]
    split_ifs <;> norm_num
  have hu_sum_le : ∀ s : Finset ℕ, ∑ k ∈ s, ‖u_seq k‖ ^ (1 : ℝ≥0∞).toReal ≤ ‖φ‖ := by
    intro s
    let zC : C := ∑ k ∈ s, sgn (u_seq k) • eC k
    have hz_coe : (zC : lp (fun _ : ℕ => ℝ) ⊤) =
        ∑ k ∈ s, sgn (u_seq k) • lp.single ⊤ k (1 : ℝ) := by
      simp [zC, eC]
    have hz_norm : ‖zC‖ ≤ 1 := by
      rw [← Submodule.norm_coe, hz_coe]
      refine lp.norm_le_of_forall_le zero_le_one fun m => ?_
      simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_single, Finset.sum_apply,
         ← Pi.single_smul', smul_eq_mul, mul_one, Finset.sum_pi_single]
      by_cases hm : m ∈ s
      · simp [hm, Real.norm_eq_abs, hsgn_abs]
      · simp [hm]
    have hφz : ∑ k ∈ s, ‖u_seq k‖ ^ (1 : ℝ≥0∞).toReal = φ zC := by
      simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, ← hsgn_mul]
      simp [zC, map_sum, map_smul, smul_eq_mul, u_seq]
    rw [hφz]
    calc
      φ zC ≤ ‖φ zC‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖zC‖ := φ.le_opNorm zC
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hz_norm (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _
  have hu_mem : Memℓp u_seq 1 := memℓp_gen' hu_sum_le
  let u : lp (fun _ : ℕ => ℝ) 1 := ⟨u_seq, hu_mem⟩
  have hu_summable : Summable (fun k : ℕ => ‖u k‖) := by
    simpa using hu_mem.summable zero_lt_one
  have hu_summable_real : Summable (fun k : ℕ => u k) := hu_summable.of_norm
  let l₀ : ℝ := φ oneC - ∑' k : ℕ, u k
  have hmul_summable : ∀ x : lp (fun _ : ℕ => ℝ) ⊤, Summable (fun k : ℕ => u k * x k) := by
    intro x
    refine Summable.of_norm_bounded (hu_summable.mul_right ‖x‖) fun k => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x k) (norm_nonneg _)
  have hrep : ∀ (x : C) (l : ℝ),
      Tendsto (fun n : ℕ => (x : lp (fun _ : ℕ => ℝ) ⊤) n) atTop (𝓝 l) →
      φ x = (∑' k : ℕ, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k) + l₀ * l := by
    intro x l hxl
    let yC : ℕ → C := fun n =>
      l • oneC + ∑ k ∈ Finset.range n, ((x : lp (fun _ : ℕ => ℝ) ⊤) k - l) • eC k
    have hy_tendsto : Tendsto yC atTop (𝓝 x) := by
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      refine (tendsto_lp_top_truncation_of_tendsto hxl).congr fun n => ?_
      simp only [Function.comp_apply, yC, oneC, eC]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    have hφ_lim : Tendsto (fun n : ℕ => φ (yC n)) atTop (𝓝 (φ x)) :=
      (φ.continuous.tendsto x).comp hy_tendsto
    have hφ_eq : ∀ n : ℕ, φ (yC n) =
        l * (φ oneC - ∑ k ∈ Finset.range n, u k) +
          ∑ k ∈ Finset.range n, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k := by
      intro n
      simp only [yC, map_add, map_smul, map_sum, smul_eq_mul]
      have h1 : ∑ k ∈ Finset.range n, ((x : lp (fun _ : ℕ => ℝ) ⊤) k - l) * φ (eC k) =
          (∑ k ∈ Finset.range n, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k) -
            l * ∑ k ∈ Finset.range n, u k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        change ((x : lp (fun _ : ℕ => ℝ) ⊤) k - l) * u k =
          u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k - l * u k
        ring
      rw [h1]
      ring
    have hφ_lim' : Tendsto (fun n : ℕ => φ (yC n)) atTop
        (𝓝 ((∑' k : ℕ, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k) + l₀ * l)) := by
      simp_rw [hφ_eq]
      have hsum1 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, u k) atTop (𝓝 (∑' k : ℕ, u k)) :=
        hu_summable_real.hasSum.tendsto_sum_nat
      have hsum2 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k)
          atTop (𝓝 (∑' k : ℕ, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k)) :=
        (hmul_summable x.1).hasSum.tendsto_sum_nat
      have h3 : Tendsto
          (fun n : ℕ => l * (φ oneC - ∑ k ∈ Finset.range n, u k) +
            ∑ k ∈ Finset.range n, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k)
          atTop
          (𝓝 (l * (φ oneC - ∑' k : ℕ, u k) +
            ∑' k : ℕ, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k)) :=
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hsum1)).add hsum2
      convert h3 using 2
      dsimp [l₀]
      ring
    exact tendsto_nhds_unique hφ_lim hφ_lim'
  have hnorm_le : ‖φ‖ ≤ ‖u‖ + |l₀| := by
    refine φ.opNorm_le_bound (by positivity) fun x => ?_
    obtain ⟨l, hxl⟩ := (hC x.1).mp x.2
    rw [hrep x l hxl, Real.norm_eq_abs]
    have hl_le : |l| ≤ ‖x‖ := by
      refine le_of_tendsto hxl.abs (Eventually.of_forall fun k => ?_)
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 k
    have htsum_le : |∑' k : ℕ, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k| ≤ ‖u‖ * ‖x‖ := by
      calc
        |∑' k : ℕ, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k|
          = ‖∑' k : ℕ, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k‖ :=
            norm_tsum_le_tsum_norm (hmul_summable x.1).norm
        _ ≤ ∑' k : ℕ, (‖u k‖ * ‖x‖) := by
            refine Summable.tsum_le_tsum (fun k => ?_) (hmul_summable x.1).norm
              (hu_summable.mul_right ‖x‖)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 k) (norm_nonneg _)
        _ = (∑' k : ℕ, ‖u k‖) * ‖x‖ := tsum_mul_right
        _ = ‖u‖ * ‖x‖ := by
            congr 1
            symm
            simpa using lp.norm_rpow_eq_tsum (p := 1) zero_lt_one u
    calc
      |(∑' k : ℕ, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k) + l₀ * l|
        ≤ |∑' k : ℕ, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k| + |l₀ * l| := abs_add_le _ _
      _ = |∑' k : ℕ, u k * (x : lp (fun _ : ℕ => ℝ) ⊤) k| + |l₀| * |l| := by rw [abs_mul]
      _ ≤ ‖u‖ * ‖x‖ + |l₀| * ‖x‖ :=
          add_le_add htsum_le (mul_le_mul_of_nonneg_left hl_le (abs_nonneg l₀))
      _ = (‖u‖ + |l₀|) * ‖x‖ := by ring
  have hle_norm : ‖u‖ + |l₀| ≤ ‖φ‖ := by
    let wC : ℕ → C := fun n =>
      sgn l₀ • oneC + ∑ k ∈ Finset.range n, (sgn (u k) - sgn l₀) • eC k
    have hw_coe : ∀ n : ℕ, (wC n : lp (fun _ : ℕ => ℝ) ⊤) =
        sgn l₀ • (1 : lp (fun _ : ℕ => ℝ) ⊤) +
          ∑ k ∈ Finset.range n, (sgn (u k) - sgn l₀) • lp.single ⊤ k (1 : ℝ) := by
      intro n
      simp [wC, oneC, eC]
    have hw_norm : ∀ n : ℕ, ‖wC n‖ ≤ 1 := by
      intro n
      rw [← Submodule.norm_coe, hw_coe n]
      refine lp.norm_le_of_forall_le zero_le_one fun m => ?_
      simp only [lp.coeFn_add, lp.coeFn_smul, lp.infty_coeFn_one, lp.coeFn_sum, lp.coeFn_single,
        Pi.add_apply, Pi.smul_apply, Pi.one_apply, ← Pi.single_smul', smul_eq_mul, mul_one,
        Finset.sum_apply, Finset.sum_pi_single]
      by_cases hm : m ∈ Finset.range n
      · simp [hm, Real.norm_eq_abs, hsgn_abs]
      · simp [hm, Real.norm_eq_abs, hsgn_abs]
    have hφw_le : ∀ n : ℕ, φ (wC n) ≤ ‖φ‖ := by
      intro n
      calc
        φ (wC n) ≤ ‖φ (wC n)‖ := Real.le_norm_self _
        _ ≤ ‖φ‖ * ‖wC n‖ := φ.le_opNorm (wC n)
        _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (hw_norm n) (norm_nonneg φ)
        _ = ‖φ‖ := mul_one _
    have hφw_eq : ∀ n : ℕ, φ (wC n) =
        (∑ k ∈ Finset.range n, ‖u k‖) + sgn l₀ * (φ oneC - ∑ k ∈ Finset.range n, u k) := by
      intro n
      simp only [wC, map_add, map_smul, map_sum, smul_eq_mul]
      have h1 : ∑ k ∈ Finset.range n, (sgn (u k) - sgn l₀) * φ (eC k) =
          (∑ k ∈ Finset.range n, ‖u k‖) - sgn l₀ * ∑ k ∈ Finset.range n, u k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        change (sgn (u k) - sgn l₀) * u k = ‖u k‖ - sgn l₀ * u k
        rw [sub_mul, hsgn_mul, Real.norm_eq_abs]
      rw [h1]
      ring
    have hφw_tendsto : Tendsto (fun n : ℕ => φ (wC n)) atTop (𝓝 (‖u‖ + |l₀|)) := by
      simp_rw [hφw_eq]
      have hsum_norm : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, ‖u k‖) atTop (𝓝 ‖u‖) := by
        have h := lp.norm_rpow_eq_tsum (p := 1) zero_lt_one u
        simp only [ENNReal.toReal_one, Real.rpow_one] at h
        rw [h]
        exact hu_summable.hasSum.tendsto_sum_nat
      have hsum_real : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, u k) atTop
          (𝓝 (∑' k : ℕ, u k)) :=
        hu_summable_real.hasSum.tendsto_sum_nat
      have h2 : Tendsto
          (fun n : ℕ => (∑ k ∈ Finset.range n, ‖u k‖) +
            sgn l₀ * (φ oneC - ∑ k ∈ Finset.range n, u k))
          atTop
          (𝓝 (‖u‖ + sgn l₀ * (φ oneC - ∑' k : ℕ, u k))) :=
        hsum_norm.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hsum_real))
      convert h2 using 2
      rw [← hsgn_mul l₀]
    exact le_of_tendsto hφw_tendsto (Eventually.of_forall hφw_le)
  refine ⟨u, l₀, hrep, le_antisymm hle_norm hnorm_le, ?_⟩
  intro u' l₀' hrep'
  have hu'_eq : u' = u := by
    ext n
    have h1 := hrep' (eC n) 0 (he_tendsto n)
    have h2 : (∑' k : ℕ, u' k * (eC n : lp (fun _ : ℕ => ℝ) ⊤) k) = u' n := by
      rw [tsum_eq_single n]
      · simp [eC]
      · intro k hkn
        have hk0 : (eC n : lp (fun _ : ℕ => ℝ) ⊤) k = 0 :=
          lp.single_apply_ne (E := fun _ : ℕ => ℝ) ⊤ n (1 : ℝ) hkn
        rw [hk0, mul_zero]
    rw [h2, mul_zero, add_zero] at h1
    exact h1.symm
  subst hu'_eq
  refine ⟨rfl, ?_⟩
  have h1 := hrep oneC 1 hone_tendsto
  have h2 := hrep' oneC 1 hone_tendsto
  linarith

end AnalysisBase.FunctionalAnalysis
