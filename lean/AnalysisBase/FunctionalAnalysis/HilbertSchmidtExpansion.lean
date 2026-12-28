/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel

/-!
# The Hilbert–Schmidt Eigenfunction Expansion Theorem

Following Friedman, *Foundations of Modern Analysis* (`friedmanFoundationsModernAnalysis1982`,
Section 6.9, Theorem 6.9.1, printed pp. 238–239), let `(X, μ)` be a `σ`-finite measure space, let
`𝕜` be `ℝ` or `ℂ` (`[RCLike 𝕜]`), and let `K : X × X → 𝕜` be a Hermitian-symmetric
square-integrable kernel (`MemLp K 2 (μ.prod μ)` and `K =ᵐ[μ.prod μ] fun p => conj (K p.swap)`)
satisfying the uniform section bound (Friedman's eq. (6.9.2))
`∀ x, MemLp (fun y => K (x, y)) 2 μ` and `∃ C : ℝ, ∀ x, ∫ y, ‖K (x, y)‖ ^ 2 ∂μ ≤ C`.
Let `A = hilbertSchmidtOperator μ μ K hK` be the associated compact self-adjoint integral operator
on `Lp 𝕜 2 μ`.

This file proves:

* `hilbertSchmidt_expansion_of_hilbertBasis`: given *any* Hilbert basis `b` of `Lp 𝕜 2 μ`
  consisting of eigenvectors of `A` with real eigenvalues `μ_eig`, and any family of pointwise
  eigenfunctions `φ` on `{i // μ_eig i ≠ 0}` representing `b i` and satisfying
  `∫ y, K (x, y) * φ i y ∂μ = (μ_eig i : 𝕜) * φ i x` for every `x : X`, for every `g ∈ L²(μ)` with
  `f = A g` and `c i = ⟪b i, f⟫_𝕜` (Friedman's `(f, φ_i)`), the series `∑ i, c i * φ i x`
  converges absolutely and uniformly on `X` (with uniform convergence of `∑ i, ‖c i * φ i x‖`),
  converges in `L²(μ)` to `f`, and its uniform limit `x ↦ ∑' i, c i * φ i x` agrees `μ`-almost
  everywhere with `f` and with `x ↦ ∫ y, K (x, y) * g y ∂μ`.
* `hilbertSchmidt_expansion` (**Friedman Theorem 6.9.1, p. 238**): constructs the sequence of
  orthonormal eigenfunctions `φ_m` corresponding to the non-zero eigenvalues `λ_m` (indexed by
  `S = {0, ..., N - 1}` when finite or `S = ℕ` when infinite, arranged so that
  `|λ_m| ≥ |λ_{m+1}|`) satisfying the pointwise integral eigenvalue equation everywhere on `X`,
  and establishes uniform and absolute convergence of `∑ c_m φ_m` on `X` to a representative of
  `f = A g` (along with convergence in `L²(μ)`).
* `hilbertSchmidt_expansion_continuous`: when `X` is a compact second-countable topological space
  with a finite `IsOpenPosMeasure` `μ` and `K : X × X → 𝕜` is continuous and Hermitian-symmetric,
  the eigenfunctions `φ_m` are continuous and the uniform sum `∑' m, c_m * φ_m x` equals the
  pointwise integral `∫ y, K (x, y) * g y ∂μ` **at every point `x : X`** (covering continuous
  Green's functions as in Friedman Section 6.9, Theorem 6.9.2, p. 241).

### Mathematical note on representatives and null sets

In Friedman's statement (p. 238), `f ∈ L²(Ω)` is an `L²` equivalence class of the form `f = A g`.
Two subtleties arise when passing from `L²` classes to pointwise functions:

1. Arbitrary `L²` representatives of eigenvectors can be altered on a null set, destroying uniform
   convergence; Friedman's proof (eqs. (6.9.5)–(6.9.6), p. 239) uses the canonical integral
   representatives `φ_m x = λ_m⁻¹ ∫ K(x, y) e_m(y) dμ(y)`, which satisfy
   `∫ K(x, y) φ_m(y) dμ(y) = λ_m φ_m(x)` at *every* `x ∈ X`.
2. Under Friedman's purely measurable hypotheses on `K`, the uniform limit `S(x) = ∑' m, c_m φ_m(x)`
   represents `f = A g` in `L²(μ)` (`S =ᵐ[μ] f` and `S(x) = ∫ K(x, y) g(y) dμ(y)` for `μ`-a.e. `x`),
   but need not equal the raw pointwise integral `∫ K(x, y) g(y) dμ(y)` on a `μ`-null set when
   `ker A ≠ 0`. For example, on `Ω = (0, 1)` with Lebesgue measure, let `K(x, y) = 1` when
   `(x = 1/2 ∧ y ≠ 1/2)` or `(y = 1/2 ∧ x ≠ 1/2)` and `0` otherwise, and `g = 1`. Then `K` is
   Borel measurable, everywhere symmetric, `K = 0` a.e. on `Ω × Ω` (so `A = 0` and there are no
   non-zero eigenvalues), and `sup_{x ∈ Ω} ∫_Ω |K(x, y)|² dy = 1 < ∞`, yet `∑_m c_m φ_m(x) = 0`
   everywhere whereas `∫_0^1 K(1/2, y) g(y) dy = 1` at `x = 1/2`. Everywhere equality with
   `∫ K(x, y) g(y) dμ(y)` holds whenever `K` is continuous and `μ` charges every nonempty open set
   (`hilbertSchmidt_expansion_continuous`).
-/

namespace AnalysisBase.FunctionalAnalysis

open scoped InnerProductSpace Topology ComplexConjugate ENNReal
open MeasureTheory Filter Set

section Helpers

private lemma l2_norm_sq_eq_integral
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α} (u : Lp 𝕜 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖(u : α → 𝕜) x‖ ^ 2 ∂μ := by
  have h1 : ((‖u‖ ^ 2 : ℝ) : 𝕜) = ⟪u, u⟫_𝕜 := by
    simp [RCLike.ofReal_pow]
  rw [L2.inner_def] at h1
  have h2 : (∫ x, ⟪(u : α → 𝕜) x, (u : α → 𝕜) x⟫_𝕜 ∂μ) =
      ((∫ x, ‖(u : α → 𝕜) x‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
    rw [← integral_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [RCLike.ofReal_pow]
  rw [h2] at h1
  exact_mod_cast h1

private lemma memLp_two_conj_sec
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α}
    {k : α → 𝕜} (hk : MemLp k 2 μ) :
    MemLp (fun y => conj (k y)) 2 μ := by
  have h_meas : AEStronglyMeasurable (fun y => conj (k y)) μ :=
    RCLike.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm h_meas]
  have h_int : Integrable (fun y => ‖k y‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
  simpa only [RCLike.norm_conj] using h_int

private lemma pointwise_section_inner
    {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜] {μ : Measure X}
    {k : X → 𝕜} (hk : MemLp k 2 μ) (u : Lp 𝕜 2 μ) :
    let k_conj := (memLp_two_conj_sec hk).toLp (fun y => conj (k y))
    Integrable (fun y => k y * (u : X → 𝕜) y) μ ∧
      ∫ y, k y * (u : X → 𝕜) y ∂μ = ⟪k_conj, u⟫_𝕜 ∧
      ‖k_conj‖ ^ 2 = ∫ y, ‖k y‖ ^ 2 ∂μ := by
  intro k_conj
  have hk_coe := (memLp_two_conj_sec hk).coeFn_toLp
  have h_ae : (fun y => ⟪(k_conj : X → 𝕜) y, (u : X → 𝕜) y⟫_𝕜) =ᵐ[μ]
      fun y => k y * (u : X → 𝕜) y := by
    filter_upwards [hk_coe] with y hy
    rw [RCLike.inner_apply, hy, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have h_int : Integrable (fun y => k y * (u : X → 𝕜) y) μ :=
    (L2.integrable_inner k_conj u).congr h_ae
  have h_eq : ∫ y, k y * (u : X → 𝕜) y ∂μ = ⟪k_conj, u⟫_𝕜 := by
    rw [L2.inner_def]
    exact integral_congr_ae h_ae.symm
  have h_norm : ‖k_conj‖ ^ 2 = ∫ y, ‖k y‖ ^ 2 ∂μ := by
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hk_coe] with y hy
    rw [hy, RCLike.norm_conj]
  exact ⟨h_int, h_eq, h_norm⟩

private lemma lp_coeFn_finset_sum
    {X ι 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜] {μ : Measure X}
    (s : Finset ι) (F : ι → Lp 𝕜 2 μ) (G : ι → X → 𝕜)
    (hFG : ∀ i ∈ s, (F i : X → 𝕜) =ᵐ[μ] G i) :
    ((∑ i ∈ s, F i : Lp 𝕜 2 μ) : X → 𝕜) =ᵐ[μ] fun x => ∑ i ∈ s, G i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero 𝕜 2 μ] with x hx
    simpa using hx
  | @insert a s ha ih =>
    have ha_ae : (F a : X → 𝕜) =ᵐ[μ] G a := hFG a (Finset.mem_insert_self a s)
    have hs_ae : ((∑ i ∈ s, F i : Lp 𝕜 2 μ) : X → 𝕜) =ᵐ[μ] fun x => ∑ i ∈ s, G i x :=
      ih fun i hi => hFG i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ha_ae, hs_ae] with x h_add hax hsx
    rw [h_add, Pi.add_apply, hax, hsx, Finset.sum_insert ha]

/-- Existence of a Hilbert basis of eigenvectors with real eigenvalues for any compact self-adjoint
operator on a complete inner product space over `𝕜` (`ℝ` or `ℂ`), without separability. -/
private lemma exists_hilbertBasis_eigenvectors_rclike
    {H 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (T : H →L[𝕜] H) (hT_compact : IsCompactOperator T) (hT_sa : IsSelfAdjoint T) :
    ∃ (w_tot : Set H) (b : HilbertBasis w_tot 𝕜 H) (μ_eig : w_tot → ℝ),
      ∀ i : w_tot, T (b i) = (μ_eig i : 𝕜) • b i := by
  have hT_symm : (T : H →ₗ[𝕜] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa
  let E : ℝ → Submodule 𝕜 H := fun r => Module.End.eigenspace (T : Module.End 𝕜 H) (r : 𝕜)
  have hcl : ∀ r : ℝ, IsClosed ((E r : Submodule 𝕜 H) : Set H) := fun r => by
    have h_eq : ((E r : Submodule 𝕜 H) : Set H) = {x : H | T x = (r : 𝕜) • x} := by
      ext x
      exact Module.End.mem_eigenspace_iff
    rw [h_eq]
    exact isClosed_eq T.continuous (continuous_const_smul (r : 𝕜))
  have hex : ∀ r : ℝ, ∃ (w : Set (E r)) (b : HilbertBasis w 𝕜 (E r)),
      ⇑b = ((↑) : w → E r) := fun r => by
    have : CompleteSpace (E r) := (hcl r).completeSpace_coe
    exact exists_hilbertBasis 𝕜 (E r)
  choose w b hb using hex
  let w_tot : Set H := ⋃ r : ℝ, ((↑) : E r → H) '' (w r)
  have hw_ortho_r : ∀ r : ℝ, Orthonormal 𝕜 ((↑) : w r → E r) :=
    fun r => by simpa [hb r] using (b r).orthonormal
  have hw_ortho : Orthonormal 𝕜 ((↑) : w_tot → H) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨r, y, hy, rfl⟩
      exact (hw_ortho_r r).1 ⟨y, hy⟩
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hne
      rcases Set.mem_iUnion.mp hx₁ with ⟨r₁, y₁, hy₁, rfl⟩
      rcases Set.mem_iUnion.mp hx₂ with ⟨r₂, y₂, hy₂, rfl⟩
      by_cases hr : r₁ = r₂
      · subst hr
        have hy_ne : (⟨y₁, hy₁⟩ : w r₁) ≠ ⟨y₂, hy₂⟩ := by
          intro h_eq
          apply hne
          ext
          exact congrArg (fun z : w r₁ => ((z : E r₁) : H)) h_eq
        exact (hw_ortho_r r₁).2 hy_ne
      · have hr' : (r₁ : 𝕜) ≠ (r₂ : 𝕜) := RCLike.ofReal_injective.ne hr
        exact hT_symm.orthogonalFamily_eigenspaces hr' y₁ y₂
  have hspan : (Submodule.span 𝕜 (Set.range ((↑) : w_tot → H)))ᗮ = ⊥ := by
    rw [Subtype.range_coe, Submodule.eq_bot_iff]
    intro z hz
    have hz' := (Submodule.mem_orthogonal' _ _).1 hz
    have hz_real : ∀ (r : ℝ), ∀ y ∈ E r, ⟪z, y⟫_𝕜 = 0 := by
      intro r y hy
      have hsum := (b r).hasSum_repr ⟨y, hy⟩
      have hsum2 := hsum.mapL ((innerSL 𝕜 z).comp (E r).subtypeL)
      have hzero : ∀ i : w r,
          ((innerSL 𝕜 z).comp (E r).subtypeL) ((b r).repr ⟨y, hy⟩ i • b r i) = 0 := by
        intro i
        have hi_mem : ((i : E r) : H) ∈ w_tot :=
          Set.mem_iUnion.mpr ⟨r, (i : E r), i.2, rfl⟩
        have h0 : ⟪z, ((i : E r) : H)⟫_𝕜 = 0 := hz' _ (Submodule.subset_span hi_mem)
        simp only [ContinuousLinearMap.comp_apply, map_smul, hb r, Submodule.subtypeL_apply,
          innerSL_apply_apply, smul_eq_mul, h0, mul_zero]
      simp only [hzero] at hsum2
      exact hsum2.unique hasSum_zero
    have hz_all : z ∈ (⨆ μ_c : 𝕜, Module.End.eigenspace (T : Module.End 𝕜 H) μ_c)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ_c
      rw [Submodule.mem_orthogonal']
      intro y hy
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hev : Module.End.HasEigenvalue (T : Module.End 𝕜 H) μ_c :=
          Module.End.hasEigenvalue_of_hasEigenvector ⟨hy, hy0⟩
        have h_real : (RCLike.re μ_c : 𝕜) = μ_c :=
          RCLike.conj_eq_iff_re.mp (hT_symm.conj_eigenvalue_eq_self hev)
        have hy_real : y ∈ E (RCLike.re μ_c) := by
          change y ∈ Module.End.eigenspace (T : Module.End 𝕜 H) (RCLike.re μ_c : 𝕜)
          rwa [h_real]
        exact hz_real (RCLike.re μ_c) y hy_real
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT_compact hT_symm]
      at hz_all
    exact hz_all
  let b_tot : HilbertBasis w_tot 𝕜 H := HilbertBasis.mkOfOrthogonalEqBot hw_ortho hspan
  have hb_coe : ⇑b_tot = ((↑) : w_tot → H) :=
    HilbertBasis.coe_mkOfOrthogonalEqBot hw_ortho hspan
  have h_eig_ex : ∀ u : w_tot, ∃ r : ℝ, T (b_tot u) = (r : 𝕜) • b_tot u := by
    intro u
    rw [hb_coe]
    rcases Set.mem_iUnion.mp u.2 with ⟨r, y, _, hy_eq⟩
    refine ⟨r, ?_⟩
    rw [← hy_eq]
    exact Module.End.mem_eigenspace_iff.mp y.2
  choose μ_eig hμ_eig using h_eig_ex
  exact ⟨w_tot, b_tot, μ_eig, hμ_eig⟩

/-- Arranges a positive family `w : α → ℝ` with `Summable (fun i => (w i) ^ 2)` in nonincreasing
order on `S = Set.Iio N` (when `α` is finite) or `S = Set.univ` (when `α` is infinite). -/
private lemma exists_antitone_enumeration_of_summable_sq
    {α : Type*} (w : α → ℝ) (hw_pos : ∀ i : α, 0 < w i)
    (hw_sum : Summable fun i : α => (w i) ^ 2) :
    ∃ (S : Set ℕ) (σ : S ≃ α),
      ((∃ N : ℕ, S = Set.Iio N) ∨ S = Set.univ) ∧
      Antitone (fun m : S => w (σ m)) := by
  classical
  have h_super : ∀ ε : ℝ, 0 < ε → {i : α | ε ≤ w i}.Finite := by
    intro ε hε
    have h_cof := hw_sum.tendsto_cofinite_zero
    rw [Metric.tendsto_nhds] at h_cof
    have h_fin : {i : α | ¬dist ((w i) ^ 2) 0 < ε ^ 2}.Finite :=
      Filter.mem_cofinite.mp (h_cof (ε ^ 2) (sq_pos_of_pos hε))
    refine h_fin.subset fun i hi => ?_
    simp only [Set.mem_ofPred, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _), not_lt]
    exact pow_le_pow_left₀ hε.le hi 2
  by_cases h_fin : Finite α
  · have : Fintype α := Fintype.ofFinite α
    let N := Fintype.card α
    let e₀ : Fin N ≃ α := (Fintype.equivFin α).symm
    let π : Equiv.Perm (Fin N) :=
      Tuple.sort (fun k : Fin N => OrderDual.toDual (w (e₀ k)))
    let S : Set ℕ := Set.Iio N
    let eS : S ≃ Fin N :=
      { toFun := fun m => ⟨m.1, m.2⟩
        invFun := fun k => ⟨k.1, k.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨S, eS.trans (π.trans e₀), Or.inl ⟨N, rfl⟩, ?_⟩
    intro m₁ m₂ hm
    have h_mono := Tuple.monotone_sort (fun k : Fin N => OrderDual.toDual (w (e₀ k)))
    have hm' : eS m₁ ≤ eS m₂ := hm
    exact h_mono hm'
  · have : Infinite α := not_finite_iff_infinite.mp h_fin
    let Inv (n : ℕ) (f : Fin n → α) : Prop :=
      Function.Injective f ∧
        ∀ (k : Fin n) (y : α), (∀ j : Fin n, j < k → y ≠ f j) → w y ≤ w (f k)
    let step : ∀ (n : ℕ), {f : Fin n → α // Inv n f} → {f' : Fin (n + 1) → α // Inv (n + 1) f'} :=
      fun n ⟨f, hf_inj, hf_max⟩ => by
        let used : Finset α := Finset.univ.image f
        have h_compl_ne : (Set.univ \ (used : Set α)).Nonempty :=
          (Set.infinite_univ.sdiff used.finite_toSet).nonempty
        let a₀ : α := h_compl_ne.some
        have ha₀ : a₀ ∉ used := fun h => h_compl_ne.some_mem.2 h
        have h_cand_fin : {y : α | w a₀ ≤ w y ∧ y ∉ used}.Finite :=
          (h_super (w a₀) (hw_pos a₀)).inter_of_left {y : α | y ∉ used}
        have h_cand_ne : h_cand_fin.toFinset.Nonempty :=
          ⟨a₀, h_cand_fin.mem_toFinset.mpr ⟨le_rfl, ha₀⟩⟩
        let x : α := (Finset.exists_max_image h_cand_fin.toFinset w h_cand_ne).choose
        obtain ⟨hx_mem, hx_max⟩ :=
          (Finset.exists_max_image h_cand_fin.toFinset w h_cand_ne).choose_spec
        obtain ⟨_, hx_not_used⟩ := h_cand_fin.mem_toFinset.mp hx_mem
        have hx_all : ∀ y : α, y ∉ used → w y ≤ w x := by
          intro y hy
          by_cases hya : w a₀ ≤ w y
          · exact hx_max y (h_cand_fin.mem_toFinset.mpr ⟨hya, hy⟩)
          · have ha₀_in : a₀ ∈ h_cand_fin.toFinset :=
              h_cand_fin.mem_toFinset.mpr ⟨le_rfl, ha₀⟩
            exact (lt_of_not_ge hya).le.trans (hx_max a₀ ha₀_in)
        let f' : Fin (n + 1) → α := Fin.snoc f x
        refine ⟨f', ?_, ?_⟩
        · intro i j hij
          refine Fin.lastCases ?_ (fun i' => ?_) i hij
          · refine Fin.lastCases (fun _ => rfl) (fun j' hj => ?_) j
            exfalso
            simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hj
            apply hx_not_used
            change x ∈ used
            rw [hj]
            exact Finset.mem_image_of_mem f (Finset.mem_univ j')
          · refine Fin.lastCases (fun hj => ?_) (fun j' hj => ?_) j
            · exfalso
              simp only [f', Fin.snoc_castSucc, Fin.snoc_last] at hj
              apply hx_not_used
              change x ∈ used
              rw [← hj]
              exact Finset.mem_image_of_mem f (Finset.mem_univ i')
            · simp only [f', Fin.snoc_castSucc] at hj
              exact congrArg Fin.castSucc (hf_inj hj)
        · intro k y
          refine Fin.lastCases ?_ (fun k' => ?_) k
          · intro hy_lt
            simp only [f', Fin.snoc_last]
            apply hx_all y
            intro hy_in
            rcases Finset.mem_image.mp hy_in with ⟨j, _, rfl⟩
            exact hy_lt j.castSucc (Fin.castSucc_lt_last j) (by simp [f'])
          · intro hy_lt
            simp only [f', Fin.snoc_castSucc]
            apply hf_max k' y
            intro j hj
            have hj' : j.castSucc < k'.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hj
            have hne := hy_lt j.castSucc hj'
            simpa [f'] using hne
    let seq : (n : ℕ) → {f : Fin n → α // Inv n f} :=
      Nat.rec ⟨Fin.elim0, Function.injective_of_subsingleton _, fun k => Fin.elim0 k⟩ step
    have h_prefix : ∀ (n : ℕ) (k : Fin n), (seq (n + 1)).1 k.castSucc = (seq n).1 k := by
      intro n k
      simp [seq, step, Fin.snoc_castSucc]
    let g : ℕ → α := fun m => (seq (m + 1)).1 (Fin.last m)
    have h_eval : ∀ (n m : ℕ) (h : m < n), (seq n).1 ⟨m, h⟩ = g m := by
      intro n
      induction n with
      | zero => intro m h; exact absurd h (Nat.not_lt_zero m)
      | succ n ih =>
        intro m h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
        · have h_cast : (⟨m, h⟩ : Fin (n + 1)) = (⟨m, hlt⟩ : Fin n).castSucc := rfl
          rw [h_cast, h_prefix n ⟨m, hlt⟩, ih m hlt]
        · rfl
    have hg_inj : Function.Injective g := by
      intro m₁ m₂ h_eq
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exfalso
        have h1 : (seq (m₂ + 1)).1 ⟨m₁, Nat.lt_succ_of_lt hlt⟩ = g m₁ :=
          h_eval (m₂ + 1) m₁ (Nat.lt_succ_of_lt hlt)
        have h2 : (seq (m₂ + 1)).1 (Fin.last m₂) = g m₂ := rfl
        rw [h_eq, ← h2] at h1
        have hinj := (seq (m₂ + 1)).2.1 h1
        exact absurd (congrArg Fin.val hinj) hlt.ne
      · rfl
      · exfalso
        have h1 : (seq (m₁ + 1)).1 ⟨m₂, Nat.lt_succ_of_lt hgt⟩ = g m₂ :=
          h_eval (m₁ + 1) m₂ (Nat.lt_succ_of_lt hgt)
        have h2 : (seq (m₁ + 1)).1 (Fin.last m₁) = g m₁ := rfl
        rw [← h_eq, ← h2] at h1
        have hinj := (seq (m₁ + 1)).2.1 h1
        exact absurd (congrArg Fin.val hinj) hgt.ne
    have hg_anti : Antitone (fun m : ℕ => w (g m)) := by
      intro m₁ m₂ hm
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact le_rfl
      · have h_max := (seq (m₂ + 1)).2.2 ⟨m₁, Nat.lt_succ_of_lt hlt⟩ (g m₂)
        rw [h_eval (m₂ + 1) m₁ (Nat.lt_succ_of_lt hlt)] at h_max
        apply h_max
        intro j hj h_contra
        have h_last : g m₂ = (seq (m₂ + 1)).1 (Fin.last m₂) := rfl
        rw [h_last] at h_contra
        have hinj := (seq (m₂ + 1)).2.1 h_contra.symm
        have hj_val : j.1 < m₁ := hj
        rw [hinj] at hj_val
        exact absurd hj_val (not_lt.mpr (Nat.le_of_lt hlt))
    have hg_surj : Function.Surjective g := by
      intro a
      by_contra ha_not
      push Not at ha_not
      let Fa := (h_super (w a) (hw_pos a)).toFinset
      have ha_ge : ∀ k : ℕ, g k ∈ Fa := by
        intro k
        rw [(h_super (w a) (hw_pos a)).mem_toFinset]
        apply (seq (k + 1)).2.2 (Fin.last k) a
        intro j _ h_eq
        have hj_eq := h_eval (k + 1) j.1 j.2
        rw [show (⟨j.1, j.2⟩ : Fin (k + 1)) = j from rfl] at hj_eq
        exact ha_not j.1 (hj_eq.symm.trans h_eq.symm)
      let emb : Fin (Fa.card + 1) → Fa := fun k => ⟨g k.1, ha_ge k.1⟩
      have hemb_inj : Function.Injective emb := by
        intro k₁ k₂ hk
        exact Fin.ext (hg_inj (congrArg Subtype.val hk))
      have h_card := Fintype.card_le_of_injective emb hemb_inj
      simp only [Fintype.card_fin, Fintype.card_coe] at h_card
      omega
    let e_bij : ℕ ≃ α := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
    let e_univ : (Set.univ : Set ℕ) ≃ ℕ := Equiv.Set.univ ℕ
    refine ⟨Set.univ, e_univ.trans e_bij, Or.inr rfl, ?_⟩
    intro m₁ m₂ hm
    exact hg_anti hm

end Helpers

/-- **Hilbert–Schmidt expansion for an arbitrary eigenbasis** (Friedman, Section 6.9,
Theorem 6.9.1, pp. 238–239):
Let `(X, μ)` be a `σ`-finite measure space and let `K ∈ L²(μ × μ)` be a Hermitian-symmetric kernel
satisfying the uniform `L²`-section bound `∀ x, MemLp (fun y => K (x, y)) 2 μ` and
`∃ C : ℝ, ∀ x, ∫ y, ‖K (x, y)‖ ^ 2 ∂μ ≤ C`. Let `A = hilbertSchmidtOperator μ μ K hK`, let `b` be
any Hilbert basis of `Lp 𝕜 2 μ` consisting of eigenvectors of `A` with real eigenvalues `μ_eig`,
and let `φ` be any family of functions on `{i // μ_eig i ≠ 0}` representing `b i` almost everywhere
and satisfying the pointwise eigenvalue identity `∫ y, K (x, y) * φ i y ∂μ = (μ_eig i : 𝕜) * φ i x`
for every `x : X`.

Then for every `g ∈ L²(μ)`, setting `f = A g` and `c i = ⟪b i, f⟫_𝕜`, the series
`∑ i, c i * φ i x` converges absolutely and uniformly on `X` (with uniform convergence of
`∑ i, ‖c i * φ i x‖`), converges in `L²(μ)` to `f`, and its uniform limit agrees `μ`-almost
everywhere with `f` and with `x ↦ ∫ y, K (x, y) * g y ∂μ`. -/
theorem hilbertSchmidt_expansion_of_hilbertBasis
    {X ι 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) [SigmaFinite μ]
    (K : X × X → 𝕜) (hK : MemLp K 2 (μ.prod μ))
    (hK_symm : K =ᵐ[μ.prod μ] fun p => conj (K p.swap))
    (hK_sec : ∀ x : X, MemLp (fun y => K (x, y)) 2 μ)
    (hK_bdd : ∃ C : ℝ, ∀ x : X, ∫ y, ‖K (x, y)‖ ^ 2 ∂μ ≤ C)
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ))
    (μ_eig : ι → ℝ)
    (hb_eig : ∀ i : ι, hilbertSchmidtOperator μ μ K hK (b i) = (μ_eig i : 𝕜) • b i)
    (φ : {i : ι // μ_eig i ≠ 0} → X → 𝕜)
    (hφ_ae : ∀ i : {i : ι // μ_eig i ≠ 0}, φ i =ᵐ[μ] (b (i : ι) : X → 𝕜))
    (hφ_pt : ∀ (i : {i : ι // μ_eig i ≠ 0}) (x : X),
      ∫ y, K (x, y) * φ i y ∂μ = (μ_eig (i : ι) : 𝕜) * φ i x)
    (g : Lp 𝕜 2 μ) :
    let A := hilbertSchmidtOperator μ μ K hK
    let f := A g
    let I_nz := {i : ι // μ_eig i ≠ 0}
    let c : I_nz → 𝕜 := fun i => ⟪b (i : ι), f⟫_𝕜
    (∀ x : X, Summable fun i : I_nz => ‖c i * φ i x‖) ∧
      TendstoUniformly
        (fun s : Finset I_nz => fun x => ∑ i ∈ s, ‖c i * φ i x‖)
        (fun x => ∑' i : I_nz, ‖c i * φ i x‖) atTop ∧
      TendstoUniformly
        (fun s : Finset I_nz => fun x => ∑ i ∈ s, c i * φ i x)
        (fun x => ∑' i : I_nz, c i * φ i x) atTop ∧
      HasSum (fun i : I_nz => c i • b (i : ι)) f ∧
      (∀ x : X, Integrable (fun y => K (x, y) * (g : X → 𝕜) y) μ) ∧
      (fun x => ∑' i : I_nz, c i * φ i x) =ᵐ[μ] (f : X → 𝕜) ∧
      (fun x => ∑' i : I_nz, c i * φ i x) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * (g : X → 𝕜) y ∂μ := by
  classical
  intro A f I_nz c
  have hA_sa : IsSelfAdjoint A :=
    (hilbertSchmidtOperator_isSelfAdjoint_iff μ K hK).mpr hK_symm
  have hA_symm : (A : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA_sa
  obtain ⟨C, hC⟩ := hK_bdd
  let M : ℝ := max C 0
  have h_bessel_phi : ∀ (x : X) (u : Finset I_nz),
      ∑ i ∈ u, ‖(μ_eig (i : ι) : 𝕜) * φ i x‖ ^ 2 ≤ M := by
    intro x u
    let k_conj := (memLp_two_conj_sec (hK_sec x)).toLp (fun y => conj (K (x, y)))
    have h_eq_sum : ∑ i ∈ u, ‖(μ_eig (i : ι) : 𝕜) * φ i x‖ ^ 2 =
        ∑ j ∈ u.map ⟨Subtype.val, Subtype.val_injective⟩, ‖⟪b j, k_conj⟫_𝕜‖ ^ 2 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h_int_eq : ∫ y, K (x, y) * φ i y ∂μ = ∫ y, K (x, y) * (b (i : ι) : X → 𝕜) y ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hφ_ae i] with y hy
        rw [hy]
      obtain ⟨_, h_in, _⟩ := pointwise_section_inner (hK_sec x) (b (i : ι))
      have h_norm_symm : ‖⟪k_conj, b (i : ι)⟫_𝕜‖ = ‖⟪b (i : ι), k_conj⟫_𝕜‖ := by
        rw [← inner_conj_symm (b (i : ι)) k_conj, RCLike.norm_conj]
      rw [← hφ_pt i x, h_int_eq, h_in, h_norm_symm]
      rfl
    obtain ⟨_, _, h_k_norm⟩ := pointwise_section_inner (hK_sec x) (0 : Lp 𝕜 2 μ)
    calc
      ∑ i ∈ u, ‖(μ_eig (i : ι) : 𝕜) * φ i x‖ ^ 2
          = ∑ j ∈ u.map ⟨Subtype.val, Subtype.val_injective⟩, ‖⟪b j, k_conj⟫_𝕜‖ ^ 2 := h_eq_sum
      _ ≤ ‖k_conj‖ ^ 2 := b.orthonormal.sum_inner_products_le k_conj
      _ = ∫ y, ‖K (x, y)‖ ^ 2 ∂μ := h_k_norm
      _ ≤ C := hC x
      _ ≤ M := le_max_left C 0
  let g_coeff : I_nz → 𝕜 := fun i => ⟪b (i : ι), g⟫_𝕜
  have hc_eq : ∀ i : I_nz, c i = (μ_eig (i : ι) : 𝕜) * g_coeff i := by
    intro i
    change ⟪b (i : ι), A g⟫_𝕜 = (μ_eig (i : ι) : 𝕜) * ⟪b (i : ι), g⟫_𝕜
    rw [← hA_symm.apply_clm (b (i : ι)) g, hb_eig (i : ι), inner_smul_left, RCLike.conj_ofReal]
  have hg_sum : Summable fun i : I_nz => ‖g_coeff i‖ ^ 2 := by
    refine summable_of_sum_le (c := ‖g‖ ^ 2) (fun _ => sq_nonneg _) fun u => ?_
    have h_map : (∑ i ∈ u, ‖g_coeff i‖ ^ 2) =
        ∑ j ∈ u.map ⟨Subtype.val, Subtype.val_injective⟩, ‖⟪b j, g⟫_𝕜‖ ^ 2 := by
      rw [Finset.sum_map]
      rfl
    rw [h_map]
    exact b.orthonormal.sum_inner_products_le g
  have h_finset_cs : ∀ (u : Finset I_nz) (x : X),
      ∑ i ∈ u, ‖c i * φ i x‖ ≤
        Real.sqrt (∑ i ∈ u, ‖g_coeff i‖ ^ 2) * Real.sqrt M := by
    intro u x
    have h_rw : (∑ i ∈ u, ‖c i * φ i x‖) =
        ∑ i ∈ u, ‖g_coeff i‖ * ‖(μ_eig (i : ι) : 𝕜) * φ i x‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc_eq i, mul_right_comm, norm_mul, mul_comm]
    rw [h_rw]
    calc
      (∑ i ∈ u, ‖g_coeff i‖ * ‖(μ_eig (i : ι) : 𝕜) * φ i x‖) ≤
          Real.sqrt (∑ i ∈ u, ‖g_coeff i‖ ^ 2) *
            Real.sqrt (∑ i ∈ u, ‖(μ_eig (i : ι) : 𝕜) * φ i x‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt u (fun i => ‖g_coeff i‖)
          (fun i => ‖(μ_eig (i : ι) : 𝕜) * φ i x‖)
      _ ≤ Real.sqrt (∑ i ∈ u, ‖g_coeff i‖ ^ 2) * Real.sqrt M :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h_bessel_phi x u)) (Real.sqrt_nonneg _)
  have h_abs_summable : ∀ x : X, Summable fun i : I_nz => ‖c i * φ i x‖ := by
    intro x
    refine summable_of_sum_le (c := Real.sqrt (∑' i : I_nz, ‖g_coeff i‖ ^ 2) * Real.sqrt M)
      (fun _ => norm_nonneg _) fun u => ?_
    refine (h_finset_cs u x).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (hg_sum.sum_le_tsum u fun _ _ => sq_nonneg _)) (Real.sqrt_nonneg _)
  have h_summable : ∀ x : X, Summable fun i : I_nz => c i * φ i x :=
    fun x => (h_abs_summable x).of_norm
  let rem : Finset I_nz → ℝ := fun s =>
    Real.sqrt ((∑' i : I_nz, ‖g_coeff i‖ ^ 2) - ∑ i ∈ s, ‖g_coeff i‖ ^ 2) * Real.sqrt M
  have h_rem_nonneg : ∀ s : Finset I_nz, 0 ≤ rem s :=
    fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h_rem_tendsto : Tendsto rem atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun s : Finset I_nz => (∑' i : I_nz, ‖g_coeff i‖ ^ 2) - ∑ i ∈ s, ‖g_coeff i‖ ^ 2)
        atTop (𝓝 ((∑' i : I_nz, ‖g_coeff i‖ ^ 2) - ∑' i : I_nz, ‖g_coeff i‖ ^ 2)) :=
      tendsto_const_nhds.sub hg_sum.hasSum
    rw [sub_self] at h1
    have h2 : Tendsto
        (fun s : Finset I_nz =>
          Real.sqrt ((∑' i : I_nz, ‖g_coeff i‖ ^ 2) - ∑ i ∈ s, ‖g_coeff i‖ ^ 2))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [rem, zero_mul] using h2.mul_const (Real.sqrt M)
  have h_tail_abs : ∀ (s : Finset I_nz) (x : X),
      |(∑' i : I_nz, ‖c i * φ i x‖) - ∑ i ∈ s, ‖c i * φ i x‖| ≤ rem s := by
    intro s x
    have h_tendsto : Tendsto
        (fun t : Finset I_nz => |(∑ i ∈ t, ‖c i * φ i x‖) - ∑ i ∈ s, ‖c i * φ i x‖|)
        atTop (𝓝 |(∑' i : I_nz, ‖c i * φ i x‖) - ∑ i ∈ s, ‖c i * φ i x‖|) :=
      (Tendsto.sub (h_abs_summable x).hasSum tendsto_const_nhds).abs
    refine le_of_tendsto h_tendsto ?_
    filter_upwards [eventually_ge_atTop s] with t hst
    rw [← Finset.sum_sdiff_eq_sub hst,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    refine (h_finset_cs (t \ s) x).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    rw [Finset.sum_sdiff_eq_sub hst]
    exact sub_le_sub_right (hg_sum.sum_le_tsum t fun _ _ => sq_nonneg _) _
  have h_tail_val : ∀ (s : Finset I_nz) (x : X),
      ‖(∑' i : I_nz, c i * φ i x) - ∑ i ∈ s, c i * φ i x‖ ≤ rem s := by
    intro s x
    have h_tendsto : Tendsto
        (fun t : Finset I_nz => ‖(∑ i ∈ t, c i * φ i x) - ∑ i ∈ s, c i * φ i x‖)
        atTop (𝓝 ‖(∑' i : I_nz, c i * φ i x) - ∑ i ∈ s, c i * φ i x‖) :=
      (Tendsto.sub (h_summable x).hasSum tendsto_const_nhds).norm
    refine le_of_tendsto h_tendsto ?_
    filter_upwards [eventually_ge_atTop s] with t hst
    rw [← Finset.sum_sdiff_eq_sub hst]
    refine (norm_sum_le _ _).trans ((h_finset_cs (t \ s) x).trans ?_)
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    rw [Finset.sum_sdiff_eq_sub hst]
    exact sub_le_sub_right (hg_sum.sum_le_tsum t fun _ _ => sq_nonneg _) _
  have h_unif_abs : TendstoUniformly
      (fun s : Finset I_nz => fun x => ∑ i ∈ s, ‖c i * φ i x‖)
      (fun x => ∑' i : I_nz, ‖c i * φ i x‖) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp h_rem_tendsto) ε hε] with s hs x
    rw [Real.dist_eq]
    exact (h_tail_abs s x).trans_lt
      (by simpa [Real.dist_eq, abs_of_nonneg (h_rem_nonneg s)] using hs)
  have h_unif_val : TendstoUniformly
      (fun s : Finset I_nz => fun x => ∑ i ∈ s, c i * φ i x)
      (fun x => ∑' i : I_nz, c i * φ i x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp h_rem_tendsto) ε hε] with s hs x
    rw [dist_eq_norm]
    exact (h_tail_val s x).trans_lt
      (by simpa [Real.dist_eq, abs_of_nonneg (h_rem_nonneg s)] using hs)
  have h_hasSum_L2 : HasSum (fun i : I_nz => c i • b (i : ι)) f := by
    have h_full := b.hasSum_repr f
    have h_supp : Function.support (fun i : ι => (b.repr f i) • b i) ⊆ {i : ι | μ_eig i ≠ 0} := by
      intro i hi
      simp only [Function.mem_support, ne_eq] at hi
      simp only [Set.mem_ofPred, ne_eq]
      intro hμ0
      apply hi
      have h_zero : b.repr f i = 0 := by
        rw [b.repr_apply_apply]
        change ⟪b i, A g⟫_𝕜 = 0
        rw [← hA_symm.apply_clm (b i) g, hb_eig i, hμ0]
        simp
      rw [h_zero, zero_smul]
    have h_sub := (hasSum_subtype_iff_of_support_subset h_supp).mpr h_full
    convert h_sub using 1
    ext i
    simp [c, b.repr_apply_apply]
  have h_int_g : ∀ x : X, Integrable (fun y => K (x, y) * (g : X → 𝕜) y) μ :=
    fun x => (pointwise_section_inner (hK_sec x) g).1
  have h_ae_f : (fun x => ∑' i : I_nz, c i * φ i x) =ᵐ[μ] (f : X → 𝕜) := by
    have h_ex : ∀ n : ℕ, ∃ t : Finset I_nz,
        ‖(∑ i ∈ t, c i • b (i : ι)) - f‖ < 1 / ((n : ℝ) + 1) ∧
          rem t < 1 / ((n : ℝ) + 1) := by
      intro n
      have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have ev1 := (Metric.tendsto_nhds.mp h_hasSum_L2) (1 / ((n : ℝ) + 1)) hn_pos
      have ev2 := (Metric.tendsto_nhds.mp h_rem_tendsto) (1 / ((n : ℝ) + 1)) hn_pos
      obtain ⟨t, ht1, ht2⟩ := (ev1.and ev2).exists
      refine ⟨t, ?_, ?_⟩
      · simpa [dist_eq_norm] using ht1
      · simpa [Real.dist_eq, abs_of_nonneg (h_rem_nonneg t)] using ht2
    choose t ht_L2 ht_rem using h_ex
    have h_inv_zero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h_tendsto_L2 : Tendsto (fun n : ℕ => ∑ i ∈ t n, c i • b (i : ι)) atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (ht_L2 n).le) h_inv_zero
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp h_tendsto_L2).exists_seq_tendsto_ae
    have h_coe_sum_ae : ∀ k : ℕ,
        ((∑ i ∈ t (ns k), c i • b (i : ι) : Lp 𝕜 2 μ) : X → 𝕜) =ᵐ[μ]
          fun x => ∑ i ∈ t (ns k), c i * φ i x := by
      intro k
      refine lp_coeFn_finset_sum (t (ns k)) (fun i => c i • b (i : ι))
        (fun i x => c i * φ i x) fun i _ => ?_
      filter_upwards [Lp.coeFn_smul (c i) (b (i : ι)), hφ_ae i] with x hx hφx
      rw [hx, Pi.smul_apply, smul_eq_mul, hφx]
    have h_all_k : ∀ᵐ x ∂μ, ∀ k : ℕ,
        ((∑ i ∈ t (ns k), c i • b (i : ι) : Lp 𝕜 2 μ) : X → 𝕜) x =
          ∑ i ∈ t (ns k), c i * φ i x :=
      ae_all_iff.mpr h_coe_sum_ae
    filter_upwards [hns_ae, h_all_k] with x hx_lim hx_eq
    have h_pt_lim : Tendsto (fun k : ℕ => ∑ i ∈ t (ns k), c i * φ i x) atTop
        (𝓝 (∑' i : I_nz, c i * φ i x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
        (h_inv_zero.comp hns_mono.tendsto_atTop)
      rw [norm_sub_rev]
      exact (h_tail_val (t (ns k)) x).trans (ht_rem (ns k)).le
    have h_pt_lim' : Tendsto
        (fun k : ℕ => ((∑ i ∈ t (ns k), c i • b (i : ι) : Lp 𝕜 2 μ) : X → 𝕜) x)
        atTop (𝓝 (∑' i : I_nz, c i * φ i x)) :=
      h_pt_lim.congr fun k => (hx_eq k).symm
    exact tendsto_nhds_unique h_pt_lim' hx_lim
  have h_ae_int : (fun x => ∑' i : I_nz, c i * φ i x) =ᵐ[μ]
      fun x => ∫ y, K (x, y) * (g : X → 𝕜) y ∂μ :=
    h_ae_f.trans (hilbertSchmidtOperator_coeFn_ae μ μ K hK g)
  exact ⟨h_abs_summable, h_unif_abs, h_unif_val, h_hasSum_L2, h_int_g, h_ae_f, h_ae_int⟩

/-- **Friedman Theorem 6.9.1 (p. 238), the Hilbert–Schmidt expansion theorem**
(`Hilbert-Schmidt-Expansion`):
Let `(X, μ)` be a `σ`-finite measure space, let `K ∈ L²(μ × μ)` be a Hermitian-symmetric kernel
satisfying the uniform `L²`-section bound `∀ x, MemLp (fun y => K (x, y)) 2 μ` and
`∃ C : ℝ, ∀ x, ∫ y, ‖K (x, y)‖ ^ 2 ∂μ ≤ C` (eq. (6.9.2)), and let
`A = hilbertSchmidtOperator μ μ K hK`.

Then there exist an index set `S ⊆ ℕ` (either `S = {0, ..., N - 1}` or `S = ℕ`), non-zero real
eigenvalues `lam : S → ℝ` ordered with `|lam m| ≥ |lam n|` for `m ≤ n`, and orthonormal
eigenfunctions `φ : S → X → 𝕜` (`hφ : ∀ m, MemLp (φ m) 2 μ`) satisfying the pointwise integral
eigenvalue equation `∫ y, K (x, y) * φ m y ∂μ = (lam m : 𝕜) * φ m x` at every `x : X`, such that
for every `g ∈ L²(μ)`, setting `f = A g` and `c m = ⟪(hφ m).toLp (φ m), f⟫_𝕜`:
1. `∑ m, ‖c m * φ m x‖` is summable at every `x : X` and converges uniformly on `X`,
2. `∑ m, c m * φ m x` converges uniformly on `X`,
3. `∑ m, c m • φ_m` converges in `L²(μ)` to `f`, and
4. the uniform limit `x ↦ ∑' m, c m * φ m x` represents `f` (`=ᵐ[μ] f` and
   `=ᵐ[μ] fun x => ∫ y, K (x, y) * g y ∂μ`). -/
theorem hilbertSchmidt_expansion
    {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) [SigmaFinite μ]
    (K : X × X → 𝕜) (hK : MemLp K 2 (μ.prod μ))
    (hK_symm : K =ᵐ[μ.prod μ] fun p => conj (K p.swap))
    (hK_sec : ∀ x : X, MemLp (fun y => K (x, y)) 2 μ)
    (hK_bdd : ∃ C : ℝ, ∀ x : X, ∫ y, ‖K (x, y)‖ ^ 2 ∂μ ≤ C) :
    let A := hilbertSchmidtOperator μ μ K hK
    ∃ (S : Set ℕ) (lam : S → ℝ) (φ : S → X → 𝕜) (hφ : ∀ m : S, MemLp (φ m) 2 μ),
      ((∃ N : ℕ, S = Set.Iio N) ∨ S = Set.univ) ∧
      (∀ m : S, lam m ≠ 0) ∧
      Antitone (fun m : S => |lam m|) ∧
      Orthonormal 𝕜 (fun m : S => (hφ m).toLp (φ m)) ∧
      (∀ m : S, A ((hφ m).toLp (φ m)) = (lam m : 𝕜) • (hφ m).toLp (φ m)) ∧
      (∀ (m : S) (x : X), Integrable (fun y => K (x, y) * φ m y) μ ∧
        ∫ y, K (x, y) * φ m y ∂μ = (lam m : 𝕜) * φ m x) ∧
      ∀ g : Lp 𝕜 2 μ,
        let f := A g
        let c : S → 𝕜 := fun m => ⟪(hφ m).toLp (φ m), f⟫_𝕜
        (∀ x : X, Summable fun m : S => ‖c m * φ m x‖) ∧
        TendstoUniformly
          (fun s : Finset S => fun x => ∑ m ∈ s, ‖c m * φ m x‖)
          (fun x => ∑' m : S, ‖c m * φ m x‖) atTop ∧
        TendstoUniformly
          (fun s : Finset S => fun x => ∑ m ∈ s, c m * φ m x)
          (fun x => ∑' m : S, c m * φ m x) atTop ∧
        HasSum (fun m : S => c m • (hφ m).toLp (φ m)) f ∧
        (∀ x : X, Integrable (fun y => K (x, y) * (g : X → 𝕜) y) μ) ∧
        (fun x => ∑' m : S, c m * φ m x) =ᵐ[μ] (f : X → 𝕜) ∧
        (fun x => ∑' m : S, c m * φ m x) =ᵐ[μ]
          fun x => ∫ y, K (x, y) * (g : X → 𝕜) y ∂μ := by
  classical
  intro A
  have hA_compact : IsCompactOperator A := hilbertSchmidtOperator_isCompactOperator μ μ K hK
  have hA_sa : IsSelfAdjoint A := (hilbertSchmidtOperator_isSelfAdjoint_iff μ K hK).mpr hK_symm
  obtain ⟨w_tot, b, μ_eig, hb_eig⟩ := exists_hilbertBasis_eigenvectors_rclike A hA_compact hA_sa
  let ι : Type _ := w_tot
  let I_nz := {i : ι // μ_eig i ≠ 0}
  have h_eig_sum_all : Summable fun i : ι => (μ_eig i) ^ 2 := by
    have h_hs := hilbertSchmidtOperator_summable_norm_sq μ μ K hK b
    refine h_hs.congr fun i => ?_
    rw [hb_eig i, norm_smul, RCLike.norm_ofReal, b.orthonormal.1 i, mul_one, sq_abs]
  have h_eig_sum : Summable fun i : I_nz => (|μ_eig (i : ι)|) ^ 2 := by
    have h_comp := h_eig_sum_all.comp_injective
      (Subtype.val_injective (p := fun i : ι => μ_eig i ≠ 0))
    exact h_comp.congr fun i => (sq_abs _).symm
  have hw_pos : ∀ i : I_nz, 0 < |μ_eig (i : ι)| := fun i => abs_pos.mpr i.2
  obtain ⟨S, σ, hS_shape, h_anti⟩ :=
    exists_antitone_enumeration_of_summable_sq (fun i : I_nz => |μ_eig (i : ι)|) hw_pos h_eig_sum
  let φ_nz : I_nz → X → 𝕜 := fun i x =>
    (μ_eig (i : ι) : 𝕜)⁻¹ * ∫ y, K (x, y) * (b (i : ι) : X → 𝕜) y ∂μ
  have hφ_nz_ae : ∀ i : I_nz, φ_nz i =ᵐ[μ] (b (i : ι) : X → 𝕜) := by
    intro i
    have hμ_ne : (μ_eig (i : ι) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr i.2
    have h_ab : (A (b (i : ι)) : X → 𝕜) =ᵐ[μ]
        fun x => (μ_eig (i : ι) : 𝕜) * (b (i : ι) : X → 𝕜) x := by
      rw [hb_eig (i : ι)]
      filter_upwards [Lp.coeFn_smul (μ_eig (i : ι) : 𝕜) (b (i : ι))] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    filter_upwards [hilbertSchmidtOperator_coeFn_ae μ μ K hK (b (i : ι)), h_ab] with x hx₁ hx₂
    simp only [φ_nz]
    rw [← hx₁, hx₂, inv_mul_cancel_left₀ hμ_ne]
  have hφ_nz_pt : ∀ (i : I_nz) (x : X),
      Integrable (fun y => K (x, y) * φ_nz i y) μ ∧
        ∫ y, K (x, y) * φ_nz i y ∂μ = (μ_eig (i : ι) : 𝕜) * φ_nz i x := by
    intro i x
    have hμ_ne : (μ_eig (i : ι) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr i.2
    have h_int_b := (pointwise_section_inner (hK_sec x) (b (i : ι))).1
    have h_congr : (fun y => K (x, y) * (b (i : ι) : X → 𝕜) y) =ᵐ[μ]
        fun y => K (x, y) * φ_nz i y := by
      filter_upwards [hφ_nz_ae i] with y hy
      rw [hy]
    refine ⟨h_int_b.congr h_congr, ?_⟩
    rw [integral_congr_ae h_congr.symm]
    simp only [φ_nz]
    rw [mul_inv_cancel_left₀ hμ_ne]
  let lam : S → ℝ := fun m => μ_eig (σ m : ι)
  let φ : S → X → 𝕜 := fun m => φ_nz (σ m)
  have hφ : ∀ m : S, MemLp (φ m) 2 μ :=
    fun m => (Lp.memLp (b (σ m : ι))).ae_eq (hφ_nz_ae (σ m)).symm
  have hφ_toLp : ∀ m : S, (hφ m).toLp (φ m) = b (σ m : ι) := by
    intro m
    rw [Lp.ext_iff]
    exact (hφ m).coeFn_toLp.trans (hφ_nz_ae (σ m))
  refine ⟨S, lam, φ, hφ, hS_shape, (fun m => (σ m).2), h_anti, ?_, ?_, ?_, ?_⟩
  · have h_eq : (fun m : S => (hφ m).toLp (φ m)) =
        fun m : S => b ((Subtype.val ∘ σ) m) := by
      ext m : 1
      exact hφ_toLp m
    rw [h_eq]
    exact b.orthonormal.comp (Subtype.val ∘ σ) (Subtype.val_injective.comp σ.injective)
  · intro m
    rw [hφ_toLp m]
    exact hb_eig (σ m : ι)
  · intro m x
    exact hφ_nz_pt (σ m) x
  · intro g
    obtain ⟨h_abs_sum, h_unif_abs, h_unif_val, h_hasSum, h_int_g, h_ae_f, h_ae_int⟩ :=
      hilbertSchmidt_expansion_of_hilbertBasis μ K hK hK_symm hK_sec hK_bdd b μ_eig hb_eig
        φ_nz hφ_nz_ae (fun i x => (hφ_nz_pt i x).2) g
    let f := A g
    let c_S : S → 𝕜 := fun m => ⟪(hφ m).toLp (φ m), f⟫_𝕜
    let c_nz : I_nz → 𝕜 := fun i => ⟪b (i : ι), f⟫_𝕜
    have hc_eq : ∀ m : S, c_S m = c_nz (σ m) := by
      intro m
      simp only [c_S, c_nz, hφ_toLp m]
    have h_term : ∀ (m : S) (x : X), c_S m * φ m x = c_nz (σ m) * φ_nz (σ m) x :=
      fun m x => by rw [hc_eq m]
    have h_tsum_abs : ∀ x : X,
        (∑' m : S, ‖c_S m * φ m x‖) = ∑' i : I_nz, ‖c_nz i * φ_nz i x‖ := by
      intro x
      simp_rw [h_term]
      exact σ.tsum_eq (fun i => ‖c_nz i * φ_nz i x‖)
    have h_tsum_val : ∀ x : X,
        (∑' m : S, c_S m * φ m x) = ∑' i : I_nz, c_nz i * φ_nz i x := by
      intro x
      simp_rw [h_term]
      exact σ.tsum_eq (fun i => c_nz i * φ_nz i x)
    have h_map_atTop : Tendsto (fun s : Finset S => s.map σ.toEmbedding) atTop atTop := by
      rw [tendsto_atTop]
      intro u
      refine eventually_atTop.mpr ⟨u.map σ.symm.toEmbedding, fun s hs => ?_⟩
      intro i hi
      have hi' : σ.symm i ∈ u.map σ.symm.toEmbedding := Finset.mem_map_of_mem _ hi
      have hi_s : σ.symm i ∈ s := hs hi'
      simpa using Finset.mem_map_of_mem σ.toEmbedding hi_s
    have hS_unif_abs : TendstoUniformly
        (fun s : Finset S => fun x => ∑ m ∈ s, ‖c_S m * φ m x‖)
        (fun x => ∑' m : S, ‖c_S m * φ m x‖) atTop := by
      rw [Metric.tendstoUniformly_iff] at h_unif_abs ⊢
      intro ε hε
      filter_upwards [h_map_atTop (h_unif_abs ε hε)] with s hs x
      rw [h_tsum_abs x]
      have h_sum_eq : (∑ m ∈ s, ‖c_S m * φ m x‖) =
          ∑ i ∈ s.map σ.toEmbedding, ‖c_nz i * φ_nz i x‖ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [h_term]
      rw [h_sum_eq]
      exact hs x
    have hS_unif_val : TendstoUniformly
        (fun s : Finset S => fun x => ∑ m ∈ s, c_S m * φ m x)
        (fun x => ∑' m : S, c_S m * φ m x) atTop := by
      rw [Metric.tendstoUniformly_iff] at h_unif_val ⊢
      intro ε hε
      filter_upwards [h_map_atTop (h_unif_val ε hε)] with s hs x
      rw [h_tsum_val x]
      have h_sum_eq : (∑ m ∈ s, c_S m * φ m x) =
          ∑ i ∈ s.map σ.toEmbedding, c_nz i * φ_nz i x := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [h_term]
      rw [h_sum_eq]
      exact hs x
    have hS_hasSum : HasSum (fun m : S => c_S m • (hφ m).toLp (φ m)) f := by
      have h_eq_fn : (fun m : S => c_S m • (hφ m).toLp (φ m)) =
          (fun i : I_nz => c_nz i • b (i : ι)) ∘ σ := by
        ext m : 1
        simp [hc_eq m, hφ_toLp m]
      rw [h_eq_fn]
      exact σ.hasSum_iff.mpr h_hasSum
    refine ⟨?_, hS_unif_abs, hS_unif_val, hS_hasSum, h_int_g, ?_, ?_⟩
    · intro x
      have h_norm_fn : (fun m : S => ‖c_S m * φ m x‖) =
          (fun i : I_nz => ‖c_nz i * φ_nz i x‖) ∘ σ := by
        ext m
        simp [h_term]
      rw [h_norm_fn]
      exact σ.summable_iff.mpr (h_abs_sum x)
    · filter_upwards [h_ae_f] with x hx
      rw [h_tsum_val x]
      exact hx
    · filter_upwards [h_ae_int] with x hx
      rw [h_tsum_val x]
      exact hx

/-- **Pointwise everywhere Hilbert–Schmidt expansion for continuous kernels**
(`Hilbert-Schmidt-Expansion-Continuous`; Friedman, Section 6.9, Theorem 6.9.1 and Theorem 6.9.2,
pp. 238–241):
Let `X` be a compact second-countable topological space equipped with a finite measure `μ` that is
positive on nonempty open sets (`[μ.IsOpenPosMeasure]`), and let `K : X × X → 𝕜` be continuous and
Hermitian-symmetric (`∀ x y, K (x, y) = conj (K (y, x))`). Then `K ∈ L²(μ × μ)` and there exist
an ordered sequence of non-zero real eigenvalues `lam : S → ℝ` and **continuous** orthonormal
eigenfunctions `φ : S → X → 𝕜` such that for every `g ∈ L²(μ)`, with `f = A g` and
`c m = ⟪(hφ m).toLp (φ m), f⟫_𝕜`, the series `∑ m, c m * φ m x` converges uniformly and absolutely
on `X` and its sum equals `∫ y, K (x, y) * g y ∂μ` **at every point `x : X`**. -/
theorem hilbertSchmidt_expansion_continuous
    {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (K : X × X → 𝕜) (hK_cont : Continuous K)
    (hK_symm : ∀ x y : X, K (x, y) = conj (K (y, x))) :
    ∃ (hK : MemLp K 2 (μ.prod μ))
      (S : Set ℕ) (lam : S → ℝ) (φ : S → X → 𝕜) (hφ : ∀ m : S, MemLp (φ m) 2 μ),
      ((∃ N : ℕ, S = Set.Iio N) ∨ S = Set.univ) ∧
      (∀ m : S, lam m ≠ 0) ∧
      Antitone (fun m : S => |lam m|) ∧
      (∀ m : S, Continuous (φ m)) ∧
      Orthonormal 𝕜 (fun m : S => (hφ m).toLp (φ m)) ∧
      (∀ (m : S) (x : X), Integrable (fun y => K (x, y) * φ m y) μ ∧
        ∫ y, K (x, y) * φ m y ∂μ = (lam m : 𝕜) * φ m x) ∧
      ∀ g : Lp 𝕜 2 μ,
        let A := hilbertSchmidtOperator μ μ K hK
        let f := A g
        let c : S → 𝕜 := fun m => ⟪(hφ m).toLp (φ m), f⟫_𝕜
        (∀ x : X, Summable fun m : S => ‖c m * φ m x‖) ∧
        TendstoUniformly
          (fun s : Finset S => fun x => ∑ m ∈ s, ‖c m * φ m x‖)
          (fun x => ∑' m : S, ‖c m * φ m x‖) atTop ∧
        TendstoUniformly
          (fun s : Finset S => fun x => ∑ m ∈ s, c m * φ m x)
          (fun x => ∫ y, K (x, y) * (g : X → 𝕜) y ∂μ) atTop ∧
        (∀ x : X, Integrable (fun y => K (x, y) * (g : X → 𝕜) y) μ) ∧
        ∀ x : X, ∑' m : S, c m * φ m x = ∫ y, K (x, y) * (g : X → 𝕜) y ∂μ := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  let M := max B 0
  have hM_bound : ∀ p : X × X, ‖K p‖ ≤ M :=
    fun p => (hB p (Set.mem_univ p)).trans (le_max_left B 0)
  have hK : MemLp K 2 (μ.prod μ) :=
    MemLp.of_bound hK_cont.aestronglyMeasurable M (Eventually.of_forall hM_bound)
  have hK_sec : ∀ x : X, MemLp (fun y => K (x, y)) 2 μ := fun x =>
    MemLp.of_bound (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      M (Eventually.of_forall fun y => hM_bound (x, y))
  have hK_bdd : ∃ C : ℝ, ∀ x : X, ∫ y, ‖K (x, y)‖ ^ 2 ∂μ ≤ C := by
    refine ⟨∫ _ : X, M ^ 2 ∂μ, fun x => ?_⟩
    refine integral_mono ((memLp_two_iff_integrable_sq_norm
      (hK_sec x).aestronglyMeasurable).mp (hK_sec x)) (integrable_const (M ^ 2)) fun y => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (hM_bound (x, y)) 2
  have hK_symm_ae : K =ᵐ[μ.prod μ] fun p => conj (K p.swap) :=
    Eventually.of_forall fun ⟨x, y⟩ => hK_symm x y
  have h_int_cont : ∀ h : Lp 𝕜 2 μ,
      Continuous (fun x : X => ∫ y, K (x, y) * (h : X → 𝕜) y ∂μ) := by
    intro h
    have hh_int : Integrable (h : X → 𝕜) μ := by
      have hh_on := integrableOn_Lp_of_measure_ne_top h fact_one_le_two_ennreal.elim
        (measure_ne_top μ Set.univ)
      rwa [IntegrableOn, Measure.restrict_univ] at hh_on
    rw [continuous_iff_continuousAt]
    intro x₀
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => M * ‖(h : X → 𝕜) y‖)
      (Eventually.of_forall fun x =>
        (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable h))
      (Eventually.of_forall fun x => Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM_bound (x, y)) (norm_nonneg _))
      (hh_int.norm.const_mul M)
      (Eventually.of_forall fun y =>
        ((hK_cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt)
  obtain ⟨S, lam, φ, hφ, hS_shape, hlam_ne, h_anti, hortho, _, hφ_pt, h_exp⟩ :=
    hilbertSchmidt_expansion μ K hK hK_symm_ae hK_sec hK_bdd
  have hφ_cont : ∀ m : S, Continuous (φ m) := by
    intro m
    have hμ_ne : (lam m : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hlam_ne m)
    have h_eq : φ m = fun x : X =>
        (lam m : 𝕜)⁻¹ * ∫ y, K (x, y) * ((hφ m).toLp (φ m) : X → 𝕜) y ∂μ := by
      ext x
      have h_congr : ∫ y, K (x, y) * ((hφ m).toLp (φ m) : X → 𝕜) y ∂μ =
          ∫ y, K (x, y) * φ m y ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hφ m).coeFn_toLp] with y hy
        rw [hy]
      rw [h_congr, (hφ_pt m x).2, inv_mul_cancel_left₀ hμ_ne]
    rw [h_eq]
    exact continuous_const.mul (h_int_cont ((hφ m).toLp (φ m)))
  refine ⟨hK, S, lam, φ, hφ, hS_shape, hlam_ne, h_anti, hφ_cont, hortho, hφ_pt, ?_⟩
  intro g
  obtain ⟨h_abs_sum, h_unif_abs, h_unif_val, _, h_int_g, _, h_ae_int⟩ := h_exp g
  let A := hilbertSchmidtOperator μ μ K hK
  let f := A g
  let c : S → 𝕜 := fun m => ⟪(hφ m).toLp (φ m), f⟫_𝕜
  have hS_cont : Continuous (fun x : X => ∑' m : S, c m * φ m x) := by
    refine h_unif_val.continuous (Eventually.of_forall fun s => ?_).frequently
    exact continuous_finsetSum s fun m _ => continuous_const.mul (hφ_cont m)
  have h_eq_everywhere : (fun x : X => ∑' m : S, c m * φ m x) =
      fun x : X => ∫ y, K (x, y) * (g : X → 𝕜) y ∂μ :=
    (hS_cont.ae_eq_iff_eq μ (h_int_cont g)).mp h_ae_int
  refine ⟨h_abs_sum, h_unif_abs, ?_, h_int_g, fun x => congrFun h_eq_everywhere x⟩
  rwa [← h_eq_everywhere]

end AnalysisBase.FunctionalAnalysis
