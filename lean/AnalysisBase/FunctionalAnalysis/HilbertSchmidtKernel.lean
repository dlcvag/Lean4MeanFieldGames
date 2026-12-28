/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.FunctionalAnalysis.HilbertSchmidtKernel

/-!
# Integral Operators with Square-Integrable (Hilbert–Schmidt) Kernels

Following Friedman, *Foundations of Modern Analysis* (`friedmanFoundationsModernAnalysis1982`,
Problem 4.4.9 on p. 138, Problem 5.1.4 on p. 188, and Section 6.9 on pp. 237–238), let `(X, μ)`
and `(Y, ν)` be `σ`-finite measure spaces and let `𝕜` be `ℝ` or `ℂ` (`[RCLike 𝕜]`). A
square-integrable kernel `K : X × Y → 𝕜` (`MemLp K 2 (μ.prod ν)`) defines a continuous linear
integral operator `hilbertSchmidtOperator μ ν K hK : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ` characterized by
`((T f) x) = ∫ y, K (x, y) * f y ∂ν` for `μ`-almost every `x : X`:

* `hilbertSchmidtOperator`: the bounded linear operator `Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ` associated with a
  kernel `K ∈ L²(μ × ν)` (Problem 4.4.9, p. 138; eq. (6.9.1), p. 237).
* `hilbertSchmidtOperator_integrable_ae`: for every `f : Lp 𝕜 2 ν`, `y ↦ K (x, y) * f y` is
  `ν`-integrable for `μ`-almost every `x : X`, ensuring the pointwise integral is non-vacuous.
* `hilbertSchmidtOperator_coeFn_ae`: `(hilbertSchmidtOperator μ ν K hK f : X → 𝕜)` agrees
  `μ`-almost everywhere with `x ↦ ∫ y, K (x, y) * f y ∂ν`.
* `norm_hilbertSchmidtOperator_le`: operator norm bound `‖T‖ ≤ ‖K‖_{L²(μ × ν)}`
  (Problem 4.4.9, p. 138).
* `hilbertSchmidtOperator_summable_norm_sq` and `hilbertSchmidtOperator_isCompactOperator`:
  `∑ i, ‖T (b i)‖²` is summable for every Hilbert basis `b` of `Lp 𝕜 2 ν`, and `T` is a compact
  operator (Problem 5.1.4, p. 188; Section 6.9, p. 238).
* `adjoint_hilbertSchmidtOperator` and `hilbertSchmidtOperator_isSelfAdjoint_iff`: the Hilbert-space
  adjoint of `T` is the integral operator with conjugate-transposed kernel
  `(y, x) ↦ conj (K (x, y))`, and for `(X, μ) = (Y, ν)` the operator `T` is self-adjoint if and
  only if `K (x, y) = conj (K (y, x))` for `(μ.prod μ)`-almost every `(x, y)`
  (Section 6.9, p. 238).

Where Friedman states Problem 5.1.4 on bounded closed subsets of `ℝⁿ` with Lebesgue measure and
Section 6.9 on a bounded open set `Ω ⊆ ℝⁿ` over `ℂ`, the proofs use only `σ`-finiteness (for
Fubini–Tonelli on product measures) and Hilbert-space structure over `𝕜` (`ℝ` or `ℂ`), so we
state the results in that setting per Section 14 of `plan.md`.
-/

namespace AnalysisBase.FunctionalAnalysis

open scoped InnerProductSpace Topology ComplexConjugate ENNReal
open MeasureTheory Filter Set

section Helpers

/-- Any bounded linear operator between Hilbert spaces over `𝕜` (`ℝ` or `ℂ`) satisfying
`∑ i, ‖T (b i)‖² < ∞` for a Hilbert basis `b` of the domain is a compact operator. -/
private theorem isCompactOperator_of_summable_norm_sq_hilbertBasis_rclike
    {E F ι 𝕜 : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (h_sum : Summable fun i : ι => ‖T (b i)‖ ^ 2) :
    IsCompactOperator T := by
  classical
  let R : ι → E →L[𝕜] F := fun i => (innerSL 𝕜 (b i)).smulRight (T (b i))
  let T_s : Finset ι → E →L[𝕜] F := fun s => ∑ i ∈ s, R i
  have hR_compact : ∀ i : ι, IsCompactOperator (R i) := by
    intro i
    have h_dom : IsCompactOperator (innerSL 𝕜 (b i)) :=
      isCompactOperator_of_locallyCompactSpace_dom (innerSL 𝕜 (b i))
    exact h_dom.clm_comp ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (T (b i)))
  have hTs_compact : ∀ s : Finset ι, IsCompactOperator (T_s s) := fun s =>
    (compactOperator (RingHom.id 𝕜) E F).sum_mem fun i _ => hR_compact i
  refine isCompactOperator_of_tendsto (l := atTop) (F := T_s) ?_ (Eventually.of_forall hTs_compact)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let rem : Finset ι → ℝ :=
    fun s => Real.sqrt ((∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2)
  have h_rem_tendsto : Tendsto rem atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : Finset ι => (∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2)
        atTop (𝓝 ((∑' i : ι, ‖T (b i)‖ ^ 2) - ∑' i : ι, ‖T (b i)‖ ^ 2)) :=
      tendsto_const_nhds.sub h_sum.hasSum
    rw [sub_self] at h1
    simpa [rem, Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) h_rem_tendsto
  rw [norm_sub_rev]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
  have h_hasSum_u : HasSum (fun i : ι => R i u) (T u) := by
    have h_repr := T.hasSum (b.hasSum_repr u)
    convert h_repr using 1
    ext i
    simp [R, b.repr_apply_apply]
  have h_tendsto_u : Tendsto (fun t : Finset ι => ‖(∑ i ∈ t, R i u) - T_s s u‖)
      atTop (𝓝 ‖(T - T_s s) u‖) := by
    simpa [ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply] using
      (Tendsto.sub h_hasSum_u tendsto_const_nhds).norm
  refine le_of_tendsto h_tendsto_u ?_
  filter_upwards [eventually_ge_atTop s] with t hst
  have h_sdiff : (∑ i ∈ t, R i u) - T_s s u = ∑ i ∈ t \ s, R i u := by
    simp only [T_s, FunLike.coe_sum, Finset.sum_apply]
    exact (Finset.sum_sdiff_eq_sub hst).symm
  rw [h_sdiff]
  have h_tri : ‖∑ i ∈ t \ s, R i u‖ ≤ ∑ i ∈ t \ s, ‖⟪b i, u⟫_𝕜‖ * ‖T (b i)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp [R, norm_smul]
  have h_cs : (∑ i ∈ t \ s, ‖⟪b i, u⟫_𝕜‖ * ‖T (b i)‖) ≤
      Real.sqrt (∑ i ∈ t \ s, ‖⟪b i, u⟫_𝕜‖ ^ 2) *
        Real.sqrt (∑ i ∈ t \ s, ‖T (b i)‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt (t \ s) (fun i => ‖⟪b i, u⟫_𝕜‖) (fun i => ‖T (b i)‖)
  have h_bessel : Real.sqrt (∑ i ∈ t \ s, ‖⟪b i, u⟫_𝕜‖ ^ 2) ≤ ‖u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg u)]
    exact Real.sqrt_le_sqrt (b.orthonormal.sum_inner_products_le (s := t \ s) u)
  have h_tail : Real.sqrt (∑ i ∈ t \ s, ‖T (b i)‖ ^ 2) ≤ rem s := by
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.sum_sdiff_eq_sub hst]
    exact sub_le_sub_right (h_sum.sum_le_tsum t fun _ _ => sq_nonneg _) _
  calc
    ‖∑ i ∈ t \ s, R i u‖ ≤
        Real.sqrt (∑ i ∈ t \ s, ‖⟪b i, u⟫_𝕜‖ ^ 2) *
          Real.sqrt (∑ i ∈ t \ s, ‖T (b i)‖ ^ 2) := h_tri.trans h_cs
    _ ≤ ‖u‖ * rem s := mul_le_mul h_bessel h_tail (Real.sqrt_nonneg _) (norm_nonneg u)
    _ = rem s * ‖u‖ := mul_comm _ _

end Helpers

/-- For a square-integrable kernel `K ∈ L²(μ × ν)` and any `f ∈ L²(ν)`, the section
`y ↦ K (x, y) * f y` is `ν`-integrable for `μ`-almost every `x : X` (Friedman, Problem 4.4.9,
p. 138, and Section 6.9, p. 237). -/
theorem hilbertSchmidtOperator_integrable_ae
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X × Y → 𝕜) (hK : MemLp K 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    ∀ᵐ x ∂μ, Integrable (fun y => K (x, y) * (f : Y → 𝕜) y) ν := by
  filter_upwards [kernel_slice_memLp_ae μ ν hK] with x hx
  exact (section_integrable_and_inner hx f).1

/-- Almost-everywhere integral formula for `hilbertSchmidtOperator`: for every `f ∈ L²(ν)`,
`(hilbertSchmidtOperator μ ν K hK f) x = ∫ y, K (x, y) * f y ∂ν` for `μ`-almost every `x : X`
(Friedman, Problem 4.4.9, p. 138, and Section 6.9, eq. (6.9.1), p. 237). -/
theorem hilbertSchmidtOperator_coeFn_ae
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X × Y → 𝕜) (hK : MemLp K 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    (hilbertSchmidtOperator μ ν K hK f : X → 𝕜) =ᵐ[μ]
      fun x => ∫ y, K (x, y) * (f : Y → 𝕜) y ∂ν := by
  change ((kernel_output_memLp_and_bound μ ν hK f).1.toLp
    (fun x => ∫ y, K (x, y) * (f : Y → 𝕜) y ∂ν) : X → 𝕜) =ᵐ[μ] _
  exact (kernel_output_memLp_and_bound μ ν hK f).1.coeFn_toLp

/-- **Friedman Problem 4.4.9 (p. 138)**: the operator norm of `hilbertSchmidtOperator μ ν K hK` is
at most the `L²(μ × ν)` norm of `K`. -/
theorem norm_hilbertSchmidtOperator_le
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X × Y → 𝕜) (hK : MemLp K 2 (μ.prod ν)) :
    ‖hilbertSchmidtOperator μ ν K hK‖ ≤ ‖hK.toLp K‖ :=
  LinearMap.mkContinuous_norm_le (hilbertSchmidtLinearMap μ ν K hK) (norm_nonneg _)
    (hilbertSchmidtLinearMap_bound μ ν K hK)

/-- For every Hilbert basis `b` of `Lp 𝕜 2 ν`, the squared norms
`‖hilbertSchmidtOperator μ ν K hK (b i)‖ ^ 2` are summable, with sum bounded by `‖K‖_{L²(μ × ν)}²`
(Hilbert–Schmidt property; Friedman, Problem 5.1.4, p. 188, and Section 6.9, p. 238). -/
theorem hilbertSchmidtOperator_summable_norm_sq
    {X Y ι 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X × Y → 𝕜) (hK : MemLp K 2 (μ.prod ν))
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) :
    Summable fun i : ι => ‖hilbertSchmidtOperator μ ν K hK (b i)‖ ^ 2 := by
  let T := hilbertSchmidtOperator μ ν K hK
  have hK_sq : Integrable (fun z : X × Y => ‖K z‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp hK
  have hK_int_x : Integrable (fun x => ∫ y, ‖K (x, y)‖ ^ 2 ∂ν) μ := hK_sq.integral_prod_left
  have hK_norm_sq : ∫ x, (∫ y, ‖K (x, y)‖ ^ 2 ∂ν) ∂μ = ‖hK.toLp K‖ ^ 2 := by
    rw [← integral_prod _ hK_sq, l2_norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hK.coeFn_toLp] with z hz
    rw [hz]
  refine summable_of_sum_le (c := ‖hK.toLp K‖ ^ 2) (fun _ => sq_nonneg _) fun s => ?_
  let F : Lp 𝕜 2 ν → X → 𝕜 := fun u x => ∫ y, K (x, y) * (u : Y → 𝕜) y ∂ν
  have hF_sq_int : ∀ u : Lp 𝕜 2 ν, Integrable (fun x => ‖F u x‖ ^ 2) μ := fun u => by
    have h_mem := (kernel_output_memLp_and_bound μ ν hK u).1
    exact (memLp_two_iff_integrable_sq_norm h_mem.aestronglyMeasurable).mp h_mem
  have h_sum_int : (∑ i ∈ s, ‖T (b i)‖ ^ 2) = ∫ x, (∑ i ∈ s, ‖F (b i) x‖ ^ 2) ∂μ := by
    rw [integral_finsetSum s fun i _ => hF_sq_int (b i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [l2_norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hilbertSchmidtOperator_coeFn_ae μ ν K hK (b i)] with x hx
    rw [hx]
  rw [h_sum_int, ← hK_norm_sq]
  refine integral_mono_ae (integrable_finsetSum s fun i _ => hF_sq_int (b i)) hK_int_x ?_
  filter_upwards [kernel_slice_memLp_ae μ ν hK] with x hx
  set k_conj := (memLp_two_conj hx).toLp (fun y => conj (K (x, y)))
  have h_kx_sq : ‖k_conj‖ ^ 2 = ∫ y, ‖K (x, y)‖ ^ 2 ∂ν := by
    rw [l2_norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_conj hx).coeFn_toLp] with y hy
    rw [hy, RCLike.norm_conj]
  rw [← h_kx_sq]
  have h_eq_sum : (∑ i ∈ s, ‖F (b i) x‖ ^ 2) = ∑ i ∈ s, ‖⟪b i, k_conj⟫_𝕜‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨_, h_in, _⟩ := section_integrable_and_inner hx (b i)
    have h_norm_symm : ‖⟪k_conj, b i⟫_𝕜‖ = ‖⟪b i, k_conj⟫_𝕜‖ := by
      rw [← inner_conj_symm (b i) k_conj, RCLike.norm_conj]
    rw [show F (b i) x = ∫ y, K (x, y) * (b i : Y → 𝕜) y ∂ν from rfl, h_in, h_norm_symm]
  rw [h_eq_sum]
  exact b.orthonormal.sum_inner_products_le k_conj

/-- **Friedman Problem 5.1.4 (p. 188) and Section 6.9 (p. 238)**
(`Hilbert-Schmidt-Kernel-Compact`):
For `σ`-finite measure spaces `(X, μ)` and `(Y, ν)` and a square-integrable kernel
`K ∈ L²(μ × ν)`, the integral operator `hilbertSchmidtOperator μ ν K hK` from `L²(ν)` into
`L²(μ)` is a compact operator. -/
theorem hilbertSchmidtOperator_isCompactOperator
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X × Y → 𝕜) (hK : MemLp K 2 (μ.prod ν)) :
    IsCompactOperator (hilbertSchmidtOperator μ ν K hK) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  exact isCompactOperator_of_summable_norm_sq_hilbertBasis_rclike
    (hilbertSchmidtOperator μ ν K hK) b (hilbertSchmidtOperator_summable_norm_sq μ ν K hK b)

section AdjointAndSelfAdjoint

/-- If `K ∈ L²(μ × ν)` on `σ`-finite measure spaces, then the conjugate-transposed kernel
`(y, x) ↦ conj (K (x, y))` belongs to `L²(ν × μ)`. -/
theorem memLp_conj_swap
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν)) :
    MemLp (fun p : Y × X => conj (K p.swap)) 2 (ν.prod μ) := by
  have h_swap : MemLp (fun p : Y × X => K p.swap) 2 (ν.prod μ) :=
    hK.comp_measurePreserving Measure.measurePreserving_swap
  exact memLp_two_conj h_swap

private lemma integrable_kernel_pairing
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν))
    (g : Lp 𝕜 2 μ) (f : Lp 𝕜 2 ν) :
    Integrable (fun z : X × Y => conj ((g : X → 𝕜) z.1) * (K z * (f : Y → 𝕜) z.2))
      (μ.prod ν) := by
  have hg_sq : Integrable (fun x : X => ‖(g : X → 𝕜) x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hf_sq : Integrable (fun y : Y => ‖(f : Y → 𝕜) y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h_prod_meas : AEStronglyMeasurable
      (fun z : X × Y => conj ((g : X → 𝕜) z.1) * (f : Y → 𝕜) z.2) (μ.prod ν) :=
    (RCLike.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable g).comp_fst).mul (Lp.aestronglyMeasurable f).comp_snd
  have h_prod_memLp : MemLp
      (fun z : X × Y => conj ((g : X → 𝕜) z.1) * (f : Y → 𝕜) z.2) 2 (μ.prod ν) := by
    rw [memLp_two_iff_integrable_sq_norm h_prod_meas]
    have h_eq : (fun z : X × Y => ‖conj ((g : X → 𝕜) z.1) * (f : Y → 𝕜) z.2‖ ^ 2) =
        fun z : X × Y => ‖(g : X → 𝕜) z.1‖ ^ 2 * ‖(f : Y → 𝕜) z.2‖ ^ 2 := by
      ext z
      rw [norm_mul, RCLike.norm_conj, mul_pow]
    rw [h_eq]
    exact hg_sq.mul_prod hf_sq
  have h_mul : Integrable
      (fun z : X × Y => K z * (conj ((g : X → 𝕜) z.1) * (f : Y → 𝕜) z.2)) (μ.prod ν) :=
    hK.integrable_mul h_prod_memLp
  refine h_mul.congr (Eventually.of_forall fun z => ?_)
  ring

private lemma inner_hilbertSchmidtOperator_eq_double_integral
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν))
    (g : Lp 𝕜 2 μ) (f : Lp 𝕜 2 ν) :
    ⟪g, hilbertSchmidtOperator μ ν K hK f⟫_𝕜 =
      ∫ z : X × Y, conj ((g : X → 𝕜) z.1) * (K z * (f : Y → 𝕜) z.2) ∂(μ.prod ν) := by
  have h_int := integrable_kernel_pairing μ ν hK g f
  rw [L2.inner_def, integral_prod _ h_int]
  refine integral_congr_ae ?_
  filter_upwards [hilbertSchmidtOperator_coeFn_ae μ ν K hK f] with x hx
  rw [RCLike.inner_apply, hx, mul_comm, ← integral_const_mul]

/-- **Friedman Section 6.9 (p. 238)**: the Hilbert-space adjoint of
`hilbertSchmidtOperator μ ν K hK` is the integral operator with conjugate-transposed kernel
`(y, x) ↦ conj (K (x, y))`. -/
theorem adjoint_hilbertSchmidtOperator
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X × Y → 𝕜) (hK : MemLp K 2 (μ.prod ν)) :
    ContinuousLinearMap.adjoint (hilbertSchmidtOperator μ ν K hK) =
      hilbertSchmidtOperator ν μ (fun p : Y × X => conj (K p.swap)) (memLp_conj_swap μ ν hK) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g f
  have h_rhs := inner_hilbertSchmidtOperator_eq_double_integral μ ν hK g f
  have h_int := integrable_kernel_pairing μ ν hK g f
  rw [h_rhs, L2.inner_def, integral_prod_symm _ h_int]
  refine integral_congr_ae ?_
  filter_upwards [hilbertSchmidtOperator_coeFn_ae ν μ
    (fun p : Y × X => conj (K p.swap)) (memLp_conj_swap μ ν hK) g] with y hy
  rw [RCLike.inner_apply, hy, ← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Prod.swap_prod_mk, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

private lemma hilbertSchmidtOperator_eq_iff_ae_eq
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {K₁ K₂ : X × Y → 𝕜} (hK₁ : MemLp K₁ 2 (μ.prod ν)) (hK₂ : MemLp K₂ 2 (μ.prod ν)) :
    hilbertSchmidtOperator μ ν K₁ hK₁ = hilbertSchmidtOperator μ ν K₂ hK₂ ↔
      K₁ =ᵐ[μ.prod ν] K₂ := by
  constructor
  · intro h_eq
    let D : X × Y → 𝕜 := K₁ - K₂
    have hD : MemLp D 2 (μ.prod ν) := hK₁.sub hK₂
    have hTD_zero : ∀ f : Lp 𝕜 2 ν, hilbertSchmidtOperator μ ν D hD f = 0 := by
      intro f
      have h_sub : hilbertSchmidtOperator μ ν D hD f =
          hilbertSchmidtOperator μ ν K₁ hK₁ f - hilbertSchmidtOperator μ ν K₂ hK₂ f := by
        rw [Lp.ext_iff]
        filter_upwards [hilbertSchmidtOperator_coeFn_ae μ ν D hD f,
          Lp.coeFn_sub (hilbertSchmidtOperator μ ν K₁ hK₁ f) (hilbertSchmidtOperator μ ν K₂ hK₂ f),
          hilbertSchmidtOperator_coeFn_ae μ ν K₁ hK₁ f,
          hilbertSchmidtOperator_coeFn_ae μ ν K₂ hK₂ f,
          hilbertSchmidtOperator_integrable_ae μ ν K₁ hK₁ f,
          hilbertSchmidtOperator_integrable_ae μ ν K₂ hK₂ f] with x hD_x hsub_x h1_x h2_x hi1 hi2
        rw [hD_x, hsub_x, Pi.sub_apply, h1_x, h2_x, ← integral_sub hi1 hi2]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [D, Pi.sub_apply, sub_mul]
      rw [h_sub, h_eq, sub_self]
    have h_rect : ∀ (s : Set X) (t : Set Y),
        MeasurableSet s → μ s ≠ ∞ → MeasurableSet t → ν t ≠ ∞ →
        ∫ z in s ×ˢ t, D z ∂(μ.prod ν) = 0 := by
      intro s t hs hμs ht hνt
      let g : Lp 𝕜 2 μ := indicatorConstLp 2 hs hμs (1 : 𝕜)
      let f : Lp 𝕜 2 ν := indicatorConstLp 2 ht hνt (1 : 𝕜)
      have h_in0 : ⟪g, hilbertSchmidtOperator μ ν D hD f⟫_𝕜 = 0 := by
        rw [hTD_zero f, inner_zero_right]
      rw [inner_hilbertSchmidtOperator_eq_double_integral μ ν hD g f] at h_in0
      rw [← h_in0, ← integral_indicator (hs.prod ht)]
      refine integral_congr_ae ?_
      have hg_ae : (fun z : X × Y => (g : X → 𝕜) z.1) =ᵐ[μ.prod ν]
          fun z : X × Y => s.indicator (fun _ => (1 : 𝕜)) z.1 :=
        Measure.quasiMeasurePreserving_fst.ae_eq_comp
          (@indicatorConstLp_coeFn _ _ _ 2 μ _ s hs hμs (1 : 𝕜))
      have hf_ae : (fun z : X × Y => (f : Y → 𝕜) z.2) =ᵐ[μ.prod ν]
          fun z : X × Y => t.indicator (fun _ => (1 : 𝕜)) z.2 :=
        Measure.quasiMeasurePreserving_snd.ae_eq_comp
          (@indicatorConstLp_coeFn _ _ _ 2 ν _ t ht hνt (1 : 𝕜))
      filter_upwards [hg_ae, hf_ae] with z hgz hfz
      rw [hgz, hfz]
      by_cases hzs : z.1 ∈ s <;> by_cases hzt : z.2 ∈ t <;>
        simp [Set.mem_prod, hzs, hzt]
    suffices hD_zero : D =ᵐ[μ.prod ν] (0 : X × Y → 𝕜) by
      filter_upwards [hD_zero] with z hz
      exact sub_eq_zero.mp hz
    let A := spanningSets μ
    let B := spanningSets ν
    have h_cover : (⋃ p : ℕ × ℕ, A p.1 ×ˢ B p.2) = Set.univ := by
      ext ⟨x, y⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, iff_true, Prod.exists]
      have hx : x ∈ ⋃ n, A n := by rw [iUnion_spanningSets]; trivial
      have hy : y ∈ ⋃ m, B m := by rw [iUnion_spanningSets]; trivial
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
      exact ⟨n, m, hn, hm⟩
    rw [EventuallyEq, ae_iff]
    simp only [Pi.zero_apply]
    have h_sub : {z : X × Y | ¬D z = 0} = ⋃ p : ℕ × ℕ, {z ∈ A p.1 ×ˢ B p.2 | ¬D z = 0} := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_ofPred]
      constructor
      · intro hz
        have hz_mem : z ∈ ⋃ p : ℕ × ℕ, A p.1 ×ˢ B p.2 := by rw [h_cover]; trivial
        rcases Set.mem_iUnion.mp hz_mem with ⟨p, hp⟩
        exact ⟨p, hp, hz⟩
      · rintro ⟨_, _, hz⟩
        exact hz
    rw [h_sub, measure_iUnion_null_iff]
    rintro ⟨n, m⟩
    let R := A n ×ˢ B m
    have hR_meas : MeasurableSet R :=
      (measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν m)
    have hAn_fin : μ (A n) < ∞ := measure_spanningSets_lt_top μ n
    have hBm_fin : ν (B m) < ∞ := measure_spanningSets_lt_top ν m
    have hR_fin : (μ.prod ν) R ≠ ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hAn_fin.ne hBm_fin.ne
    let μR := (μ.prod ν).restrict R
    have hD_int_R : Integrable D μR :=
      (integrableOn_Lp_of_measure_ne_top (hD.toLp D) fact_one_le_two_ennreal.elim
        hR_fin).congr_fun_ae hD.coeFn_toLp.restrict
    have h_all_zero : ∀ E : Set (X × Y), MeasurableSet E → ∫ z in E, D z ∂μR = 0 := by
      intro E hE
      refine MeasurableSpace.induction_on_inter
        (C := fun S _ => ∫ z in S, D z ∂μR = 0)
        generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ E hE
      · rintro _ ⟨s, hs, t, ht, rfl⟩
        rw [Measure.restrict_restrict (hs.prod ht)]
        have h_inter : (s ×ˢ t) ∩ R = (s ∩ A n) ×ˢ (t ∩ B m) := Set.prod_inter_prod
        rw [h_inter]
        exact h_rect (s ∩ A n) (t ∩ B m)
          (hs.inter (measurableSet_spanningSets μ n))
          ((measure_mono Set.inter_subset_right).trans_lt hAn_fin).ne
          (ht.inter (measurableSet_spanningSets ν m))
          ((measure_mono Set.inter_subset_right).trans_lt hBm_fin).ne
      · intro S hS hS_zero
        have h_univ : ∫ z, D z ∂μR = 0 := by
          rw [← Measure.restrict_univ (μ := μR), Measure.restrict_restrict MeasurableSet.univ,
            Set.univ_inter]
          exact h_rect (A n) (B m) (measurableSet_spanningSets μ n) hAn_fin.ne
            (measurableSet_spanningSets ν m) hBm_fin.ne
        have h_add := integral_add_compl hS hD_int_R
        rw [hS_zero, zero_add, h_univ] at h_add
        exact h_add
      · intro f hf_disj hf_meas hf_zero
        rw [integral_iUnion hf_meas hf_disj hD_int_R.integrableOn]
        simp [hf_zero]
    have h_ae_R : D =ᵐ[μR] 0 :=
      hD_int_R.ae_eq_zero_of_forall_setIntegral_eq_zero fun E hE _ => h_all_zero E hE
    rw [EventuallyEq, ae_restrict_iff' hR_meas, ae_iff] at h_ae_R
    convert h_ae_R using 2
    ext z
    simp [R, and_assoc]
  · intro h_ae
    ext f : 1
    rw [Lp.ext_iff]
    have h_ae_prod : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, K₁ (x, y) = K₂ (x, y) :=
      Measure.ae_ae_of_ae_prod h_ae
    filter_upwards [hilbertSchmidtOperator_coeFn_ae μ ν K₁ hK₁ f,
      hilbertSchmidtOperator_coeFn_ae μ ν K₂ hK₂ f, h_ae_prod] with x hx₁ hx₂ hxy
    rw [hx₁, hx₂]
    refine integral_congr_ae ?_
    filter_upwards [hxy] with y hy
    rw [hy]

/-- **Friedman Section 6.9 (p. 238)** (`Hilbert-Schmidt-Kernel-Self-Adjoint`):
Let `(X, μ)` be a `σ`-finite measure space and let `K ∈ L²(μ × μ)` be a square-integrable kernel.
The integral operator `hilbertSchmidtOperator μ μ K hK` on `L²(μ)` is self-adjoint if and only if
`K` is Hermitian-symmetric almost everywhere, i.e., `K (x, y) = conj (K (y, x))` for
`(μ.prod μ)`-almost every `(x, y)`. -/
theorem hilbertSchmidtOperator_isSelfAdjoint_iff
    {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) [SigmaFinite μ]
    (K : X × X → 𝕜) (hK : MemLp K 2 (μ.prod μ)) :
    IsSelfAdjoint (hilbertSchmidtOperator μ μ K hK) ↔
      K =ᵐ[μ.prod μ] fun p => conj (K p.swap) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
    adjoint_hilbertSchmidtOperator μ μ K hK, eq_comm,
    hilbertSchmidtOperator_eq_iff_ae_eq μ μ hK (memLp_conj_swap μ μ hK)]

end AdjointAndSelfAdjoint

end AnalysisBase.FunctionalAnalysis
