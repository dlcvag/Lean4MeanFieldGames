/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzTraceZeroChart
import AnalysisBase.Sobolev.LipschitzTraceCalculus

/-!
# Functions of zero trace

For a bounded open set `Ω ⊆ ℝ^(n+1)` with Lipschitz boundary and `1 ≤ p < ∞`,
`u ∈ W^{1,p}_0(Ω)` if and only if `Tu = 0` (Evans, *Partial Differential Equations*, 2nd ed.,
§5.5, Theorem 2).

* If `u ∈ W^{1,p}_0(Ω)`: test functions on `Ω` vanish on `∂Ω`, so their trace is `0`
  (`lipschitzTrace_ae_eq_of_continuousOn`), and the trace is continuous (Step 1 of Evans's proof).
* If `Tu = 0`: a smooth partition of unity subordinate to `Ω` and finitely many chart balls
  `B(x, r_x / 4)` splits `u` into an interior piece, which lies in `W^{1,p}_0(Ω)`
  (`TauCeti.W1p.mem_w1p0Submodule_of_isCompact`), and pieces `ψ_x u` supported in one chart, of
  trace `ψ_x Tu = 0` (`lipschitzTrace_mul_ae_eq`), which lie in `W^{1,p}_0(Ω)` by
  `mem_w1p0Submodule_of_trace_eq_zero_of_chart` (Steps 2 and 3).

## Main results

* `lipschitzTrace_eq_zero_of_mem_w1p0Submodule`, `mem_w1p0Submodule_of_lipschitzTrace_eq_zero`,
  `mem_w1p0Submodule_iff_lipschitzTrace_eq_zero`.
-/

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff Topology Gradient Manifold Distributions

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains AnalysisBase.Domains.LipschitzChart

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Functions of `W^{1,p}_0(Ω)` have zero trace** (Evans, §5.5, Theorem 2, proof, Step 1). -/
theorem lipschitzTrace_eq_zero_of_mem_w1p0Submodule
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    {u : W1p volume Ω p} (hu : u ∈ w1p0Submodule volume Ω p) : lipschitzTrace hb hΩ p u = 0 := by
  have hsub := TauCeti.w1p0Submodule_subset_of_isClosed
    (s := {u : W1p volume Ω p | lipschitzTrace hb hΩ p u = 0})
    (isClosed_eq (lipschitzTrace hb hΩ p).continuous continuous_const) ?_
  · exact hsub hu
  intro ψ
  change lipschitzTrace hb hΩ p _ = 0
  have hval : (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω p ψ) :
      Ambient (n + 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        (ψ : Ambient (n + 1) → ℝ) := by
    rw [TauCeti.W1p.value_ofTestFunctionₗ]
    exact TauCeti.testFunctionLp_apply_ae p ψ
  have h := lipschitzTrace_ae_eq_of_continuousOn hb hΩ hp _ ψ.continuous.continuousOn hval
  refine Lp.ext ?_
  filter_upwards [h, ae_restrict_mem isClosed_frontier.measurableSet,
    Lp.coeFn_zero ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))] with z h1 h2 h3
  rw [h1, h3]
  by_contra hne
  have hzΩ : z ∈ (Ω : Set (Ambient (n + 1))) := ψ.tsupport_subset (subset_tsupport _ hne)
  rw [Ω.isOpen.frontier_eq] at h2
  exact h2.2 hzΩ

/-- A sum of `W^{1,p}` functions has, almost everywhere, the sum of the values. -/
theorem value_finsetSum_ae {ι : Type*} (s : Finset ι) (f : ι → W1p volume Ω p) :
    (TauCeti.W1p.value (∑ i ∈ s, f i) : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        fun z => ∑ i ∈ s, TauCeti.W1p.value (f i) z := by
  have h := Lp.coeFn_finsetSum s fun i => TauCeti.W1p.value (f i)
  rw [← TauCeti.W1p.valueL_apply, map_sum]
  simp only [TauCeti.W1p.valueL_apply]
  filter_upwards [h] with z hz
  rw [hz, Finset.sum_apply]

set_option maxHeartbeats 4000000 in
-- a long proof: the partition of unity and one piece per chart
/-- **Functions of zero trace lie in `W^{1,p}_0(Ω)`** (Evans, §5.5, Theorem 2, proof, Steps 2
and 3). -/
theorem mem_w1p0Submodule_of_lipschitzTrace_eq_zero
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    {u : W1p volume Ω p} (hu : lipschitzTrace hb hΩ p u = 0) : u ∈ w1p0Submodule volume Ω p := by
  classical
  have hΩm : MeasurableSet (Ω : Set (Ambient (n + 1))) := Ω.isOpen.measurableSet
  have hfr : IsCompact (frontier (Ω : Set (Ambient (n + 1)))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  choose c hc using fun x : frontier (Ω : Set (Ambient (n + 1))) => hΩ x x.2
  obtain ⟨t, ht⟩ := hfr.elim_finite_subcover
    (fun x : frontier (Ω : Set (Ambient (n + 1))) =>
      ball (x : Ambient (n + 1)) ((c x).radius / 4))
    (fun x => isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (by linarith [(c ⟨y, hy⟩).radius_pos])⟩)
  let U : Option t → Set (Ambient (n + 1)) := fun i =>
    i.elim (Ω : Set (Ambient (n + 1))) fun x =>
      ball ((x.1 : frontier (Ω : Set (Ambient (n + 1)))) : Ambient (n + 1)) ((c x.1).radius / 4)
  have hUo : ∀ i, IsOpen (U i) := by
    rintro (_ | x)
    · exact Ω.isOpen
    · exact isOpen_ball
  have hUb : ∀ i, Bornology.IsBounded (U i) := by
    rintro (_ | x)
    · exact hb
    · exact isBounded_ball
  have hcov : closure (Ω : Set (Ambient (n + 1))) ⊆ ⋃ i, U i := by
    intro y hy
    by_cases hyΩ : y ∈ (Ω : Set (Ambient (n + 1)))
    · exact mem_iUnion.2 ⟨none, hyΩ⟩
    · have hyf : y ∈ frontier (Ω : Set (Ambient (n + 1))) := by
        rw [Ω.isOpen.frontier_eq]
        exact ⟨hy, hyΩ⟩
      have h := ht hyf
      simp only [mem_iUnion] at h
      obtain ⟨x, hx, hyx⟩ := h
      exact mem_iUnion.2 ⟨some ⟨x, hx⟩, hyx⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (ι := Option t)
    𝓘(ℝ, Ambient (n + 1)) isClosed_closure U hUo hcov
  have hψ : ∀ i, ContDiff ℝ ∞ (fun y => f i y) := fun i =>
    contMDiff_iff_contDiff.1 (f i).contMDiff
  have hψc : ∀ i, HasCompactSupport (fun y => f i y) := fun i =>
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hUb i).subset (hf i))
  have hsum : ∀ y ∈ (Ω : Set (Ambient (n + 1))), ∑ i, f i y = 1 := fun y hy => by
    have := f.sum_eq_one (subset_closure hy)
    rwa [finsum_eq_sum_of_fintype] at this
  -- bounds for the pieces
  have hbd : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ (∀ z, |f i z| ≤ M) ∧ ∀ z, ‖∇ (fun y => f i y) z‖ ≤ M := by
    intro i
    obtain ⟨M2, hM2⟩ := ((hψ i).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((hψc i).fderiv (𝕜 := ℝ))
    refine ⟨max 1 M2, le_max_of_le_left zero_le_one, fun z => ?_, fun z => ?_⟩
    · rw [abs_of_nonneg (f.nonneg i z)]
      exact (f.le_one i z).trans (le_max_left _ _)
    · rw [gradient, LinearIsometryEquiv.norm_map]
      exact (hM2 z).trans (le_max_right _ _)
  choose M hM0 hMv hMg using hbd
  obtain ⟨w, hwdef⟩ : ∃ w : Option t → W1p volume Ω p, w = fun i =>
      w1p_contDiffSMul (fun y => f i y) (hψ i) (hM0 i) (fun z _ => hMv i z)
        (fun z _ => hMg i z) u := ⟨_, rfl⟩
  have hw : ∀ i, (TauCeti.W1p.value (w i) : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] fun z => f i z * TauCeti.W1p.value u z :=
    fun i => by
      rw [hwdef]
      exact w1p_value_contDiffSMul_ae (hψ i) (hM0 i) (fun z _ => hMv i z) (fun z _ => hMg i z) u
  -- `u` is the sum of the pieces
  have hu_sum : u = ∑ i, w i := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    have hall : ∀ᵐ z ∂volume.restrict (Ω : Set (Ambient (n + 1))),
        ∀ i, TauCeti.W1p.value (w i) z = f i z * TauCeti.W1p.value u z :=
      ae_all_iff.2 hw
    filter_upwards [value_finsetSum_ae Finset.univ w, hall, ae_restrict_mem hΩm] with z h1 h2 hz
    rw [h1]
    simp only [h2]
    rw [← Finset.sum_mul, hsum z hz, one_mul]
  rw [hu_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  -- each piece lies in `W^{1,p}_0(Ω)`
  rcases i with _ | x
  · -- the interior piece
    let K := tsupport (fun y => f none y) ∩ closure (Ω : Set (Ambient (n + 1)))
    have hK : IsCompact K := (hψc none).inter_right isClosed_closure
    have hKΩ : K ⊆ (Ω : Set (Ambient (n + 1))) := fun z hz => hf none hz.1
    refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact hp hK hKΩ ?_
    filter_upwards [hw none, ae_restrict_mem hΩm] with z h1 hz hzK
    rw [h1]
    have : f none z = 0 := by
      by_contra hne
      exact hzK ⟨subset_tsupport _ hne, subset_closure hz⟩
    rw [this, zero_mul]
  · -- a boundary piece
    let y := ((x.1 : frontier (Ω : Set (Ambient (n + 1)))) : Ambient (n + 1))
    let K := tsupport (fun z => f (some x) z) ∩ closure (Ω : Set (Ambient (n + 1)))
    have hK : IsCompact K := (hψc (some x)).inter_right isClosed_closure
    have hKB : K ⊆ ball y ((c x.1).radius / 4) := fun z hz => hf (some x) hz.1
    refine mem_w1p0Submodule_of_trace_eq_zero_of_chart hb hΩ hp (hc x.1) hK hKB (w (some x))
      ?_ ?_
    · filter_upwards [hw (some x), ae_restrict_mem hΩm] with z h1 hz hzK
      rw [h1]
      have : f (some x) z = 0 := by
        by_contra hne
        exact hzK ⟨subset_tsupport _ hne, subset_closure hz⟩
      rw [this, zero_mul]
    · obtain ⟨Lc, hlip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hψc (some x))
        (hψ (some x)) (by simp)
      have hT := lipschitzTrace_mul_ae_eq hb hΩ hp hlip (hMv (some x)) u (w (some x))
        (hw (some x))
      refine Lp.ext ?_
      filter_upwards [hT, Lp.coeFn_zero ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1)))),
        show (lipschitzTrace hb hΩ p u : Ambient (n + 1) → ℝ) =ᵐ[_] 0 by
          rw [hu]; exact Lp.coeFn_zero _ _ _] with z h1 h2 h3
      rw [h1, h2, h3, Pi.zero_apply, mul_zero]

/-- **Evans, §5.5, Theorem 2**: on a bounded open set with Lipschitz boundary, for `1 ≤ p < ∞`,
`u ∈ W^{1,p}_0(Ω)` if and only if `Tu = 0`. -/
theorem mem_w1p0Submodule_iff_lipschitzTrace_eq_zero
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤) (u : W1p volume Ω p) :
    u ∈ w1p0Submodule volume Ω p ↔ lipschitzTrace hb hΩ p u = 0 :=
  ⟨lipschitzTrace_eq_zero_of_mem_w1p0Submodule hb hΩ hp,
    mem_w1p0Submodule_of_lipschitzTrace_eq_zero hb hΩ hp⟩

end AnalysisBase.Sobolev
