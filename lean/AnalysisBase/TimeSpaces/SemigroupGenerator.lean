/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.TimeSpaces.ContractionSemigroup
import AnalysisBase.Spec.TimeSpaces.Semigroup

/-!
# Semigroup generators and resolvent operators

This module proves that the infinitesimal generator of a contraction semigroup on a real Banach
space is densely defined and closed, defines the resolvent set and bounded resolvent operator of a
closed unbounded operator via the Closed Graph Theorem, and establishes the algebraic and Laplace
transform properties of resolvent operators following Lawrence C. Evans, *Partial Differential
Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), Section 7.4.1, printed pp. 436–439:

* `AnalysisBase.TimeSpaces.semigroupGenerator_dense_and_isClosed`: **Section 7.4, Theorem 2**
  (printed p. 436): the domain `D(A)` is dense in `X` and `A = semigroupGenerator S` is a closed
  operator (`LinearPMap.IsClosed`).
* `AnalysisBase.TimeSpaces.unboundedResolventSet` and
  `AnalysisBase.TimeSpaces.unboundedResolvent`: the resolvent set `ρ(A)` and bounded resolvent
  operator `R_λ = (λ I - A)⁻¹ : X →L[ℝ] X` of a closed unbounded operator `A : X →ₗ.[ℝ] X`
  (§7.4.1c, Definitions (i)–(ii), p. 437), characterized in
  `AnalysisBase.TimeSpaces.unboundedResolvent_spec`.
* `AnalysisBase.TimeSpaces.unboundedResolvent_sub_and_comm`: **Section 7.4, Theorem 3(i)** (printed
  p. 438): the resolvent identity `R_λ - R_μ = (μ - λ) • (R_λ ∘ R_μ)` and commutativity
  `R_λ ∘ R_μ = R_μ ∘ R_λ` for `λ, μ ∈ ρ(A)`.
* `AnalysisBase.TimeSpaces.semigroupGenerator_unboundedResolvent`: **Section 7.4, Theorem 3(ii)**
  (printed p. 438): for `λ > 0`, `λ ∈ ρ(A)`, `t ↦ e^{-λ t} • S(t) u` is Bochner integrable on
  `(0, ∞)`, `R_λ u = ∫ t in Ioi 0, e^{-λ t} • S(t) u`, and `‖R_λ‖ ≤ λ⁻¹`.
-/

open Filter MeasureTheory Set Topology

namespace AnalysisBase.TimeSpaces

section GeneratorHelpers

private lemma intervalIntegrable_of_continuousOn_Ici {X : Type*} [NormedAddCommGroup X]
    {φ : ℝ → X} (hφ : ContinuousOn φ (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable φ volume a b := by
  refine (hφ.mono ?_).intervalIntegrable
  intro s hs
  rw [mem_uIcc] at hs
  rcases hs with ⟨hs1, _⟩ | ⟨hs1, _⟩
  · exact ha.trans hs1
  · exact hb.trans hs1

/-- Right-hand differentiation of an interval integral at `a ≥ 0` for a function continuous on
`[0, ∞)`: `(r - a)⁻¹ • ∫ s in a..r, φ s → φ a` as `r → a⁺`. -/
private lemma tendsto_inv_smul_intervalIntegral_right {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {φ : ℝ → X} (hφ : ContinuousOn φ (Ici 0)) {a : ℝ}
    (ha : 0 ≤ a) :
    Tendsto (fun r : ℝ => (r - a)⁻¹ • ∫ s in a..r, φ s) (𝓝[>] a) (𝓝 (φ a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases Metric.continuousOn_iff.mp hφ a ha (ε / 2) hε2 with ⟨δ, hδ_pos, hδ⟩
  have hmem : Ioo a (a + δ) ∈ 𝓝[>] a :=
    inter_mem_nhdsWithin (Ioi a) (Iio_mem_nhds (lt_add_of_pos_right a hδ_pos))
  filter_upwards [hmem] with r hr
  have hra_pos : 0 < r - a := sub_pos.mpr hr.1
  have hint_φ : IntervalIntegrable φ volume a r :=
    intervalIntegrable_of_continuousOn_Ici hφ ha (ha.trans hr.1.le)
  have hint_c : IntervalIntegrable (fun _ : ℝ => φ a) volume a r := intervalIntegrable_const
  have hconst : (r - a)⁻¹ • (∫ _s in a..r, φ a) = φ a := by
    rw [intervalIntegral.integral_const, inv_smul_smul₀ hra_pos.ne']
  rw [dist_eq_norm, ← hconst, ← smul_sub, ← intervalIntegral.integral_sub hint_φ hint_c,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hra_pos.le)]
  have hbound : ‖∫ s in a..r, (φ s - φ a)‖ ≤ (ε / 2) * |r - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le hr.1.le] at hs
    have hs0 : s ∈ Ici (0 : ℝ) := ha.trans hs.1.le
    have hs_dist : dist s a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      linarith [hs.2, hr.2]
    exact (dist_eq_norm (φ s) (φ a) ▸ hδ s hs0 hs_dist).le
  rw [abs_of_pos hra_pos] at hbound
  have hle : (r - a)⁻¹ * ‖∫ s in a..r, (φ s - φ a)‖ ≤ ε / 2 := by
    calc
      (r - a)⁻¹ * ‖∫ s in a..r, (φ s - φ a)‖ ≤ (r - a)⁻¹ * ((ε / 2) * (r - a)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hra_pos.le)
      _ = ε / 2 := by
        rw [mul_comm (ε / 2) (r - a), ← mul_assoc, inv_mul_cancel₀ hra_pos.ne', one_mul]
  linarith

/-- Fundamental theorem of calculus identity `S t u - u = ∫ s in 0..t, S s (A u)` for `t ≥ 0` and
`u ∈ D(A)` (Evans §7.4.1, proof of Theorem 2, printed p. 437). -/
private lemma semigroup_sub_eq_intervalIntegral {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : ℝ → X →L[ℝ] X} (hS : IsContractionSemigroup S)
    (u : (semigroupGenerator S).domain) {t : ℝ} (ht : 0 ≤ t) :
    S t (u : X) - (u : X) = ∫ s in (0 : ℝ)..t, S s (semigroupGenerator S u) := by
  have hdiff := contractionSemigroup_differential_properties hS u
  have hcont_u : ContinuousOn (fun s => S s (u : X)) (Icc 0 t) :=
    (hS.strong_continuous (u : X)).mono Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun τ => S τ (u : X)) (S s (semigroupGenerator S u)) s := by
    intro s hs
    obtain ⟨hs_dom, hds⟩ := hdiff.2 s hs.1
    obtain ⟨hs_dom', hAs⟩ := hdiff.1 s hs.1.le
    have hsub : (⟨S s (u : X), hs_dom⟩ : (semigroupGenerator S).domain) = ⟨S s (u : X), hs_dom'⟩ :=
      rfl
    rwa [hsub, hAs] at hds
  have hint : IntervalIntegrable (fun s => S s (semigroupGenerator S u)) volume 0 t :=
    intervalIntegrable_of_continuousOn_Ici (hS.strong_continuous (semigroupGenerator S u))
      le_rfl ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_u hderiv hint
  have hS0 : S 0 (u : X) = (u : X) := by simp [hS.map_zero]
  rw [hftc, hS0]

end GeneratorHelpers

/-- **Generator of a contraction semigroup is densely defined and closed** (Evans,
`evansPartialDifferentialEquations2010`, Section 7.4, Theorem 2, printed p. 436). For any
contraction semigroup `S` on a real Banach space `X` with generator `A = semigroupGenerator S`:
1. The domain `D(A)` is dense in `X` (`Dense ((semigroupGenerator S).domain : Set X)`).
2. `A` is a closed unbounded operator (`(semigroupGenerator S).IsClosed`).

Where Lean differs from the source: Evans's Remark on p. 436 states closedness sequentially
(`u_k → u` and `A u_k → v` imply `u ∈ D(A)` and `v = A u`); in the metric space `X × X`,
sequential closedness of `A.graph` coincides with Mathlib's topological `LinearPMap.IsClosed`. -/
theorem semigroupGenerator_dense_and_isClosed {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : ℝ → X →L[ℝ] X}
    (hS : IsContractionSemigroup S) :
    Dense ((semigroupGenerator S).domain : Set X) ∧ (semigroupGenerator S).IsClosed := by
  constructor
  · -- (i) Density of `D(A)` in `X`
    intro u
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    let ut : ℝ → X := fun t => ∫ s in (0 : ℝ)..t, S s u
    have hut_mem : ∀ t : ℝ, 0 < t → ut t ∈ (semigroupGenerator S).domain := by
      intro t ht
      have hlim : Tendsto (fun r : ℝ => r⁻¹ • (S r (ut t) - ut t)) (𝓝[>] 0)
          (𝓝 (S t u - u)) := by
        have hright_t : Tendsto (fun r : ℝ => r⁻¹ • ∫ s in t..(t + r), S s u) (𝓝[>] 0)
            (𝓝 (S t u)) := by
          have hadd_t : Tendsto (fun r : ℝ => t + r) (𝓝[>] 0) (𝓝[>] t) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨by simpa using ((Continuous.tendsto (by fun_prop : Continuous fun r : ℝ => t + r)
                  0)).mono_left nhdsWithin_le_nhds,
                eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => lt_add_of_pos_right t hr⟩
          refine ((tendsto_inv_smul_intervalIntegral_right (hS.strong_continuous u) ht.le).comp
            hadd_t).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with r _
          dsimp
          rw [add_sub_cancel_left]
        have hright_0 : Tendsto (fun r : ℝ => r⁻¹ • ∫ s in (0 : ℝ)..r, S s u) (𝓝[>] 0)
            (𝓝 u) := by
          have h0 := tendsto_inv_smul_intervalIntegral_right (hS.strong_continuous u) le_rfl
          have hS0 : S 0 u = u := by simp [hS.map_zero]
          simpa [sub_zero, hS0] using h0
        refine (hright_t.sub hright_0).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        dsimp [ut]
        have hint_0t : IntervalIntegrable (fun s => S s u) volume 0 t :=
          intervalIntegrable_of_continuousOn_Ici (hS.strong_continuous u) le_rfl ht.le
        have hint_0r : IntervalIntegrable (fun s => S s u) volume 0 r :=
          intervalIntegrable_of_continuousOn_Ici (hS.strong_continuous u) le_rfl hr.le
        have hint_r_tr : IntervalIntegrable (fun s => S s u) volume r (t + r) :=
          intervalIntegrable_of_continuousOn_Ici (hS.strong_continuous u) hr.le (by positivity)
        have hint_t_tr : IntervalIntegrable (fun s => S s u) volume t (t + r) :=
          intervalIntegrable_of_continuousOn_Ici (hS.strong_continuous u) ht.le (by positivity)
        have hSr : S r (∫ s in (0 : ℝ)..t, S s u) = ∫ s in r..(t + r), S s u := by
          rw [← (S r).intervalIntegral_comp_comm hint_0t]
          have hcongr : ∫ s in (0 : ℝ)..t, S r (S s u) = ∫ s in (0 : ℝ)..t, S (s + r) u := by
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [uIcc_of_le ht.le] at hs
            have hadd := congr_arg (fun T : X →L[ℝ] X => T u) (hS.map_add hr.le hs.1)
            dsimp at hadd
            rw [← hadd, add_comm]
          rw [hcongr, intervalIntegral.integral_comp_add_right (fun s => S s u) r, zero_add]
        rw [hSr]
        have hsum : (∫ s in (0 : ℝ)..r, S s u) + ∫ s in r..(t + r), S s u =
            (∫ s in (0 : ℝ)..t, S s u) + ∫ s in t..(t + r), S s u :=
          (intervalIntegral.integral_add_adjacent_intervals hint_0r hint_r_tr).trans
            (intervalIntegral.integral_add_adjacent_intervals hint_0t hint_t_tr).symm
        have hdiff_int : (∫ s in r..(t + r), S s u) - (∫ s in (0 : ℝ)..t, S s u) =
            (∫ s in t..(t + r), S s u) - (∫ s in (0 : ℝ)..r, S s u) := by
          calc
            (∫ s in r..(t + r), S s u) - ∫ s in (0 : ℝ)..t, S s u
                = ((∫ s in (0 : ℝ)..r, S s u) + ∫ s in r..(t + r), S s u) -
                    (∫ s in (0 : ℝ)..r, S s u) - ∫ s in (0 : ℝ)..t, S s u := by abel
            _ = ((∫ s in (0 : ℝ)..t, S s u) + ∫ s in t..(t + r), S s u) -
                    (∫ s in (0 : ℝ)..r, S s u) - ∫ s in (0 : ℝ)..t, S s u := by rw [hsum]
            _ = (∫ s in t..(t + r), S s u) - ∫ s in (0 : ℝ)..r, S s u := by abel
        rw [hdiff_int, smul_sub]
      exact LinearPMap.mem_domain_of_mem_graph
        ((mem_semigroupGenerator_graph_iff S (ut t) (S t u - u)).mpr hlim)
    have h_avg_tendsto : Tendsto (fun t : ℝ => t⁻¹ • ut t) (𝓝[>] 0) (𝓝 u) := by
      have h0 := tendsto_inv_smul_intervalIntegral_right (hS.strong_continuous u) le_rfl
      have hS0 : S 0 u = u := by simp [hS.map_zero]
      simpa [ut, sub_zero, hS0] using h0
    refine mem_closure_of_tendsto h_avg_tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (semigroupGenerator S).domain.smul_mem t⁻¹ (hut_mem t ht)
  · -- (ii) Closedness of `A`
    change IsClosed ((semigroupGenerator S).graph : Set (X × X))
    refine IsSeqClosed.isClosed fun seq p hseq_mem hseq_lim => ?_
    rcases p with ⟨u, v⟩
    have hu_lim : Tendsto (fun k => (seq k).1) atTop (𝓝 u) :=
      (continuous_fst.tendsto (u, v)).comp hseq_lim
    have hv_lim : Tendsto (fun k => (seq k).2) atTop (𝓝 v) :=
      (continuous_snd.tendsto (u, v)).comp hseq_lim
    have hStu_eq : ∀ t : ℝ, 0 ≤ t → S t u - u = ∫ s in (0 : ℝ)..t, S s v := by
      intro t ht
      have hlhs : Tendsto (fun k => S t (seq k).1 - (seq k).1) atTop (𝓝 (S t u - u)) :=
        (((S t).continuous.tendsto u).comp hu_lim).sub hu_lim
      have hrhs : Tendsto (fun k => ∫ s in (0 : ℝ)..t, S s (seq k).2) atTop
          (𝓝 (∫ s in (0 : ℝ)..t, S s v)) := by
        have hnorm0 : Tendsto (fun k =>
            ‖(∫ s in (0 : ℝ)..t, S s (seq k).2) - ∫ s in (0 : ℝ)..t, S s v‖) atTop (𝓝 0) := by
          have hbound_lim : Tendsto (fun k => ‖(seq k).2 - v‖ * |t - 0|) atTop (𝓝 0) := by
            have hv0 : Tendsto (fun k => (seq k).2 - v) atTop (𝓝 0) := by
              simpa using hv_lim.sub_const v
            simpa using (tendsto_norm_zero.comp hv0).mul_const |t - 0|
          refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hbound_lim
          have hint_k : IntervalIntegrable (fun s => S s (seq k).2) volume 0 t :=
            intervalIntegrable_of_continuousOn_Ici (hS.strong_continuous (seq k).2) le_rfl ht
          have hint_v : IntervalIntegrable (fun s => S s v) volume 0 t :=
            intervalIntegrable_of_continuousOn_Ici (hS.strong_continuous v) le_rfl ht
          rw [← intervalIntegral.integral_sub hint_k hint_v]
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
          rw [uIoc_of_le ht] at hs
          rw [← map_sub]
          exact ((S s).le_opNorm ((seq k).2 - v)).trans <|
            (mul_le_mul_of_nonneg_right (hS.norm_le_one hs.1.le) (norm_nonneg _)).trans
              (one_mul _).le
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0).add_const
          (∫ s in (0 : ℝ)..t, S s v)
      have h_eq_k : ∀ k : ℕ, S t (seq k).1 - (seq k).1 = ∫ s in (0 : ℝ)..t, S s (seq k).2 := by
        intro k
        rcases (LinearPMap.mem_graph_iff (semigroupGenerator S)).mp (hseq_mem k) with
          ⟨uk, huk1, huk2⟩
        rw [← huk1, ← huk2]
        exact semigroup_sub_eq_intervalIntegral hS uk ht
      exact tendsto_nhds_unique hlhs (hrhs.congr fun k => (h_eq_k k).symm)
    rw [SetLike.mem_coe, mem_semigroupGenerator_graph_iff]
    have h0 := tendsto_inv_smul_intervalIntegral_right (hS.strong_continuous v) le_rfl
    have hS0 : S 0 v = v := by simp [hS.map_zero]
    have h_int_lim : Tendsto (fun t : ℝ => t⁻¹ • ∫ s in (0 : ℝ)..t, S s v) (𝓝[>] 0) (𝓝 v) := by
      simpa [sub_zero, hS0] using h0
    refine h_int_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact congr_arg (fun x : X => t⁻¹ • x) (hStu_eq t ht.le).symm

/-- **Inverse and commutation characterization of the resolvent operator** (Evans,
`evansPartialDifferentialEquations2010`, §7.4.1c, printed p. 437). Let `A : X →ₗ.[ℝ] X` be a closed
linear operator on a real Banach space `X` and `l ∈ unboundedResolventSet A`. Then:
1. For every `u : X`, `R_l u ∈ D(A)` and `l • R_l u - A (R_l u) = u`.
2. For every `u ∈ D(A)`, `R_l (l • u - A u) = u`.
3. For every `u ∈ D(A)`, `R_l u ∈ D(A)` and `A (R_l u) = R_l (A u)`. -/
theorem unboundedResolvent_spec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {l : ℝ}
    (hl : l ∈ unboundedResolventSet A) :
    (∀ u : X,
      ∃ hu : unboundedResolvent A l u ∈ A.domain,
        l • unboundedResolvent A l u - A ⟨unboundedResolvent A l u, hu⟩ = u) ∧
    (∀ u : A.domain, unboundedResolvent A l (l • (u : X) - A u) = (u : X)) ∧
    (∀ u : A.domain,
      ∃ hu : unboundedResolvent A l (u : X) ∈ A.domain,
        A ⟨unboundedResolvent A l (u : X), hu⟩ = unboundedResolvent A l (A u)) := by
  let e : A.domain ≃ₗ[ℝ] X := LinearEquiv.ofBijective (l • A.domain.subtype - A.toFun) hl
  have hR_apply : ∀ x : X, unboundedResolvent A l x = (e.symm x : X) := fun x => by
    simp [unboundedResolvent, hA, hl, e]
  have hpart1 : ∀ u : X,
      ∃ hu : unboundedResolvent A l u ∈ A.domain,
        l • unboundedResolvent A l u - A ⟨unboundedResolvent A l u, hu⟩ = u := by
    intro u
    have hmem : unboundedResolvent A l u ∈ A.domain := by
      rw [hR_apply u]
      exact (e.symm u).2
    refine ⟨hmem, ?_⟩
    have hsub : (⟨unboundedResolvent A l u, hmem⟩ : A.domain) = e.symm u :=
      Subtype.ext (hR_apply u)
    rw [hsub, hR_apply u]
    exact e.apply_symm_apply u
  have hpart2 : ∀ u : A.domain, unboundedResolvent A l (l • (u : X) - A u) = (u : X) := by
    intro u
    rw [hR_apply]
    have heu : e u = l • (u : X) - A u := rfl
    rw [← heu, e.symm_apply_apply]
  refine ⟨hpart1, hpart2, ?_⟩
  intro u
  obtain ⟨hu_dom, hlu⟩ := hpart1 (u : X)
  refine ⟨hu_dom, ?_⟩
  have hAu_eq : A ⟨unboundedResolvent A l (u : X), hu_dom⟩ =
      l • unboundedResolvent A l (u : X) - (u : X) := by
    calc
      A ⟨unboundedResolvent A l (u : X), hu_dom⟩ =
          l • unboundedResolvent A l (u : X) -
            (l • unboundedResolvent A l (u : X) - A ⟨unboundedResolvent A l (u : X), hu_dom⟩) :=
        (sub_sub_cancel _ _).symm
      _ = l • unboundedResolvent A l (u : X) - (u : X) := by rw [hlu]
  calc
    A ⟨unboundedResolvent A l (u : X), hu_dom⟩ =
        l • unboundedResolvent A l (u : X) - (u : X) := hAu_eq
    _ = l • unboundedResolvent A l (u : X) - unboundedResolvent A l (l • (u : X) - A u) := by
      rw [hpart2 u]
    _ = unboundedResolvent A l (A u) := by
      rw [map_sub, map_smul, sub_sub_cancel]

/-- **Resolvent identity and commutativity** (Evans, `evansPartialDifferentialEquations2010`,
Section 7.4, Theorem 3(i), equations (12)–(13), printed p. 438). For any closed linear operator
`A : X →ₗ.[ℝ] X` on a real Banach space `X` and `l, m ∈ unboundedResolventSet A`:
1. `R_l - R_m = (m - l) • (R_l ∘ R_m)` (resolvent identity).
2. `R_l ∘ R_m = R_m ∘ R_l`.

Where Lean differs from the source: stated directly for any closed unbounded operator `A` on `X` as
introduced in Evans §7.4.1c (p. 437), which specializes immediately to `semigroupGenerator S` via
`semigroupGenerator_dense_and_isClosed` and applies directly to closed operators prior to semigroup
generation (e.g., in the Hille–Yosida theorem). -/
theorem unboundedResolvent_sub_and_comm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {l m : ℝ}
    (hl : l ∈ unboundedResolventSet A) (hm : m ∈ unboundedResolventSet A) :
    unboundedResolvent A l - unboundedResolvent A m =
      (m - l) • (unboundedResolvent A l).comp (unboundedResolvent A m) ∧
    (unboundedResolvent A l).comp (unboundedResolvent A m) =
      (unboundedResolvent A m).comp (unboundedResolvent A l) := by
  have hid_eq : ∀ (a b : ℝ) (ha : a ∈ unboundedResolventSet A) (hb : b ∈ unboundedResolventSet A),
      unboundedResolvent A a - unboundedResolvent A b =
        (b - a) • (unboundedResolvent A a).comp (unboundedResolvent A b) := by
    intro a b ha hb
    have hsa := unboundedResolvent_spec hA ha
    have hsb := unboundedResolvent_spec hA hb
    ext u
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
    obtain ⟨hbu_dom, hbu_eq⟩ := hsb.1 u
    let w : A.domain := ⟨unboundedResolvent A b u, hbu_dom⟩
    have haw : unboundedResolvent A a (a • (w : X) - A w) = (w : X) := hsa.2.1 w
    have hlin : a • (w : X) - A w = u - (b - a) • (w : X) := by
      have hAw : A w = b • (w : X) - u := by
        calc
          A w = b • (w : X) - (b • (w : X) - A w) := (sub_sub_cancel _ _).symm
          _ = b • (w : X) - u := by rw [hbu_eq]
      rw [hAw, sub_sub_eq_add_sub, sub_smul]
      abel
    rw [hlin, map_sub, map_smul] at haw
    change unboundedResolvent A a u - (b - a) • unboundedResolvent A a (unboundedResolvent A b u) =
      unboundedResolvent A b u at haw
    calc
      unboundedResolvent A a u - unboundedResolvent A b u =
          unboundedResolvent A a u -
            (unboundedResolvent A a u -
              (b - a) • unboundedResolvent A a (unboundedResolvent A b u)) := by
        rw [haw]
      _ = (b - a) • unboundedResolvent A a (unboundedResolvent A b u) := sub_sub_cancel _ _
  refine ⟨hid_eq l m hl hm, ?_⟩
  by_cases hml : m = l
  · subst hml
    rfl
  · have hsub_ne : m - l ≠ 0 := sub_ne_zero.mpr hml
    have h1 := hid_eq l m hl hm
    have h2 := hid_eq m l hm hl
    have hsum : (m - l) • (unboundedResolvent A l).comp (unboundedResolvent A m) =
        (m - l) • (unboundedResolvent A m).comp (unboundedResolvent A l) := by
      rw [← h1]
      have hneg : unboundedResolvent A l - unboundedResolvent A m =
          -(unboundedResolvent A m - unboundedResolvent A l) := (neg_sub _ _).symm
      rw [hneg, h2, ← neg_smul, neg_sub]
    exact smul_right_inj hsub_ne |>.mp hsum

/-- **Laplace transform representation and norm bound of the generator's resolvent** (Evans,
`evansPartialDifferentialEquations2010`, Section 7.4, Theorem 3(ii), equation (14), printed p. 438).
Let `S` be a contraction semigroup on a real Banach space `X` with generator
`A = semigroupGenerator S`, and let `l > 0`. Then:
1. `l ∈ unboundedResolventSet A`.
2. For every `u : X`, `t ↦ exp (-l * t) • S t u` is Bochner integrable on `(0, ∞)`.
3. For every `u : X`, `R_l u = ∫ t in Ioi 0, exp (-l * t) • S t u`.
4. `‖R_l‖ ≤ l⁻¹`.

Where Lean differs from the source: Bochner integrability `IntegrableOn ... (Ioi 0)` is stated
explicitly alongside equation (14) (matching Step 2 of Evans's proof on p. 438) so that the Bochner
integral never takes its junk value `0`. -/
theorem semigroupGenerator_unboundedResolvent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : ℝ → X →L[ℝ] X}
    (hS : IsContractionSemigroup S) {l : ℝ} (hl : 0 < l) :
    l ∈ unboundedResolventSet (semigroupGenerator S) ∧
    (∀ u : X, IntegrableOn (fun t : ℝ => Real.exp (-l * t) • S t u) (Ioi 0)) ∧
    (∀ u : X,
      unboundedResolvent (semigroupGenerator S) l u =
        ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) • S t u) ∧
    ‖unboundedResolvent (semigroupGenerator S) l‖ ≤ l⁻¹ := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  let g : X → ℝ → X := fun u t => Real.exp (-l * t) • S t u
  have hg_cont : ∀ u : X, ContinuousOn (g u) (Ici 0) := fun u =>
    (Continuous.continuousOn (by fun_prop)).smul (hS.strong_continuous u)
  have hg_int : ∀ u : X, IntegrableOn (g u) (Ioi 0) := by
    intro u
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-l * t) * ‖u‖) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hl).mul_const ‖u‖
    have hmeas : AEStronglyMeasurable (g u) (volume.restrict (Ioi 0)) :=
      ((hg_cont u).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact ((S t).le_opNorm u).trans <|
      (mul_le_mul_of_nonneg_right (hS.norm_le_one ht.le) (norm_nonneg u)).trans (one_mul ‖u‖).le
  let RtildeFun : X → X := fun u => ∫ t in Ioi (0 : ℝ), g u t
  have hRtilde_bound : ∀ u : X, ‖RtildeFun u‖ ≤ l⁻¹ * ‖u‖ := by
    intro u
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-l * t) * ‖u‖) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hl).mul_const ‖u‖
    have hle : ‖∫ t in Ioi (0 : ℝ), g u t‖ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) * ‖u‖ := by
      refine norm_integral_le_of_norm_le hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact ((S t).le_opNorm u).trans <|
        (mul_le_mul_of_nonneg_right (hS.norm_le_one ht.le) (norm_nonneg u)).trans (one_mul ‖u‖).le
    have hexp_int : ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) = l⁻¹ := by
      have h1 := integral_exp_mul_Ioi (a := -l) (neg_lt_zero.mpr hl) 0
      rw [mul_zero, Real.exp_zero] at h1
      rw [h1]
      ring
    rw [integral_mul_const, hexp_int] at hle
    exact hle
  let RtildeLin : X →ₗ[ℝ] X :=
    { toFun := RtildeFun
      map_add' := fun u v => by
        have hfun : g (u + v) = g u + g v := by
          ext t
          simp [g, map_add, smul_add]
        change ∫ t in Ioi (0 : ℝ), g (u + v) t = _
        rw [hfun]
        exact integral_add (hg_int u) (hg_int v)
      map_smul' := fun c u => by
        have hfun : g (c • u) = c • g u := by
          ext t
          dsimp [g]
          rw [map_smul, smul_comm]
        change ∫ t in Ioi (0 : ℝ), g (c • u) t = c • RtildeFun u
        rw [hfun]
        exact integral_smul c (g u) }
  let Rtilde : X →L[ℝ] X :=
    RtildeLin.mkContinuous l⁻¹ fun u => hRtilde_bound u
  have hSh_Rtilde_shift : ∀ (u : X) {h : ℝ}, 0 < h →
      S h (Rtilde u) = Real.exp (l * h) • (Rtilde u - ∫ s in (0 : ℝ)..h, g u s) := by
    intro u h hh
    have hlhs : Tendsto (fun b : ℝ => S h (∫ t in (0 : ℝ)..b, g u t)) atTop
        (𝓝 (S h (Rtilde u))) :=
      ((S h).continuous.tendsto (Rtilde u)).comp
        (intervalIntegral_tendsto_integral_Ioi 0 (hg_int u) tendsto_id)
    have hrhs : Tendsto (fun b : ℝ =>
        Real.exp (l * h) • ((∫ s in (0 : ℝ)..(b + h), g u s) - ∫ s in (0 : ℝ)..h, g u s))
        atTop (𝓝 (Real.exp (l * h) • (Rtilde u - ∫ s in (0 : ℝ)..h, g u s))) := by
      have hb_shift : Tendsto (fun b : ℝ => b + h) atTop atTop :=
        tendsto_atTop_add_const_right atTop h tendsto_id
      have hint_lim := (intervalIntegral_tendsto_integral_Ioi 0 (hg_int u) tendsto_id).comp hb_shift
      exact (hint_lim.sub_const (∫ s in (0 : ℝ)..h, g u s)).const_smul (Real.exp (l * h))
    refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with b (hb : 0 ≤ b)
    have hint_0b : IntervalIntegrable (g u) volume 0 b :=
      intervalIntegrable_of_continuousOn_Ici (hg_cont u) le_rfl hb
    have hint_0h : IntervalIntegrable (g u) volume 0 h :=
      intervalIntegrable_of_continuousOn_Ici (hg_cont u) le_rfl hh.le
    have hint_h_bh : IntervalIntegrable (g u) volume h (b + h) :=
      intervalIntegrable_of_continuousOn_Ici (hg_cont u) hh.le (by positivity)
    rw [← (S h).intervalIntegral_comp_comm hint_0b]
    have hcongr : ∫ t in (0 : ℝ)..b, S h (g u t) =
        ∫ t in (0 : ℝ)..b, Real.exp (l * h) • g u (t + h) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hb] at ht
      dsimp [g]
      have hadd := congr_arg (fun T : X →L[ℝ] X => T u) (hS.map_add hh.le ht.1)
      dsimp at hadd
      rw [map_smul, ← hadd, add_comm h t, smul_smul, ← Real.exp_add]
      congr 2
      ring
    rw [hcongr, intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_add_right (g u) h, zero_add]
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_0h hint_h_bh
    rw [← hadj, add_sub_cancel_left]
  have hRtilde_right_inv : ∀ u : X,
      ∃ hu : Rtilde u ∈ (semigroupGenerator S).domain,
        l • Rtilde u - semigroupGenerator S ⟨Rtilde u, hu⟩ = u := by
    intro u
    have hlim : Tendsto (fun h : ℝ => h⁻¹ • (S h (Rtilde u) - Rtilde u)) (𝓝[>] 0)
        (𝓝 (l • Rtilde u - u)) := by
      have hexp_deriv : HasDerivAt (fun h : ℝ => Real.exp (l * h)) l 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul l).exp
      have hexp_slope : Tendsto (fun h : ℝ => h⁻¹ * (Real.exp (l * h) - 1)) (𝓝[>] 0) (𝓝 l) := by
        simpa [Real.exp_zero, smul_eq_mul] using hexp_deriv.tendsto_slope_zero_right
      have hexp_cont : Tendsto (fun h : ℝ => Real.exp (l * h)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun h : ℝ => Real.exp (l * h)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hint_slope : Tendsto (fun h : ℝ => h⁻¹ • ∫ s in (0 : ℝ)..h, g u s) (𝓝[>] 0) (𝓝 u) := by
        have h0 := tendsto_inv_smul_intervalIntegral_right (hg_cont u) le_rfl
        have hg0 : g u 0 = u := by simp [g, hS.map_zero]
        simpa [sub_zero, hg0] using h0
      have hterm1 : Tendsto (fun h : ℝ => (h⁻¹ * (Real.exp (l * h) - 1)) • Rtilde u) (𝓝[>] 0)
          (𝓝 (l • Rtilde u)) := hexp_slope.smul_const (Rtilde u)
      have hterm2 : Tendsto (fun h : ℝ => Real.exp (l * h) • (h⁻¹ • ∫ s in (0 : ℝ)..h, g u s))
          (𝓝[>] 0) (𝓝 u) := by
        simpa using hexp_cont.smul hint_slope
      refine (hterm1.sub hterm2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [hSh_Rtilde_shift u hh]
      module
    have hgr := (mem_semigroupGenerator_graph_iff S (Rtilde u) (l • Rtilde u - u)).mpr hlim
    rcases (LinearPMap.mem_graph_iff (semigroupGenerator S)).mp hgr with ⟨y, hy1, hy2⟩
    dsimp at hy1 hy2
    have hdom : Rtilde u ∈ (semigroupGenerator S).domain := hy1 ▸ y.2
    refine ⟨hdom, ?_⟩
    have hy_eq : (⟨Rtilde u, hdom⟩ : (semigroupGenerator S).domain) = y := Subtype.ext hy1.symm
    rw [hy_eq, hy2, sub_sub_cancel]
  have hSh_comm_Rtilde : ∀ (u : X) {h : ℝ}, 0 < h → S h (Rtilde u) = Rtilde (S h u) := by
    intro u h hh
    change S h (∫ t in Ioi (0 : ℝ), g u t) = ∫ t in Ioi (0 : ℝ), g (S h u) t
    rw [← (S h).integral_comp_comm (hg_int u)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    dsimp [g]
    rw [map_smul]
    congr 1
    have h1 := congr_arg (fun T : X →L[ℝ] X => T u) (hS.map_add hh.le ht.le)
    have h2 := congr_arg (fun T : X →L[ℝ] X => T u) (hS.map_add ht.le hh.le)
    dsimp at h1 h2
    rw [← h1, add_comm, h2]
  have hRtilde_left_inv : ∀ u : (semigroupGenerator S).domain,
      Rtilde (l • (u : X) - semigroupGenerator S u) = (u : X) := by
    intro u
    have hu_lim : Tendsto (fun h : ℝ => h⁻¹ • (S h (u : X) - (u : X))) (𝓝[>] 0)
        (𝓝 (semigroupGenerator S u)) :=
      (mem_semigroupGenerator_graph_iff S (u : X) (semigroupGenerator S u)).mp
        ((semigroupGenerator S).mem_graph u)
    have hlim_comm : Tendsto (fun h : ℝ => h⁻¹ • (S h (Rtilde (u : X)) - Rtilde (u : X))) (𝓝[>] 0)
        (𝓝 (Rtilde (semigroupGenerator S u))) := by
      refine ((Rtilde.continuous.tendsto (semigroupGenerator S u)).comp hu_lim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      dsimp
      rw [map_smul, map_sub, hSh_comm_Rtilde (u : X) hh]
    obtain ⟨hdom_u, hru⟩ := hRtilde_right_inv (u : X)
    have hlim_gen : Tendsto (fun h : ℝ => h⁻¹ • (S h (Rtilde (u : X)) - Rtilde (u : X))) (𝓝[>] 0)
        (𝓝 (semigroupGenerator S ⟨Rtilde (u : X), hdom_u⟩)) :=
      (mem_semigroupGenerator_graph_iff S (Rtilde (u : X))
        (semigroupGenerator S ⟨Rtilde (u : X), hdom_u⟩)).mp
        ((semigroupGenerator S).mem_graph ⟨Rtilde (u : X), hdom_u⟩)
    have hAR_eq : semigroupGenerator S ⟨Rtilde (u : X), hdom_u⟩ =
        Rtilde (semigroupGenerator S u) :=
      tendsto_nhds_unique hlim_gen hlim_comm
    rw [map_sub, map_smul, ← hAR_eq, hru]
  have hl_mem : l ∈ unboundedResolventSet (semigroupGenerator S) := by
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ heq
      apply Subtype.ext
      have h1 := hRtilde_left_inv u₁
      have h2 := hRtilde_left_inv u₂
      change Rtilde ((l • (semigroupGenerator S).domain.subtype - (semigroupGenerator S).toFun) u₁)
        = (u₁ : X) at h1
      change Rtilde ((l • (semigroupGenerator S).domain.subtype - (semigroupGenerator S).toFun) u₂)
        = (u₂ : X) at h2
      rw [← h1, heq, h2]
    · intro y
      obtain ⟨hy_dom, hy_eq⟩ := hRtilde_right_inv y
      exact ⟨⟨Rtilde y, hy_dom⟩, hy_eq⟩
  have hA_closed : (semigroupGenerator S).IsClosed :=
    (semigroupGenerator_dense_and_isClosed hS).2
  have hR_eq_Rtilde : unboundedResolvent (semigroupGenerator S) l = Rtilde := by
    ext u
    obtain ⟨hu_dom, hu_eq⟩ := hRtilde_right_inv u
    have hspec := (unboundedResolvent_spec hA_closed hl_mem).2.1 ⟨Rtilde u, hu_dom⟩
    dsimp at hspec
    rw [hu_eq] at hspec
    exact hspec
  refine ⟨hl_mem, hg_int, ?_, ?_⟩
  · intro u
    rw [hR_eq_Rtilde]
    rfl
  · rw [hR_eq_Rtilde]
    exact Rtilde.opNorm_le_bound (inv_nonneg.mpr hl.le) hRtilde_bound

end AnalysisBase.TimeSpaces
