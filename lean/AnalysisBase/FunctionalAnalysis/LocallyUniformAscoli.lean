/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Locally uniform Arzelà–Ascoli theorem and uniform-margin lemma

This file proves the diagonal form of the Arzelà–Ascoli theorem on a locally compact,
`σ`-compact space (and on open subsets thereof), with equicontinuity and range compactness
required only eventually (`n ≥ N`) on each compact set, together with a uniform-margin
compactness lemma.

## Main results

* `exists_diagonal_subseq`: diagonal subsequence extraction for hereditary sequence predicates.
* `exists_subseq_tendstoUniformlyOn_of_isCompact`: compact-domain Arzelà–Ascoli for a sequence
  satisfying hypotheses for `n ≥ N`.
* `exists_subseq_tendstoUniformlyOn_compact`: locally uniform Arzelà–Ascoli on a weakly locally
  compact `σ`-compact space (`WeaklyLocallyCompactSpace`, `SigmaCompactSpace`), yielding a
  continuous limit and a strictly increasing subsequence converging uniformly on every compact set.
* `exists_subseq_tendstoUniformlyOn_isOpen`: open-subset version `W ⊆ E` returning `ContinuousOn`
  on `W` and uniform convergence on every compact `K ⊆ W`.
* `uniformEquicontinuousOn_iff_dist`,
  `exists_subseq_tendstoUniformlyOn_of_uniformEquicontinuousOn`,
  `exists_subseq_tendstoUniformlyOn_of_proper_ball`,
  `exists_subseq_tendstoUniformlyOn_of_proper_normed`: metric and proper-target specializations
  phrased in terms of uniform `ε–δ` equicontinuity and uniform ball bounds on compact sets.
* `exists_pos_sublevel_subset_of_lowerSemicontinuousOn`,
  `exists_pos_sublevel_subset_of_continuousOn`: uniform-margin compactness lemmas: if `K` is
  compact, `U` is open, `F` is continuous (or lower semicontinuous) on `K`, and
  `{z ∈ K | F z ≤ c} ⊆ U`, then `{z ∈ K | F z ≤ c + δ} ⊆ U` for some `δ > 0`.

Sources: L. C. Evans, *Partial Differential Equations*, Appendix C.8
(`evansPartialDifferentialEquations2010`); H. Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations*, Theorem 4.25 (`brezisFunctionalAnalysisSobolev2010`).

The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c,
Apache 2.0). This is an independent implementation, written without consulting that project's
code.
-/

open Filter Set Topology
open scoped Uniformity UniformConvergence

namespace AnalysisBase.FunctionalAnalysis

/-- **Diagonal subsequence extraction.** Given a family of predicates `P m σ` on strictly
increasing index maps `σ : ℕ → ℕ` such that every `σ` admits a strictly increasing refinement `τ`
with `P m (σ ∘ τ)`, and `P m` is preserved by further strictly increasing extraction and tail
truncation, there exists a single strictly increasing subsequence `φ : ℕ → ℕ` satisfying `P m φ`
for every `m : ℕ`. -/
theorem exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ m (σ : ℕ → ℕ), StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P m (σ ∘ τ))
    (hsub : ∀ m (σ τ : ℕ → ℕ), StrictMono σ → StrictMono τ → P m σ → P m (σ ∘ τ))
    (hshift : ∀ m (σ : ℕ → ℕ) (k : ℕ), StrictMono σ → P m (fun i => σ (k + i)) → P m σ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P m φ := by
  choose τ hτ_mono hτ_P using hstep
  let seq (n : ℕ) : { s : ℕ → ℕ // StrictMono s } :=
    Nat.rec (motive := fun _ => { s : ℕ → ℕ // StrictMono s })
      ⟨τ 0 id strictMono_id, hτ_mono 0 id strictMono_id⟩
      (fun k prev =>
        ⟨prev.1 ∘ τ (k + 1) prev.1 prev.2, prev.2.comp (hτ_mono (k + 1) prev.1 prev.2)⟩)
      n
  let φ : ℕ → ℕ := fun n => (seq n).1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change (seq n).1 n < (seq n).1 (τ (n + 1) (seq n).1 (seq n).2 (n + 1))
    refine (seq n).2 ?_
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
      ((hτ_mono (n + 1) (seq n).1 (seq n).2).id_le (n + 1))
  refine ⟨φ, hφ_mono, fun m => ?_⟩
  have hmP : P m (seq m).1 := by
    cases m with
    | zero => exact hτ_P 0 id strictMono_id
    | succ k => exact hτ_P (k + 1) (seq k).1 (seq k).2
  let ρ (k : ℕ) : { r : ℕ → ℕ // (seq (m + k)).1 = (seq m).1 ∘ r } :=
    Nat.rec (motive := fun k => { r : ℕ → ℕ // (seq (m + k)).1 = (seq m).1 ∘ r })
      ⟨id, rfl⟩
      (fun k prev =>
        ⟨prev.1 ∘ τ (m + k + 1) (seq (m + k)).1 (seq (m + k)).2, by
          change (seq (m + k)).1 ∘ τ (m + k + 1) (seq (m + k)).1 (seq (m + k)).2 =
            (seq m).1 ∘ (prev.1 ∘ τ (m + k + 1) (seq (m + k)).1 (seq (m + k)).2)
          exact (congrArg (· ∘ τ (m + k + 1) (seq (m + k)).1 (seq (m + k)).2) prev.2).trans
            (Function.comp_assoc _ _ _)⟩)
      k
  let ψ : ℕ → ℕ := fun i => (ρ i).1 (m + i)
  have hψ_comp : (fun i => φ (m + i)) = (seq m).1 ∘ ψ := by
    funext i
    simp only [φ, ψ, Function.comp_apply]
    exact congrArg (fun fn => fn (m + i)) (ρ i).2
  have hψ_mono : StrictMono ψ := fun i j hij =>
    (seq m).2.lt_iff_lt.mp <| by
      simpa only [← Function.comp_apply (f := (seq m).1) (g := ψ), ← hψ_comp] using
        hφ_mono (by omega : m + i < m + j)
  exact hshift m φ m hφ_mono (hψ_comp ▸ hsub m (seq m).1 ψ (seq m).2 hψ_mono hmP)

/-- **Compact Arzelà–Ascoli from eventual hypotheses.** If `K` is compact in a topological space
`X`, `Y` is a `T2Space` uniform space with countably generated uniformity, `{f (k + N)}` is
equicontinuous on `K`, and `{f n x | n ≥ N}` stays inside a compact set for each `x ∈ K`, then a
strictly increasing subsequence converges uniformly on `K` to a function continuous on `K`. -/
theorem exists_subseq_tendstoUniformlyOn_of_isCompact {X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] [T2Space Y] [IsCountablyGenerated (𝓤 Y)]
    {f : ℕ → X → Y} {K : Set X} (hK : IsCompact K) {N : ℕ}
    (hequi : EquicontinuousOn (fun k : ℕ => f (k + N)) K)
    (hpt : ∀ x ∈ K, ∃ Q : Set Y, IsCompact Q ∧ ∀ n ≥ N, f n x ∈ Q) :
    ∃ (φ : ℕ → ℕ) (g : X → Y), StrictMono φ ∧ ContinuousOn g K ∧
      TendstoUniformlyOn (fun i => f (φ i)) g atTop K := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : ℕ → C(K, Y) := fun k =>
    ⟨K.domRestrict (f (k + N)), continuousOn_iff_continuous_domRestrict.mp (hequi.continuousOn k)⟩
  let A : Set C(K, Y) := range F
  have hF_eq : Equicontinuous (fun k => (F k : K → Y)) :=
    (equicontinuous_restrict_iff _).mpr hequi
  have hA_eq : Equicontinuous (fun h : A => (h.1 : K → Y)) := by
    have hcomp : (fun k => (F k : K → Y)) ∘ (fun h : A => h.2.choose) =
        fun h : A => (h.1 : K → Y) :=
      funext fun h => congrArg DFunLike.coe h.2.choose_spec
    rw [← hcomp]
    exact hF_eq.comp _
  have hclemb : IsClosedEmbedding
      (ContinuousMap.toUniformOnFunIsCompact : C(K, Y) → K →ᵤ[{S | IsCompact S}] Y) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  have hcl_compact : IsCompact (closure A) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun _ hS => hS) hclemb
      (fun S _ => hA_eq.equicontinuousOn S) fun S _ x _ => ?_
    obtain ⟨Q, hQ, hxQ⟩ := hpt x.1 x.2
    refine ⟨Q, hQ, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hxQ (k + N) (Nat.le_add_left N k)
  obtain ⟨g_K, _, ψ, hψ_mono, hψ_conv⟩ :=
    hcl_compact.tendsto_subseq fun k => subset_closure ⟨k, rfl⟩
  have h_unif :=
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hψ_conv) univ isCompact_univ
  refine ⟨fun i => ψ i + N, fun x => if hx : x ∈ K then g_K ⟨x, hx⟩ else f 0 x, ?_, ?_, ?_⟩
  · intro i j hij
    exact Nat.add_lt_add_right (hψ_mono hij) N
  · rw [continuousOn_iff_continuous_domRestrict]
    have hdom : K.domRestrict (fun x => if hx : x ∈ K then g_K ⟨x, hx⟩ else f 0 x) = g_K := by
      ext ⟨x, hx⟩
      exact dite_eq_left hx
    simpa only [hdom] using g_K.continuous
  · intro U hU
    filter_upwards [h_unif U hU] with i hi x hx
    simpa only [F, Function.comp_apply, ContinuousMap.coe_mk, domRestrict_apply,
      dite_eq_left hx] using hi ⟨x, hx⟩ (mem_univ _)

/-- **Locally uniform Arzelà–Ascoli on a weakly locally compact `σ`-compact space.** Suppose that
for every compact `K ⊆ X` there is `N` such that `{f (k + N)}` is equicontinuous on `K`, and
at each `x : X` the sequence eventually remains in a compact set. Then there exist a strictly
increasing `φ : ℕ → ℕ` and a continuous `g : X → Y` such that `f (φ i) → g` uniformly on every
compact subset of `X`. -/
theorem exists_subseq_tendstoUniformlyOn_compact {X Y : Type*}
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]
    [UniformSpace Y] [T2Space Y] [IsCountablyGenerated (𝓤 Y)]
    {f : ℕ → X → Y}
    (hequi : ∀ K : Set X, IsCompact K → ∃ N : ℕ, EquicontinuousOn (fun k : ℕ => f (k + N)) K)
    (hpt : ∀ x : X, ∃ (N : ℕ) (Q : Set Y), IsCompact Q ∧ ∀ n ≥ N, f n x ∈ Q) :
    ∃ (φ : ℕ → ℕ) (g : X → Y), StrictMono φ ∧ Continuous g ∧
      ∀ K : Set X, IsCompact K → TendstoUniformlyOn (fun i => f (φ i)) g atTop K := by
  classical
  let K : CompactExhaustion X := CompactExhaustion.choice X
  let P : ℕ → (ℕ → ℕ) → Prop := fun m σ =>
    ∃ g : X → Y, TendstoUniformlyOn (fun i => f (σ i)) g atTop (K m)
  have hstep : ∀ m (σ : ℕ → ℕ), StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P m (σ ∘ τ) := by
    intro m σ hσ
    obtain ⟨N, hN⟩ := hequi (K m) (K.isCompact m)
    have heqf : (fun k : ℕ => f (σ (k + N))) =
        (fun k : ℕ => f (k + N)) ∘ fun k => σ (k + N) - N := by
      funext k
      rw [Function.comp_apply,
        Nat.sub_add_cancel ((Nat.le_add_left N k).trans (hσ.id_le (k + N)))]
    have hcomp_eq : EquicontinuousOn (fun k : ℕ => f (σ (k + N))) (K m) :=
      heqf ▸ hN.comp _
    have hptσ : ∀ x ∈ K m, ∃ Q' : Set Y, IsCompact Q' ∧ ∀ n ≥ N, f (σ n) x ∈ Q' := by
      intro x _
      obtain ⟨N₂, Q, hQ, hxQ⟩ := hpt x
      refine ⟨Q ∪ ((Finset.range N₂).image (fun j => f j x) : Set Y),
        hQ.union (Finset.finite_toSet _).isCompact, fun n _ => ?_⟩
      rcases lt_or_ge (σ n) N₂ with hlt | hge
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hlt)))
      · exact Or.inl (hxQ (σ n) hge)
    obtain ⟨τ, g, hτ, _, hg⟩ :=
      exists_subseq_tendstoUniformlyOn_of_isCompact (K.isCompact m) hcomp_eq hptσ
    exact ⟨τ, hτ, g, hg⟩
  have hsub : ∀ m (σ τ : ℕ → ℕ), StrictMono σ → StrictMono τ → P m σ → P m (σ ∘ τ) := by
    intro m σ τ _ hτ ⟨g, hg⟩
    exact ⟨g, hg.seq_tendstoUniformlyOn τ hτ.tendsto_atTop⟩
  have hshift : ∀ m (σ : ℕ → ℕ) (k : ℕ), StrictMono σ → P m (fun i => σ (k + i)) → P m σ := by
    intro m σ k _ ⟨g, hg⟩
    refine ⟨g, fun U hU => ?_⟩
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hg U hU)
    refine eventually_atTop.2 ⟨k + M, fun j hj x hx => ?_⟩
    have hjM : M ≤ j - k := Nat.le_sub_of_add_le' hj
    simpa only [Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right k M) hj)] using
      hM (j - k) hjM x hx
  obtain ⟨φ, hφ_mono, hφ_P⟩ := exists_diagonal_subseq hstep hsub hshift
  choose gm hgm using hφ_P
  let g : X → Y := fun x => gm (K.find x) x
  have hEq : ∀ m, EqOn (gm m) g (K m) := fun m x hx =>
    tendsto_nhds_unique ((hgm m).tendsto_at hx) ((hgm (K.find x)).tendsto_at (K.mem_find x))
  have hgm_g : ∀ m, TendstoUniformlyOn (fun i => f (φ i)) g atTop (K m) :=
    fun m => (hgm m).congr_right (hEq m)
  refine ⟨φ, g, hφ_mono, continuous_iff_continuousAt.2 fun x => ?_, fun S hS => ?_⟩
  · obtain ⟨m, hm⟩ := K.exists_mem_nhds x
    obtain ⟨N, hN⟩ := hequi (K m) (K.isCompact m)
    have hf_cont : ∃ᶠ i in atTop, ContinuousOn (fun y => f (φ i) y) (K m) := by
      refine (eventually_ge_atTop N).frequently.mono fun i hi => ?_
      have hφi : N ≤ φ i := hi.trans (hφ_mono.id_le i)
      simpa only [Nat.sub_add_cancel hφi] using hN.continuousOn (φ i - N)
    exact ((hgm_g m).continuousOn hf_cont).continuousAt hm
  · obtain ⟨m, hm⟩ := K.exists_superset_of_isCompact hS
    exact (hgm_g m).mono hm

/-- **Locally uniform Arzelà–Ascoli on an open set `W ⊆ E`.** For an open subset `W` of a locally
compact second-countable space `E` and a `T2Space` uniform space `Y` with countably generated
uniformity, eventual equicontinuity on every compact `K ⊆ W` and eventual pointwise compactness on
`W` yield a strictly increasing subsequence converging uniformly on every compact `K ⊆ W` to a
limit continuous on `W`. -/
theorem exists_subseq_tendstoUniformlyOn_isOpen {E Y : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [UniformSpace Y] [T2Space Y] [IsCountablyGenerated (𝓤 Y)]
    {W : Set E} (hW : IsOpen W) {f : ℕ → E → Y}
    (hequi : ∀ K ⊆ W, IsCompact K → ∃ N : ℕ, EquicontinuousOn (fun k : ℕ => f (k + N)) K)
    (hpt : ∀ x ∈ W, ∃ (N : ℕ) (Q : Set Y), IsCompact Q ∧ ∀ n ≥ N, f n x ∈ Q) :
    ∃ (φ : ℕ → ℕ) (g : E → Y), StrictMono φ ∧ ContinuousOn g W ∧
      ∀ K ⊆ W, IsCompact K → TendstoUniformlyOn (fun i => f (φ i)) g atTop K := by
  classical
  have : LocallyCompactSpace W := hW.locallyCompactSpace
  let fW : ℕ → W → Y := fun n x => f n x.1
  have hequiW :
      ∀ KW : Set W, IsCompact KW → ∃ N : ℕ, EquicontinuousOn (fun k => fW (k + N)) KW := by
    intro KW hKW
    obtain ⟨N, hN⟩ := hequi (Subtype.val '' KW)
      (image_subset_iff.2 fun x _ => x.2) (hKW.image continuous_subtype_val)
    refine ⟨N, fun x₀ hx₀ U hU => ?_⟩
    exact ((continuous_subtype_val.continuousWithinAt (s := KW) (x := x₀)).tendsto_nhdsWithin
      (mapsTo_image Subtype.val KW)).eventually (hN x₀.1 (mem_image_of_mem _ hx₀) U hU)
  have hptW : ∀ x : W, ∃ (N : ℕ) (Q : Set Y), IsCompact Q ∧ ∀ n ≥ N, fW n x ∈ Q :=
    fun x => hpt x.1 x.2
  obtain ⟨φ, gW, hφ_mono, hgW_cont, hgW_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_compact hequiW hptW
  let g : E → Y := fun x => if hx : x ∈ W then gW ⟨x, hx⟩ else f 0 x
  refine ⟨φ, g, hφ_mono, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hdom : W.domRestrict g = gW := by
      ext ⟨x, hx⟩
      simp only [g, domRestrict_apply, dite_eq_left hx]
    simpa only [hdom] using hgW_cont
  · intro K hKW hK U hU
    let KW : Set W := Subtype.val ⁻¹' K
    have hKW_c : IsCompact KW := IsInducing.subtypeVal.isCompact_iff.2 <| by
      simpa only [KW, Subtype.image_preimage_coe, inter_eq_self_of_subset_right hKW] using hK
    filter_upwards [hgW_unif KW hKW_c U hU] with i hi x hx
    simpa only [g, dite_eq_left (hKW hx), fW] using hi ⟨x, hKW hx⟩ hx

/-- Metric `ε–δ` characterization of `UniformEquicontinuousOn`. -/
theorem uniformEquicontinuousOn_iff_dist {ι E Y : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace Y] {F : ι → E → Y} {S : Set E} :
    UniformEquicontinuousOn F S ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → ∀ i, dist (F i x) (F i y) < ε := by
  rw [← uniformEquicontinuous_restrict_iff, Metric.uniformEquicontinuous_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hxy⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx y hy hdist i => hxy ⟨x, hx⟩ ⟨y, hy⟩ hdist i⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hxy⟩ := h ε hε
    exact ⟨δ, hδ, fun x y hdist i => hxy x.1 x.2 y.1 y.2 hdist i⟩

/-- **Locally uniform Arzelà–Ascoli for uniformly equicontinuous families on compact sets.**
Specialization of `exists_subseq_tendstoUniformlyOn_isOpen` to metric spaces, where each compact
subset `K ⊆ W` admits an index `N` and a compact target set `Q ⊆ Y` containing `f n '' K` and
with `{f (k + N)}` uniformly equicontinuous on `K`. -/
theorem exists_subseq_tendstoUniformlyOn_of_uniformEquicontinuousOn {E Y : Type*}
    [PseudoMetricSpace E] [LocallyCompactSpace E] [SigmaCompactSpace E]
    [MetricSpace Y] {W : Set E} (hW : IsOpen W) {f : ℕ → E → Y}
    (hK : ∀ K ⊆ W, IsCompact K → ∃ (N : ℕ) (Q : Set Y), IsCompact Q ∧
      (∀ n ≥ N, ∀ x ∈ K, f n x ∈ Q) ∧
      UniformEquicontinuousOn (fun k : ℕ => f (k + N)) K) :
    ∃ (φ : ℕ → ℕ) (g : E → Y), StrictMono φ ∧ ContinuousOn g W ∧
      ∀ K ⊆ W, IsCompact K → TendstoUniformlyOn (fun i => f (φ i)) g atTop K := by
  refine exists_subseq_tendstoUniformlyOn_isOpen hW ?_ ?_
  · intro K hKW hKc
    obtain ⟨N, _, _, _, hequi⟩ := hK K hKW hKc
    exact ⟨N, hequi.equicontinuousOn⟩
  · intro x hx
    obtain ⟨N, Q, hQ, hQx, _⟩ := hK {x} (singleton_subset_iff.2 hx) isCompact_singleton
    exact ⟨N, Q, hQ, fun n hn => hQx n hn x (mem_singleton x)⟩

/-- **Locally uniform Arzelà–Ascoli for proper metric targets (ball bound).** On an open set
`W ⊆ E` in a locally compact `σ`-compact pseudometric space `E`, if for every compact `K ⊆ W` there
are `N` and `A` such that for `n ≥ N`, `f n (K)` stays inside `closedBall y₀ A` and `{f n | n ≥ N}`
is uniformly `ε–δ` equicontinuous on `K`, then a subsequence converges uniformly on every compact
`K ⊆ W` to a continuous limit on `W`. -/
theorem exists_subseq_tendstoUniformlyOn_of_proper_ball {E Y : Type*}
    [PseudoMetricSpace E] [LocallyCompactSpace E] [SigmaCompactSpace E]
    [MetricSpace Y] [ProperSpace Y] {W : Set E} (hW : IsOpen W) {f : ℕ → E → Y} (y₀ : Y)
    (hK : ∀ K ⊆ W, IsCompact K → ∃ (N : ℕ) (A : ℝ),
      (∀ n ≥ N, ∀ x ∈ K, dist (f n x) y₀ ≤ A) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ n ≥ N, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
        dist (f n x) (f n y) < ε) :
    ∃ (φ : ℕ → ℕ) (g : E → Y), StrictMono φ ∧ ContinuousOn g W ∧
      ∀ K ⊆ W, IsCompact K → TendstoUniformlyOn (fun i => f (φ i)) g atTop K := by
  refine exists_subseq_tendstoUniformlyOn_of_uniformEquicontinuousOn hW fun K hKW hKc => ?_
  obtain ⟨N, A, hbd, heq⟩ := hK K hKW hKc
  refine ⟨N, Metric.closedBall y₀ A, isCompact_closedBall y₀ A, hbd, ?_⟩
  rw [uniformEquicontinuousOn_iff_dist]
  intro ε hε
  obtain ⟨δ, hδ, hxy⟩ := heq ε hε
  exact ⟨δ, hδ, fun x hx y hy hdist k => hxy (k + N) (Nat.le_add_left N k) x hx y hy hdist⟩

/-- **Locally uniform Arzelà–Ascoli for proper normed targets.** Normed-target variant of
`exists_subseq_tendstoUniformlyOn_of_proper_ball` with uniform norm bound `‖f n x‖ ≤ A` on each
compact `K ⊆ W` for `n ≥ N`. -/
theorem exists_subseq_tendstoUniformlyOn_of_proper_normed {E Y : Type*}
    [PseudoMetricSpace E] [LocallyCompactSpace E] [SigmaCompactSpace E]
    [NormedAddCommGroup Y] [ProperSpace Y] {W : Set E} (hW : IsOpen W) {f : ℕ → E → Y}
    (hK : ∀ K ⊆ W, IsCompact K → ∃ (N : ℕ) (A : ℝ),
      (∀ n ≥ N, ∀ x ∈ K, ‖f n x‖ ≤ A) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ n ≥ N, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
        dist (f n x) (f n y) < ε) :
    ∃ (φ : ℕ → ℕ) (g : E → Y), StrictMono φ ∧ ContinuousOn g W ∧
      ∀ K ⊆ W, IsCompact K → TendstoUniformlyOn (fun i => f (φ i)) g atTop K := by
  refine exists_subseq_tendstoUniformlyOn_of_proper_ball hW (0 : Y) fun K hKW hKc => ?_
  simpa only [dist_zero_right] using hK K hKW hKc

/-- **Generalized uniform-margin lemma (lower semicontinuous form).** If `K` is compact in a
topological space `X`, `U` is open, `F : X → ℝ` is lower semicontinuous on `K`, and the sublevel
`{z ∈ K | F z ≤ c}` is contained in `U`, then `{z ∈ K | F z ≤ c + δ} ⊆ U` for some `δ > 0`. -/
theorem exists_pos_sublevel_subset_of_lowerSemicontinuousOn {X : Type*} [TopologicalSpace X]
    {K U : Set X} {F : X → ℝ} {c : ℝ} (hK : IsCompact K) (hU : IsOpen U)
    (hF : LowerSemicontinuousOn F K) (hsub : {z ∈ K | F z ≤ c} ⊆ U) :
    ∃ δ > 0, {z ∈ K | F z ≤ c + δ} ⊆ U := by
  rcases (K \ U).eq_empty_or_nonempty with h_empty | h_ne
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    by_contra hzU
    exact (Set.eq_empty_iff_forall_notMem.1 h_empty z) ⟨hz.1, hzU⟩
  · obtain ⟨z₀, ⟨hz₀K, hz₀U⟩, hmin⟩ :=
      (hF.mono sdiff_subset).exists_isMinOn h_ne (hK.diff hU)
    have hc : c < F z₀ := lt_of_not_ge fun hle => hz₀U (hsub ⟨hz₀K, hle⟩)
    refine ⟨(F z₀ - c) / 2, by linarith, fun z ⟨hzK, hzle⟩ => ?_⟩
    by_contra hzU
    have hzmin : F z₀ ≤ F z := hmin ⟨hzK, hzU⟩
    linarith

/-- **Uniform-margin compactness lemma.** If `K` is compact in a topological space `X`, `U` is
open, `F : X → ℝ` is continuous and nonnegative on `K`, and `{z ∈ K | F z = 0} ⊆ U`, then there
is `δ > 0` such that `{z ∈ K | F z ≤ δ} ⊆ U`. -/
theorem exists_pos_sublevel_subset_of_continuousOn {X : Type*} [TopologicalSpace X]
    {K U : Set X} {F : X → ℝ} (hK : IsCompact K) (hU : IsOpen U)
    (hF : ContinuousOn F K) (hF0 : ∀ z ∈ K, 0 ≤ F z)
    (hsub : {z ∈ K | F z = 0} ⊆ U) :
    ∃ δ > 0, {z ∈ K | F z ≤ δ} ⊆ U := by
  have hsub' : {z ∈ K | F z ≤ 0} ⊆ U := fun z ⟨hzK, hzle⟩ =>
    hsub ⟨hzK, le_antisymm hzle (hF0 z hzK)⟩
  simpa only [zero_add] using
    exists_pos_sublevel_subset_of_lowerSemicontinuousOn hK hU hF.lowerSemicontinuousOn hsub'

end AnalysisBase.FunctionalAnalysis
