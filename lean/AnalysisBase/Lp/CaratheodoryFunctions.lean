/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Carathéodory Functions, Scorza–Dragoni Theorem, and Measurable Infima

This module establishes three foundational properties of Carathéodory integrands
$f : X \times \mathbb{R}^m \to \mathbb{R}$ (measurable in $x$ for each $y \in \mathbb{R}^m$ and
continuous in $y$ for each $x \in X$), following Ekeland and Temam, *Convex Analysis and
Variational Problems*, Chapter VIII, §1.3–1.4, and Evans and Gariepy, *Measure Theory and Fine
Properties of Functions*, §1.2, Theorem 1.14:

1. `AnalysisBase.Lp.caratheodory_jointly_measurable`: joint measurability of $f$ on
   $X \times \mathbb{R}^m$.
2. `AnalysisBase.Lp.scorza_dragoni`: the Scorza–Dragoni theorem on sets
   $\Omega \subseteq \mathbb{R}^n$ of finite Lebesgue measure, proved via a private Lusin theorem
   into second-countable spaces applied to the induced map
   $x \mapsto f(x, \cdot) \in C(\mathbb{R}^m, \mathbb{R})$.
3. `AnalysisBase.Lp.caratheodory_infimum_measurable`: measurability of the marginal infimum
   $x \mapsto \inf_{y \in C} f(x, y)$ over a nonempty compact set $C \subseteq \mathbb{R}^m$ and
   existence of a measurable argmin selection $u : X \to \mathbb{R}^m$.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

/-! ### 1. Joint measurability of Carathéodory integrands -/

/-- **Joint measurability of Carathéodory integrands** (Ekeland–Temam, Chapter VIII, §1.3,
Proposition 1.1, p. 234): if $f : X \times \mathbb{R}^m \to \mathbb{R}$ is measurable in $x$ for
each $y \in \mathbb{R}^m$ and continuous in $y$ for each $x \in X$, then $f$ is jointly measurable
on $X \times \mathbb{R}^m$. -/
theorem caratheodory_jointly_measurable
    {X : Type*} [MeasurableSpace X] {m : ℕ}
    {f : X × EuclideanSpace ℝ (Fin m) → ℝ}
    (hmeas : ∀ y, Measurable (fun x => f (x, y)))
    (hcont : ∀ x, Continuous (fun y => f (x, y))) :
    Measurable f := by
  have h_uncurry : Measurable (Function.uncurry fun y x => f (x, y)) :=
    measurable_uncurry_of_continuous_of_measurable hcont hmeas
  exact h_uncurry.comp measurable_swap

/-! ### 2. Private Lusin theorem and the Scorza–Dragoni theorem -/

/-- Private Lusin theorem for measurable maps from a finite-measure subset
$\Omega \subseteq \mathbb{R}^n$ into any second-countable topological space $\beta$ with
open-measurable Borel sets: for every $\varepsilon > 0$ there is a compact $K \subseteq \Omega$
with $\mathrm{volume}(\Omega \setminus K) < \varepsilon$ on which $\Phi$ is continuous. -/
private theorem exists_isCompact_continuousOn_of_measurable
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {β : Type*} [TopologicalSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β]
    {Φ : EuclideanSpace ℝ (Fin n) → β} (hΦ : Measurable Φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ Ω, IsCompact K ∧ volume (Ω \ K) < ENNReal.ofReal ε ∧ ContinuousOn Φ K := by
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by positivity
  have hε4 : ENNReal.ofReal (ε / 4) ≠ 0 := by positivity
  obtain ⟨K₀, hK₀_sub, hK₀_cpt, hK₀_cl, hK₀_meas⟩ :=
    hΩ.exists_isCompact_isClosed_sdiff_lt hΩ_fin hε2
  let B := TopologicalSpace.countableBasis β
  have : Countable B := (TopologicalSpace.countable_countableBasis β).to_subtype
  obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable' hε4 B
  have hA₁ : ∀ b : B, ∃ K₁ ⊆ Ω ∩ Φ ⁻¹' b.1,
      IsCompact K₁ ∧ IsClosed K₁ ∧ volume ((Ω ∩ Φ ⁻¹' b.1) \ K₁) < δ b := by
    intro b
    have hb_open : IsOpen b.1 := TopologicalSpace.isOpen_of_mem_countableBasis b.2
    have hm : MeasurableSet (Ω ∩ Φ ⁻¹' b.1) := hΩ.inter (hΦ hb_open.measurableSet)
    have hfin : volume (Ω ∩ Φ ⁻¹' b.1) ≠ ⊤ :=
      ne_top_of_le_ne_top hΩ_fin (measure_mono inter_subset_left)
    exact hm.exists_isCompact_isClosed_sdiff_lt hfin (hδ_pos b).ne'
  have hA₂ : ∀ b : B, ∃ K₂ ⊆ Ω \ Φ ⁻¹' b.1,
      IsCompact K₂ ∧ IsClosed K₂ ∧ volume ((Ω \ Φ ⁻¹' b.1) \ K₂) < δ b := by
    intro b
    have hb_open : IsOpen b.1 := TopologicalSpace.isOpen_of_mem_countableBasis b.2
    have hm : MeasurableSet (Ω \ Φ ⁻¹' b.1) := hΩ.diff (hΦ hb_open.measurableSet)
    have hfin : volume (Ω \ Φ ⁻¹' b.1) ≠ ⊤ :=
      ne_top_of_le_ne_top hΩ_fin (measure_mono sdiff_subset)
    exact hm.exists_isCompact_isClosed_sdiff_lt hfin (hδ_pos b).ne'
  choose K₁ hK₁_sub hK₁_cpt hK₁_cl hK₁_lt using hA₁
  choose K₂ hK₂_sub hK₂_cpt hK₂_cl hK₂_lt using hA₂
  let F : B → Set (EuclideanSpace ℝ (Fin n)) := fun b => K₁ b ∪ K₂ b
  let K : Set (EuclideanSpace ℝ (Fin n)) := K₀ ∩ ⋂ b : B, F b
  have hK_sub : K ⊆ Ω := inter_subset_left.trans hK₀_sub
  have hK_cl : IsClosed K :=
    hK₀_cl.inter (isClosed_iInter fun b => (hK₁_cl b).union (hK₂_cl b))
  have hK_cpt : IsCompact K := hK₀_cpt.of_isClosed_subset hK_cl inter_subset_left
  have h_diff_F : ∀ b : B,
      Ω \ F b ⊆ ((Ω ∩ Φ ⁻¹' b.1) \ K₁ b) ∪ ((Ω \ Φ ⁻¹' b.1) \ K₂ b) := by
    intro b x ⟨hxΩ, hxF⟩
    simp only [F, mem_union, not_or] at hxF
    by_cases hx : x ∈ Φ ⁻¹' b.1
    · exact Or.inl ⟨⟨hxΩ, hx⟩, hxF.1⟩
    · exact Or.inr ⟨⟨hxΩ, hx⟩, hxF.2⟩
  have h_diff_K : Ω \ K ⊆ (Ω \ K₀) ∪ ⋃ b : B, (Ω \ F b) := by
    intro x ⟨hxΩ, hxK⟩
    simp only [K, mem_inter_iff, mem_iInter, not_and_or, not_forall] at hxK
    rcases hxK with hxK₀ | ⟨b, hxb⟩
    · exact Or.inl ⟨hxΩ, hxK₀⟩
    · exact Or.inr (mem_iUnion.mpr ⟨b, hxΩ, hxb⟩)
  have hK_meas : volume (Ω \ K) < ENNReal.ofReal ε := by
    calc volume (Ω \ K)
      _ ≤ volume ((Ω \ K₀) ∪ ⋃ b : B, (Ω \ F b)) := measure_mono h_diff_K
      _ ≤ volume (Ω \ K₀) + volume (⋃ b : B, (Ω \ F b)) := measure_union_le _ _
      _ ≤ volume (Ω \ K₀) + ∑' b : B, volume (Ω \ F b) := by
          gcongr
          exact measure_iUnion_le _
      _ ≤ volume (Ω \ K₀) + ∑' b : B, (δ b + δ b) := by
          gcongr with b
          calc volume (Ω \ F b)
            _ ≤ volume (((Ω ∩ Φ ⁻¹' b.1) \ K₁ b) ∪ ((Ω \ Φ ⁻¹' b.1) \ K₂ b)) :=
                measure_mono (h_diff_F b)
            _ ≤ volume ((Ω ∩ Φ ⁻¹' b.1) \ K₁ b) + volume ((Ω \ Φ ⁻¹' b.1) \ K₂ b) :=
                measure_union_le _ _
            _ ≤ δ b + δ b := add_le_add (hK₁_lt b).le (hK₂_lt b).le
      _ = volume (Ω \ K₀) + (∑' b : B, δ b + ∑' b : B, δ b) := by rw [ENNReal.tsum_add]
      _ < ENNReal.ofReal (ε / 2) + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) :=
          ENNReal.add_lt_add hK₀_meas (ENNReal.add_lt_add hδ_sum hδ_sum)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  have hΦ_cont : ContinuousOn Φ K := by
    rw [(TopologicalSpace.isBasis_countableBasis β).continuousOn_iff]
    intro t ht
    let b : B := ⟨t, ht⟩
    refine ⟨(K₂ b)ᶜ, (hK₂_cl b).isOpen_compl, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff]
    refine ⟨fun ⟨hxt, hxK⟩ => ⟨fun hxK₂ => (hK₂_sub b hxK₂).2 hxt, hxK⟩,
      fun ⟨hxK₂, hxK⟩ => ⟨?_, hxK⟩⟩
    have hxF : x ∈ K₁ b ∪ K₂ b := (mem_iInter.mp hxK.2) b
    rcases hxF with hxK₁ | hxK₂'
    · exact (hK₁_sub b hxK₁).2
    · exact (hxK₂ hxK₂').elim
  exact ⟨K, hK_sub, hK_cpt, hK_meas, hΦ_cont⟩

/-- **Scorza–Dragoni theorem** (Ekeland–Temam, Chapter VIII, §1.3, p. 235; Evans–Gariepy, §1.2,
Theorem 1.14, p. 21): for a Carathéodory integrand
$f : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}$ and a measurable set
$\Omega \subseteq \mathbb{R}^n$ of finite Lebesgue measure, for every $\varepsilon > 0$ there
exists a compact subset $K \subseteq \Omega$ such that
$\mathrm{volume}(\Omega \setminus K) < \varepsilon$ and $f$ is jointly continuous on
$K \times \mathbb{R}^m$. -/
theorem scorza_dragoni
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hmeas : ∀ y, Measurable (fun x => f (x, y)))
    (hcont : ∀ x, Continuous (fun y => f (x, y)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ Ω, IsCompact K ∧ volume (Ω \ K) < ENNReal.ofReal ε ∧
      ContinuousOn f (K ×ˢ univ) := by
  let Φ : EuclideanSpace ℝ (Fin n) → C(EuclideanSpace ℝ (Fin m), ℝ) :=
    fun x => ⟨fun y => f (x, y), hcont x⟩
  have hΦ_meas : Measurable Φ := ContinuousMap.measurable_iff_eval.mpr hmeas
  obtain ⟨K, hK_sub, hK_cpt, hK_meas, hΦ_cont⟩ :=
    exists_isCompact_continuousOn_of_measurable hΩ hΩ_fin hΦ_meas hε
  have hf_cont : ContinuousOn f (K ×ˢ univ) :=
    continuous_eval.comp_continuousOn (hΦ_cont.prodMap continuousOn_id)
  exact ⟨K, hK_sub, hK_cpt, hK_meas, hf_cont⟩

/-! ### 3. Measurable infimum and measurable argmin selection over a compact set -/

/-- For any Carathéodory integrand $f : X \times \mathbb{R}^m \to \mathbb{R}$ and any subset
$A \subseteq \mathbb{R}^m$, the marginal infimum $x \mapsto \inf_{y \in A} f(x, y)$ is
measurable. -/
private theorem measurable_ciInf_caratheodory
    {X : Type*} [MeasurableSpace X] {m : ℕ}
    {f : X × EuclideanSpace ℝ (Fin m) → ℝ}
    (hmeas : ∀ y, Measurable (fun x => f (x, y)))
    (hcont : ∀ x, Continuous (fun y => f (x, y)))
    (A : Set (EuclideanSpace ℝ (Fin m))) :
    Measurable (fun x => ⨅ y : A, f (x, y.1)) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense A
  have : Countable S := hSc.to_subtype
  have h_eq : (fun x => ⨅ y : A, f (x, y.1)) = fun x => ⨅ s : S, f (x, s.1.1) := by
    ext x
    exact (hSd.ciInf' ((hcont x).comp continuous_subtype_val)).symm
  rw [h_eq]
  exact Measurable.iInf fun s => hmeas s.1.1

/-- On a nonempty compact set $A \subseteq \mathbb{R}^m$, for every $x \in X$ the continuous
function $y \mapsto f(x, y)$ attains its infimum $\inf_{z \in A} f(x, z)$ on $A$. -/
private theorem exists_eq_ciInf_on_compact
    {X : Type*} {m : ℕ}
    {f : X × EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ x, Continuous (fun y => f (x, y)))
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA : IsCompact A) (hAne : A.Nonempty) (x : X) :
    (∃ y ∈ A, f (x, y) = ⨅ z : A, f (x, z.1)) ∧
      ∀ z ∈ A, (⨅ w : A, f (x, w.1)) ≤ f (x, z) := by
  have : Nonempty A := hAne.to_subtype
  obtain ⟨y, hyA, hy_min⟩ := hA.exists_isMinOn hAne (hcont x).continuousOn
  have h_bdd : BddBelow (range fun z : A => f (x, z.1)) :=
    ⟨f (x, y), forall_mem_range.2 fun z => hy_min z.2⟩
  have h_eq : f (x, y) = ⨅ z : A, f (x, z.1) :=
    le_antisymm (le_ciInf fun z => hy_min z.2) (ciInf_le h_bdd ⟨y, hyA⟩)
  exact ⟨⟨y, hyA, h_eq⟩, fun z hz => h_eq ▸ hy_min hz⟩

/-- **Measurable infimum and measurable selection over a compact set** (Ekeland–Temam, Chapter VIII,
§1.4, Theorem 1.2, p. 236): for a Carathéodory integrand $f : X \times \mathbb{R}^m \to \mathbb{R}$
and a nonempty compact set $C \subseteq \mathbb{R}^m$, the marginal infimum
$x \mapsto \inf_{y \in C} f(x, y)$ is measurable and there exists a measurable selection
$u : X \to \mathbb{R}^m$ taking values in $C$ that attains the infimum at every $x \in X$. -/
theorem caratheodory_infimum_measurable
    {X : Type*} [MeasurableSpace X] {m : ℕ}
    {f : X × EuclideanSpace ℝ (Fin m) → ℝ}
    (hmeas : ∀ y, Measurable (fun x => f (x, y)))
    (hcont : ∀ x, Continuous (fun y => f (x, y)))
    {C : Set (EuclideanSpace ℝ (Fin m))} (hC : IsCompact C) (hCne : C.Nonempty) :
    Measurable (fun x => ⨅ y : C, f (x, y)) ∧
      ∃ u : X → EuclideanSpace ℝ (Fin m),
        Measurable u ∧ (∀ x, u x ∈ C) ∧
          (∀ x, f (x, u x) = ⨅ y : C, f (x, y)) ∧
          ∀ x y, y ∈ C → f (x, u x) ≤ f (x, y) := by
  classical
  have h_inf_meas : Measurable (fun x => ⨅ y : C, f (x, y)) :=
    measurable_ciInf_caratheodory hmeas hcont C
  refine ⟨h_inf_meas, ?_⟩
  have : Nonempty C := hCne.to_subtype
  let d : ℕ → C := TopologicalSpace.denseSeq C
  have hd_dense : DenseRange d := TopologicalSpace.denseRange_denseSeq C
  let K : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin m)) :=
    fun n k => C ∩ Metric.closedBall (d k).1 ((1 / 2 : ℝ) ^ n)
  have hK_cpt : ∀ n k, IsCompact (K n k) :=
    fun n k => hC.inter (isCompact_closedBall _ _)
  have hK_ne : ∀ n k, (K n k).Nonempty :=
    fun n k => ⟨(d k).1, (d k).2, Metric.mem_closedBall_self (by positivity)⟩
  let μK : ℕ → ℕ → X → ℝ := fun n k x => ⨅ y : K n k, f (x, y.1)
  let μC : X → ℝ := fun x => ⨅ y : C, f (x, y.1)
  have hμK_meas : ∀ n k, Measurable (μK n k) :=
    fun n k => measurable_ciInf_caratheodory hmeas hcont (K n k)
  -- For any point `y ∈ C` with `f (x, y) = μC x` and any `n`, there is `k` with `(d k).1` within
  -- `(1 / 2) ^ n` of `y` and `μK n k x = μC x`.
  have h_approx : ∀ (n : ℕ) (x : X) (y : EuclideanSpace ℝ (Fin m)),
      y ∈ C → f (x, y) = μC x →
      ∃ k : ℕ, dist (d k).1 y ≤ (1 / 2 : ℝ) ^ n ∧ μK n k x = μC x := by
    intro n x y hyC hfy
    have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    obtain ⟨k, hk_dist⟩ := Metric.mem_closure_range_iff.mp (hd_dense ⟨y, hyC⟩) ((1 / 2 : ℝ) ^ n) hr
    have hk_le : dist (d k).1 y ≤ (1 / 2 : ℝ) ^ n := by
      simpa [Subtype.dist_eq, dist_comm] using hk_dist.le
    have hyK : y ∈ K n k := ⟨hyC, by simpa [Metric.mem_closedBall, dist_comm] using hk_le⟩
    have h_le₁ : μK n k x ≤ μC x := by
      rw [← hfy]
      exact (exists_eq_ciInf_on_compact hcont (hK_cpt n k) (hK_ne n k) x).2 y hyK
    have h_le₂ : μC x ≤ μK n k x := by
      obtain ⟨⟨z, hzK, hfz⟩, -⟩ := exists_eq_ciInf_on_compact hcont (hK_cpt n k) (hK_ne n k) x
      have hfz' : f (x, z) = μK n k x := hfz
      rw [← hfz']
      exact (exists_eq_ciInf_on_compact hcont hC hCne x).2 z hzK.1
    exact ⟨k, hk_le, le_antisymm h_le₁ h_le₂⟩
  have h_step0 : ∀ x : X, ∃ k : ℕ, μK 0 k x = μC x := by
    intro x
    obtain ⟨⟨y, hyC, hfy⟩, -⟩ := exists_eq_ciInf_on_compact hcont hC hCne x
    obtain ⟨k, -, hk⟩ := h_approx 0 x y hyC hfy
    exact ⟨k, hk⟩
  obtain ⟨idx0, h_idx0_meas, h_idx0_eq⟩ :
      ∃ idx0 : X → ℕ, Measurable idx0 ∧ ∀ x, μK 0 (idx0 x) x = μC x :=
    ⟨fun x => Nat.find (h_step0 x),
      measurable_find h_step0 (fun k => measurableSet_eq_fun (hμK_meas 0 k) h_inf_meas),
      fun x => Nat.find_spec (h_step0 x)⟩
  let P : ℕ → ℕ → ℕ → X → Prop := fun n j k x =>
    μK n j x = μC x →
      dist (d k).1 (d j).1 ≤ 2 * (1 / 2 : ℝ) ^ n ∧ μK (n + 1) k x = μC x
  have hP_ex : ∀ n j (x : X), ∃ k : ℕ, P n j k x := by
    intro n j x
    by_cases hμ : μK n j x = μC x
    · obtain ⟨⟨y, hyK, hfy⟩, -⟩ :=
        exists_eq_ciInf_on_compact hcont (hK_cpt n j) (hK_ne n j) x
      have hfyC : f (x, y) = μC x := hfy.trans hμ
      obtain ⟨k, hk_dist, hk_eq⟩ := h_approx (n + 1) x y hyK.1 hfyC
      have hy_ball : dist y (d j).1 ≤ (1 / 2 : ℝ) ^ n :=
        Metric.mem_closedBall.mp hyK.2
      have h_tri : dist (d k).1 (d j).1 ≤ 2 * (1 / 2 : ℝ) ^ n := by
        calc dist (d k).1 (d j).1
          _ ≤ dist (d k).1 y + dist y (d j).1 := dist_triangle _ _ _
          _ ≤ (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ n := add_le_add hk_dist hy_ball
          _ ≤ (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n := by
              rw [pow_succ]
              linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) n]
          _ = 2 * (1 / 2 : ℝ) ^ n := by ring
      exact ⟨k, fun _ => ⟨h_tri, hk_eq⟩⟩
    · exact ⟨0, fun h => (hμ h).elim⟩
  have hP_meas : ∀ n j k, MeasurableSet {x : X | P n j k x} := by
    intro n j k
    have h_eq₁ : MeasurableSet {x : X | μK n j x = μC x} :=
      measurableSet_eq_fun (hμK_meas n j) h_inf_meas
    have h_eq₂ : MeasurableSet {x : X | μK (n + 1) k x = μC x} :=
      measurableSet_eq_fun (hμK_meas (n + 1) k) h_inf_meas
    have h_const : MeasurableSet {x : X | dist (d k).1 (d j).1 ≤ 2 * (1 / 2 : ℝ) ^ n} :=
      MeasurableSet.const _
    have h_set : {x : X | P n j k x} =
        {x : X | μK n j x = μC x}ᶜ ∪
          ({x : X | dist (d k).1 (d j).1 ≤ 2 * (1 / 2 : ℝ) ^ n} ∩
            {x : X | μK (n + 1) k x = μC x}) := by
      ext x
      simp only [P, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, imp_iff_not_or]
    rw [h_set]
    exact h_eq₁.compl.union (h_const.inter h_eq₂)
  obtain ⟨nextIdx, h_nextIdx_meas, h_nextIdx_spec⟩ :
      ∃ nextIdx : ℕ → ℕ → X → ℕ,
        (∀ n j, Measurable (nextIdx n j)) ∧ ∀ n j x, P n j (nextIdx n j x) x :=
    ⟨fun n j x => Nat.find (hP_ex n j x),
      fun n j => measurable_find (hP_ex n j) (hP_meas n j),
      fun n j x => Nat.find_spec (hP_ex n j x)⟩
  let idx : ℕ → X → ℕ := fun n =>
    Nat.rec idx0 (fun n g x => nextIdx n (g x) x) n
  have h_idx_meas : ∀ n, Measurable (idx n) := by
    intro n
    induction n with
    | zero => exact h_idx0_meas
    | succ n ih =>
      have h_pair : Measurable (fun p : X × ℕ => nextIdx n p.2 p.1) :=
        measurable_from_prod_countable_left fun j => h_nextIdx_meas n j
      exact h_pair.comp (measurable_id.prodMk ih)
  have h_idx_eq : ∀ n x, μK n (idx n x) x = μC x := by
    intro n
    induction n with
    | zero => exact h_idx0_eq
    | succ n ih =>
      intro x
      exact (h_nextIdx_spec n (idx n x) x (ih x)).2
  have h_idx_dist : ∀ n x,
      dist (d (idx n x)).1 (d (idx (n + 1) x)).1 ≤ 2 * (1 / 2 : ℝ) ^ n := by
    intro n x
    rw [dist_comm]
    exact (h_nextIdx_spec n (idx n x) x (h_idx_eq n x)).1
  let uSeq : ℕ → X → EuclideanSpace ℝ (Fin m) := fun n x => (d (idx n x)).1
  have huSeq_meas : ∀ n, Measurable (uSeq n) :=
    fun n => (measurable_from_nat (f := fun k => (d k).1)).comp (h_idx_meas n)
  have huSeq_cauchy : ∀ x, CauchySeq (fun n => uSeq n x) :=
    fun x => cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) (fun n => h_idx_dist n x)
  have huSeq_conv : ∀ x, ∃ l, Tendsto (fun n => uSeq n x) atTop (𝓝 l) :=
    fun x => cauchySeq_tendsto_of_complete (huSeq_cauchy x)
  choose u hu_tendsto using huSeq_conv
  have hu_meas : Measurable u :=
    measurable_of_tendsto_metrizable huSeq_meas (tendsto_pi_nhds.mpr hu_tendsto)
  have hu_mem : ∀ x, u x ∈ C :=
    fun x => hC.isClosed.mem_of_tendsto (hu_tendsto x)
      (Eventually.of_forall fun n => (d (idx n x)).2)
  have hu_eq : ∀ x, f (x, u x) = μC x := by
    intro x
    have h_ex_y : ∀ n : ℕ, ∃ y ∈ K n (idx n x), f (x, y) = μC x := by
      intro n
      obtain ⟨⟨y, hyK, hfy⟩, -⟩ :=
        exists_eq_ciInf_on_compact hcont (hK_cpt n (idx n x)) (hK_ne n (idx n x)) x
      exact ⟨y, hyK, hfy.trans (h_idx_eq n x)⟩
    choose y hyK hfy using h_ex_y
    have hy_tendsto : Tendsto y atTop (𝓝 (u x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h_pow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hu_tendsto x)) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp h_pow) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have h1 : dist (y n) (uSeq n x) ≤ (1 / 2 : ℝ) ^ n :=
        Metric.mem_closedBall.mp (hyK n).2
      have h2 : (1 / 2 : ℝ) ^ n < ε / 2 := by
        simpa [Real.dist_eq, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)] using
          hN₂ n (le_of_max_le_right hn)
      have h3 : dist (uSeq n x) (u x) < ε / 2 := hN₁ n (le_of_max_le_left hn)
      calc dist (y n) (u x)
        _ ≤ dist (y n) (uSeq n x) + dist (uSeq n x) (u x) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt h2) h3
        _ = ε := add_halves ε
    have hf_tendsto : Tendsto (fun n => f (x, y n)) atTop (𝓝 (f (x, u x))) :=
      ((hcont x).tendsto (u x)).comp hy_tendsto
    have hf_const : Tendsto (fun n => f (x, y n)) atTop (𝓝 (μC x)) := by
      simp [hfy]
    exact tendsto_nhds_unique hf_tendsto hf_const
  refine ⟨u, hu_meas, hu_mem, hu_eq, fun x y hyC => ?_⟩
  rw [hu_eq x]
  exact (exists_eq_ciInf_on_compact hcont hC hCne x).2 y hyC

end AnalysisBase.Lp
