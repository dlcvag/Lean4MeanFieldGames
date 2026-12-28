/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Essential Suprema of Families of Measurable Functions

This file formalizes Bogachev, *Measure Theory* (2007), Theorem 4.7.1, as cited in Gomes and Üçer
(2026), Lemma `lub-lemma`:

- `AnalysisBase.Lp.exists_essential_supremum_ereal` (`Essential-Supremum-Family-Exists`): on a
  $\sigma$-finite measure space, every family of measurable functions into $[-\infty, \infty]$
  (`EReal`) admits a measurable essential supremum.
- `AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_ereal`
  (`Essential-Supremum-Countable-Subfamily`): on a $\sigma$-finite measure space, the essential
  supremum of a nonempty family of measurable `EReal`-valued functions is realized by the pointwise
  supremum of a countable subfamily, which is the limit of its finite partial maxima.
- `AnalysisBase.Lp.exists_monotone_seq_essential_supremum_ereal`
  (`Essential-Supremum-Directed-Increasing`): if the nonempty family is directed upward almost
  everywhere, the essential supremum is the almost-everywhere limit of an almost-everywhere
  increasing sequence of members of the family.
- `AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_real`
  (`Essential-Supremum-Countable-Subfamily-Real`): finite-valued corollary for a nonempty family of
  measurable real-valued functions bounded above almost everywhere by a real-valued function.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AnalysisBase.Lp

/-! ### Helper lemmas on `EReal` and countable subfamilies -/

/-- Between any two strictly ordered elements of `EReal` there is a rational number. -/
private lemma exists_rat_btwn_ereal {a b : EReal} (hab : a < b) :
    ∃ q : ℚ, a < ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < b := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact (lt_irrefl _ hab).elim
    | coe r =>
      obtain ⟨q, hq⟩ := exists_rat_lt r
      exact ⟨q, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr hq⟩
    | top => exact ⟨0, EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
  | coe r₁ =>
    induction b using EReal.rec with
    | bot => exact (not_lt_bot hab).elim
    | coe r₂ =>
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hab)
      exact ⟨q, EReal.coe_lt_coe_iff.mpr hq₁, EReal.coe_lt_coe_iff.mpr hq₂⟩
    | top =>
      obtain ⟨q, hq⟩ := exists_rat_gt r₁
      exact ⟨q, EReal.coe_lt_coe_iff.mpr hq, EReal.coe_lt_top _⟩
  | top => exact (not_top_lt hab).elim

/-- For a family of measurable sets indexed by `ι` on an `SFinite` measure space, there exists a
countable subset of indices whose union almost everywhere contains every member of the family. -/
private lemma exists_countable_index_ae_subset_biUnion {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {S : ι → Set α} (hS : ∀ i, MeasurableSet (S i)) :
    ∃ J : Set ι, J.Countable ∧ ∀ i : ι, S i ≤ᵐ[μ] ⋃ j ∈ J, S j := by
  have hC : ∀ s ∈ range S, MeasurableSet s := by
    rintro _ ⟨i, rfl⟩
    exact hS i
  obtain ⟨D, hD_sub, hD_count, hD_ae⟩ := Measure.exists_ae_subset_biUnion_countable μ hC
  have : Countable D := hD_count.to_subtype
  let idx : D → ι := fun d => (hD_sub d.2).choose
  have hidx : ∀ d : D, S (idx d) = d.1 := fun d => (hD_sub d.2).choose_spec
  refine ⟨range idx, countable_range idx, fun i => ?_⟩
  filter_upwards [hD_ae (S i) (mem_range_self i)] with x hx hxi
  obtain ⟨s, hsD, hxs⟩ := mem_sUnion.mp (hx hxi)
  let d : D := ⟨s, hsD⟩
  refine mem_iUnion₂.mpr ⟨idx d, mem_range_self d, ?_⟩
  rwa [hidx d]

/-- Core construction: for any family of measurable `EReal`-valued functions on an `SFinite`
measure space, there is a countable set of indices `K : Set ι` whose pointwise supremum is the
essential supremum of the family. -/
private lemma exists_countable_set_essential_supremum_ereal {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {f : ι → α → EReal} (hf : ∀ i, Measurable (f i)) :
    ∃ K : Set ι, K.Countable ∧
      (∀ i, f i ≤ᵐ[μ] fun x => ⨆ j ∈ K, f j x) ∧
      ∀ h : α → EReal, (∀ i, f i ≤ᵐ[μ] h) → (fun x => ⨆ j ∈ K, f j x) ≤ᵐ[μ] h := by
  have h_rat : ∀ q : ℚ, ∃ J : Set ι, J.Countable ∧
      ∀ i : ι, {x | ((q : ℝ) : EReal) < f i x} ≤ᵐ[μ]
        ⋃ j ∈ J, {x | ((q : ℝ) : EReal) < f j x} := by
    intro q
    exact exists_countable_index_ae_subset_biUnion (μ := μ) fun i => (hf i) measurableSet_Ioi
  choose J hJ_count hJ_ae using h_rat
  let K : Set ι := ⋃ q : ℚ, J q
  have hK_count : K.Countable := countable_iUnion hJ_count
  refine ⟨K, hK_count, ?_, ?_⟩
  · intro i
    have h_all_q : ∀ᵐ x ∂μ, ∀ q : ℚ,
        x ∈ {x | ((q : ℝ) : EReal) < f i x} →
          x ∈ ⋃ j ∈ J q, {x | ((q : ℝ) : EReal) < f j x} :=
      ae_all_iff.mpr fun q => hJ_ae q i
    filter_upwards [h_all_q] with x hx
    by_contra! hlt
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn_ereal hlt
    have hx_mem := hx q hq_lt
    obtain ⟨j, hjJ, hqj⟩ := mem_iUnion₂.mp hx_mem
    have hjK : j ∈ K := mem_iUnion.mpr ⟨q, hjJ⟩
    have hle : f j x ≤ ⨆ k ∈ K, f k x := le_biSup (fun k => f k x) hjK
    exact not_lt_of_ge hle (hq_gt.trans hqj)
  · intro h hh
    have h_ball : ∀ᵐ x ∂μ, ∀ j ∈ K, f j x ≤ h x :=
      (ae_ball_iff hK_count).mpr fun j _ => hh j
    filter_upwards [h_ball] with x hx
    exact iSup₂_le hx

/-! ### Main results -/

/-- **Existence of the essential supremum** (Bogachev, *Measure Theory*, Theorem 4.7.1).
On a $\sigma$-finite measure space, every family $(f_i)_{i \in \iota}$ of measurable functions
into $[-\infty, \infty]$ (`EReal`) has an essential supremum: a measurable function $g$ such that
$f_i \le g$ almost everywhere for every $i \in \iota$, and $g \le h$ almost everywhere for every
function $h$ satisfying $f_i \le h$ almost everywhere for all $i \in \iota$. -/
theorem exists_essential_supremum_ereal {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {f : ι → α → EReal} (hf : ∀ i, Measurable (f i)) :
    ∃ g : α → EReal, Measurable g ∧ (∀ i, f i ≤ᵐ[μ] g) ∧
      ∀ h : α → EReal, (∀ i, f i ≤ᵐ[μ] h) → g ≤ᵐ[μ] h := by
  obtain ⟨K, hK_count, hK_le, hK_lub⟩ := exists_countable_set_essential_supremum_ereal (μ := μ) hf
  refine ⟨fun x => ⨆ j ∈ K, f j x, ?_, hK_le, hK_lub⟩
  exact Measurable.biSup K hK_count fun j _ => hf j

/-- **Countable-subfamily realization of the essential supremum** (Bogachev, Theorem 4.7.1;
Gomes and Üçer, Lemma `lub-lemma`).
On a $\sigma$-finite measure space, for every nonempty family $(f_i)_{i \in \iota}$ of measurable
functions into $[-\infty, \infty]$ (`EReal`), there exists a sequence $u : \mathbb{N} \to \iota$
such that the pointwise supremum $g(x) = \sup_{n \in \mathbb{N}} f_{u(n)}(x)$ is measurable, is the
essential supremum of the family, and is the pointwise (hence almost-everywhere) limit of the finite
partial maxima $\sup_{k \le n} f_{u(k)}(x)$. -/
theorem exists_countable_subfamily_essential_supremum_ereal {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [Nonempty ι] {f : ι → α → EReal}
    (hf : ∀ i, Measurable (f i)) :
    ∃ u : ℕ → ι,
      Measurable (fun x => ⨆ n : ℕ, f (u n) x) ∧
      (∀ i, f i ≤ᵐ[μ] fun x => ⨆ n : ℕ, f (u n) x) ∧
      (∀ h : α → EReal, (∀ i, f i ≤ᵐ[μ] h) → (fun x => ⨆ n : ℕ, f (u n) x) ≤ᵐ[μ] h) ∧
      ∀ x, Tendsto (fun n : ℕ => ⨆ k ≤ n, f (u k) x) atTop (𝓝 (⨆ n : ℕ, f (u n) x)) := by
  obtain ⟨K, hK_count, hK_le, _⟩ := exists_countable_set_essential_supremum_ereal (μ := μ) hf
  let i₀ : ι := Classical.arbitrary ι
  let K' : Set ι := insert i₀ K
  have hK'_count : K'.Countable := hK_count.insert i₀
  have hK'_ne : K'.Nonempty := insert_nonempty i₀ K
  obtain ⟨u, hu⟩ := hK'_count.exists_eq_range hK'_ne
  have h_sup_le : ∀ x, (⨆ j ∈ K, f j x) ≤ ⨆ n : ℕ, f (u n) x := by
    intro x
    refine iSup₂_le fun j hj => ?_
    have hj' : j ∈ range u := hu ▸ mem_insert_of_mem i₀ hj
    obtain ⟨n, rfl⟩ := hj'
    exact le_iSup (fun n : ℕ => f (u n) x) n
  refine ⟨u, Measurable.iSup (fun n => hf (u n)), ?_, ?_, ?_⟩
  · intro i
    exact (hK_le i).trans (Eventually.of_forall h_sup_le)
  · intro h hh
    have h_all : ∀ᵐ x ∂μ, ∀ n : ℕ, f (u n) x ≤ h x :=
      ae_all_iff.mpr fun n => hh (u n)
    filter_upwards [h_all] with x hx
    exact iSup_le hx
  · intro x
    have h_mono : Monotone (fun n : ℕ => ⨆ k ≤ n, f (u k) x) :=
      fun m n hmn => biSup_mono fun k hk => hk.trans hmn
    have h_eq : (⨆ n : ℕ, ⨆ k ≤ n, f (u k) x) = ⨆ n : ℕ, f (u n) x := by
      refine le_antisymm ?_ ?_
      · exact iSup_le fun n => iSup₂_le fun k _ => le_iSup (fun m => f (u m) x) k
      · exact iSup_le fun k => le_iSup_of_le k (le_iSup₂_of_le k le_rfl le_rfl)
    rw [← h_eq]
    exact tendsto_atTop_iSup h_mono

/-- **Directed-family realization of the essential supremum** (Bogachev, Theorem 4.7.1).
On a $\sigma$-finite measure space, if a nonempty family $(f_i)_{i \in \iota}$ of measurable
functions into $[-\infty, \infty]$ (`EReal`) is directed upward almost everywhere (for any
$i, j \in \iota$ there exists $k \in \iota$ with $f_i \le f_k$ and $f_j \le f_k$ almost
everywhere), then there exist a sequence $v : \mathbb{N} \to \iota$ and a measurable essential
supremum $g$ of the family such that $f_{v(n)} \le f_{v(n+1)}$ almost everywhere for all $n$ and
$f_{v(n)} \to g$ almost everywhere. -/
theorem exists_monotone_seq_essential_supremum_ereal {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [Nonempty ι] {f : ι → α → EReal}
    (hf : ∀ i, Measurable (f i))
    (hdir : ∀ i j : ι, ∃ k : ι, f i ≤ᵐ[μ] f k ∧ f j ≤ᵐ[μ] f k) :
    ∃ (v : ℕ → ι) (g : α → EReal),
      Measurable g ∧
      (∀ i, f i ≤ᵐ[μ] g) ∧
      (∀ h : α → EReal, (∀ i, f i ≤ᵐ[μ] h) → g ≤ᵐ[μ] h) ∧
      (∀ n : ℕ, f (v n) ≤ᵐ[μ] f (v (n + 1))) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => f (v n) x) atTop (𝓝 (g x)) := by
  obtain ⟨u, hg_meas, hu_le, hu_lub, _⟩ :=
    exists_countable_subfamily_essential_supremum_ereal (μ := μ) hf
  choose next hnext_left hnext_right using hdir
  let v : ℕ → ι := fun n => Nat.rec (u 0) (fun k vk => next vk (u (k + 1))) n
  have hv_mono : ∀ n : ℕ, f (v n) ≤ᵐ[μ] f (v (n + 1)) :=
    fun n => hnext_left (v n) (u (n + 1))
  have huv : ∀ n : ℕ, f (u n) ≤ᵐ[μ] f (v n) := by
    intro n
    induction n with
    | zero => exact EventuallyLE.rfl
    | succ k _ => exact hnext_right (v k) (u (k + 1))
  let g : α → EReal := fun x => ⨆ n : ℕ, f (u n) x
  refine ⟨v, g, hg_meas, hu_le, hu_lub, hv_mono, ?_⟩
  have h_ae_mono : ∀ᵐ x ∂μ, ∀ n : ℕ, f (v n) x ≤ f (v (n + 1)) x :=
    ae_all_iff.mpr hv_mono
  have h_ae_uv : ∀ᵐ x ∂μ, ∀ n : ℕ, f (u n) x ≤ f (v n) x :=
    ae_all_iff.mpr huv
  have h_ae_vg : ∀ᵐ x ∂μ, ∀ n : ℕ, f (v n) x ≤ g x :=
    ae_all_iff.mpr fun n => hu_le (v n)
  filter_upwards [h_ae_mono, h_ae_uv, h_ae_vg] with x hx_mono hx_uv hx_vg
  have h_monotone : Monotone (fun n : ℕ => f (v n) x) := monotone_nat_of_le_succ hx_mono
  have h_sup_eq : (⨆ n : ℕ, f (v n) x) = g x :=
    le_antisymm (iSup_le hx_vg) (iSup_mono hx_uv)
  rw [← h_sup_eq]
  exact tendsto_atTop_iSup h_monotone

/-- **Finite-valued countable-subfamily realization under a finite upper bound**
(Gomes and Üçer, Lemma `lub-lemma`, corrected finite-valued form).
On a $\sigma$-finite measure space, if a nonempty family $(f_i)_{i \in \iota}$ of measurable
real-valued functions is bounded above almost everywhere by a function $B : \alpha \to
\mathbb{R}$, then there exist a sequence $u : \mathbb{N} \to \iota$ and a measurable real-valued
function $g : \alpha \to \mathbb{R}$ such that $f_i \le g \le B$ almost everywhere for all $i$,
$g \le h$ almost everywhere for every upper bound $h$, and the finite partial maxima
$\sup_{k \le n} f_{u(k)}(x)$ converge to $g(x)$ for almost every $x$. -/
theorem exists_countable_subfamily_essential_supremum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [Nonempty ι] {f : ι → α → ℝ}
    (hf : ∀ i, Measurable (f i)) {B : α → ℝ}
    (hbdd : ∀ i, f i ≤ᵐ[μ] B) :
    ∃ (u : ℕ → ι) (g : α → ℝ),
      Measurable g ∧
      (∀ i, f i ≤ᵐ[μ] g) ∧
      g ≤ᵐ[μ] B ∧
      (∀ h : α → ℝ, (∀ i, f i ≤ᵐ[μ] h) → g ≤ᵐ[μ] h) ∧
      ∀ᵐ x ∂μ, Tendsto
        (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => f (u k) x))
        atTop (𝓝 (g x)) := by
  let fE : ι → α → EReal := fun i x => (f i x : EReal)
  have hfE : ∀ i, Measurable (fE i) := fun i => (hf i).coe_real_ereal
  obtain ⟨u, hgE_meas, hu_le, hu_lub, hu_tendsto⟩ :=
    exists_countable_subfamily_essential_supremum_ereal (μ := μ) hfE
  let gE : α → EReal := fun x => ⨆ n : ℕ, fE (u n) x
  let g : α → ℝ := fun x => (gE x).toReal
  have hg_meas : Measurable g := hgE_meas.ereal_toReal
  have h_ae_bdd : ∀ᵐ x ∂μ, ∀ n : ℕ, f (u n) x ≤ B x :=
    ae_all_iff.mpr fun n => hbdd (u n)
  have hgE_coe : ∀ᵐ x ∂μ, (g x : EReal) = gE x := by
    filter_upwards [h_ae_bdd] with x hx
    have h_bot : gE x ≠ ⊥ := by
      have h0 : (f (u 0) x : EReal) ≤ gE x := le_iSup (fun n : ℕ => fE (u n) x) 0
      exact ne_of_gt ((EReal.bot_lt_coe (f (u 0) x)).trans_le h0)
    have h_top : gE x ≠ ⊤ := by
      have hle : gE x ≤ (B x : EReal) :=
        iSup_le fun n => EReal.coe_le_coe_iff.mpr (hx n)
      exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top (B x)))
    exact EReal.coe_toReal h_top h_bot
  refine ⟨u, g, hg_meas, ?_, ?_, ?_, ?_⟩
  · intro i
    filter_upwards [hu_le i, hgE_coe] with x hx hx_coe
    exact EReal.coe_le_coe_iff.mp (hx.trans_eq hx_coe.symm)
  · filter_upwards [h_ae_bdd, hgE_coe] with x hx hx_coe
    have hle : gE x ≤ (B x : EReal) :=
      iSup_le fun n => EReal.coe_le_coe_iff.mpr (hx n)
    exact EReal.coe_le_coe_iff.mp (hx_coe.trans_le hle)
  · intro h hh
    have hhE : ∀ i, fE i ≤ᵐ[μ] fun x => (h x : EReal) := by
      intro i
      filter_upwards [hh i] with x hx
      exact EReal.coe_le_coe_iff.mpr hx
    filter_upwards [hu_lub (fun x => (h x : EReal)) hhE, hgE_coe] with x hx hx_coe
    exact EReal.coe_le_coe_iff.mp (hx_coe.trans_le hx)
  · filter_upwards [hgE_coe] with x hx_coe
    have h_fin_sup : ∀ n : ℕ,
        (((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => f (u k) x) : ℝ) : EReal) = ⨆ k ≤ n, fE (u k) x := by
      intro n
      refine le_antisymm ?_ ?_
      · obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ :=
          Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun k => f (u k) x)
        rw [hk₀_eq]
        exact le_iSup₂_of_le k₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem)) le_rfl
      · refine iSup₂_le fun k hk => EReal.coe_le_coe_iff.mpr ?_
        exact Finset.le_sup' (fun m => f (u m) x) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))
    have h_limE : Tendsto
        (fun n : ℕ => (((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => f (u k) x) : ℝ) : EReal))
        atTop (𝓝 (g x : EReal)) := by
      simp_rw [h_fin_sup, hx_coe]
      exact hu_tendsto x
    have h_real := (EReal.tendsto_toReal (EReal.coe_ne_top (g x))
      (EReal.coe_ne_bot (g x))).comp h_limE
    simpa only [Function.comp_def, EReal.toReal_coe] using h_real

end AnalysisBase.Lp
