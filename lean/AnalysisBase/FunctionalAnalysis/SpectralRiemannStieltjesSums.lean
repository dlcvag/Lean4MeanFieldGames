/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.SpectralFamily

/-!
# Riemann–Stieltjes sums for spectral families

This file was split from `AnalysisBase.FunctionalAnalysis.SpectralIntegral`. Following Friedman,
*Foundations of Modern Analysis* (Dover 1982), Section 6.7 (pp. 226–231), it holds the
preliminaries of the spectral integral:

* `TaggedPartition`: tagged partitions of a compact interval `[a, b]`, with their mesh, uniform
  partitions and partitions built from a finite set.
* `riemannStieltjesSum`, `scalarRiemannStieltjesSum`: the operator and scalar Riemann–Stieltjes
  sums.
* Algebraic properties of the sums (telescoping, additivity, multiplicativity, inner products),
  the refinement identity `riemannStieltjesSum_refinement`, and the Cauchy bound
  `riemannStieltjesSum_cauchy_real` for uniformly continuous real-valued functions.
-/

open scoped InnerProductSpace Topology
open Filter Set Polynomial

namespace AnalysisBase.FunctionalAnalysis


/-- A tagged partition `a = λ₀ < λ₁ < ... < λ_n = b` of `[a, b]` with `n ≥ 1` subintervals and
sample points `μ_k ∈ [λ_k, λ_{k+1}]`. -/
structure TaggedPartition (a b : ℝ) where
  /-- Number of subintervals. -/
  n : ℕ
  /-- At least one subinterval. -/
  hn : 0 < n
  /-- Strictly increasing grid points. -/
  pts : Fin (n + 1) → ℝ
  /-- Strict monotonicity of grid points. -/
  strictMono : StrictMono pts
  /-- Left endpoint equals `a`. -/
  first_eq : pts 0 = a
  /-- Right endpoint equals `b`. -/
  last_eq : pts (Fin.last n) = b
  /-- Sample points in each subinterval. -/
  tags : Fin n → ℝ
  /-- Each sample point lies in `[λ_k, λ_{k+1}]`. -/
  tag_mem : ∀ k : Fin n, tags k ∈ Set.Icc (pts k.castSucc) (pts k.succ)

namespace TaggedPartition

/-- The mesh `|P| = max_k (λ_{k+1} - λ_k)` of a tagged partition `P`. -/
def mesh {a b : ℝ} (P : TaggedPartition a b) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩
      (fun k : Fin P.n => P.pts k.succ - P.pts k.castSucc)

lemma sub_le_mesh {a b : ℝ} (P : TaggedPartition a b) (k : Fin P.n) :
    P.pts k.succ - P.pts k.castSucc ≤ P.mesh :=
  Finset.le_sup' (fun j : Fin P.n => P.pts j.succ - P.pts j.castSucc) (Finset.mem_univ k)

lemma mesh_pos {a b : ℝ} (P : TaggedPartition a b) : 0 < P.mesh := by
  let k0 : Fin P.n := ⟨0, P.hn⟩
  have hlt : P.pts k0.castSucc < P.pts k0.succ := P.strictMono Fin.castSucc_lt_succ
  exact lt_of_lt_of_le (sub_pos.mpr hlt) (P.sub_le_mesh k0)

lemma pts_mem_Icc {a b : ℝ} (P : TaggedPartition a b) (i : Fin (P.n + 1)) :
    P.pts i ∈ Set.Icc a b := by
  constructor
  · exact P.first_eq.symm.le.trans (P.strictMono.monotone (Fin.zero_le i))
  · exact (P.strictMono.monotone (Fin.le_last i)).trans P.last_eq.le

lemma tag_mem_Icc {a b : ℝ} (P : TaggedPartition a b) (k : Fin P.n) :
    P.tags k ∈ Set.Icc a b :=
  ⟨(P.pts_mem_Icc k.castSucc).1.trans (P.tag_mem k).1,
    (P.tag_mem k).2.trans (P.pts_mem_Icc k.succ).2⟩

/-- Uniform partition of `[a, b]` (`a < b`) into `N + 1` equal subintervals, with left-endpoint
tags. -/
noncomputable def uniform {a b : ℝ} (hab : a < b) (N : ℕ) : TaggedPartition a b where
  n := N + 1
  hn := Nat.succ_pos N
  pts := fun i => a + (i.val : ℝ) * (b - a) / ((N + 1 : ℕ) : ℝ)
  strictMono := by
    intro i j hij
    have hpos : (0 : ℝ) < (b - a) / ((N + 1 : ℕ) : ℝ) :=
      div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.succ_pos N))
    have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    have hmul : (i.val : ℝ) * ((b - a) / ((N + 1 : ℕ) : ℝ)) <
        (j.val : ℝ) * ((b - a) / ((N + 1 : ℕ) : ℝ)) :=
      mul_lt_mul_of_pos_right hij' hpos
    have h1 : a + (i.val : ℝ) * (b - a) / ((N + 1 : ℕ) : ℝ) =
        a + (i.val : ℝ) * ((b - a) / ((N + 1 : ℕ) : ℝ)) := by ring
    have h2 : a + (j.val : ℝ) * (b - a) / ((N + 1 : ℕ) : ℝ) =
        a + (j.val : ℝ) * ((b - a) / ((N + 1 : ℕ) : ℝ)) := by ring
    linarith
  first_eq := by simp
  last_eq := by
    have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    simp only [Fin.val_last]
    field_simp [hne]
    ring
  tags := fun k => a + (k.val : ℝ) * (b - a) / ((N + 1 : ℕ) : ℝ)
  tag_mem := fun k => by
    refine ⟨le_rfl, ?_⟩
    have hpos : (0 : ℝ) ≤ (b - a) / ((N + 1 : ℕ) : ℝ) :=
      div_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg _)
    have hdiff : (a + (k.succ.val : ℝ) * (b - a) / ((N + 1 : ℕ) : ℝ)) -
        (a + (k.val : ℝ) * (b - a) / ((N + 1 : ℕ) : ℝ)) =
        (b - a) / ((N + 1 : ℕ) : ℝ) := by
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    linarith

lemma mesh_uniform {a b : ℝ} (hab : a < b) (N : ℕ) :
    (uniform hab N).mesh = (b - a) / ((N + 1 : ℕ) : ℝ) := by
  dsimp only [mesh, uniform]
  have hconst : ∀ k : Fin (N + 1),
      (a + ((k.succ.val : ℝ)) * (b - a) / ((N + 1 : ℕ) : ℝ)) -
        (a + ((k.castSucc.val : ℝ)) * (b - a) / ((N + 1 : ℕ) : ℝ)) =
        (b - a) / ((N + 1 : ℕ) : ℝ) := by
    intro k
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hconst]
  exact Finset.sup'_const _ _

/-- Build a `TaggedPartition a b` from any finite set `S ⊆ [a, b]` containing `a` and `b`
(with `a < b`), using left-endpoint tags. -/
noncomputable def ofFinset {a b : ℝ} (hab : a < b) (S : Finset ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (hsub : ∀ x ∈ S, x ∈ Set.Icc a b) : TaggedPartition a b := by
  have hcard : 2 ≤ S.card := by
    have hsub2 : ({a, b} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair hab.ne
    exact hcard2 ▸ Finset.card_le_card hsub2
  let n : ℕ := S.card - 1
  have hn : 0 < n := by omega
  have hcard_eq : S.card = n + 1 := by omega
  let emb : Fin (n + 1) ↪o ℝ := S.orderEmbOfFin hcard_eq
  have hfirst : emb 0 = a := by
    apply le_antisymm
    · have ha' : a ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin S hcard_eq]; exact ha
      obtain ⟨i, hi⟩ := ha'
      rw [← hi]
      exact emb.monotone (Fin.zero_le i)
    · exact (hsub (emb 0) (Finset.orderEmbOfFin_mem S hcard_eq 0)).1
  have hlast : emb (Fin.last n) = b := by
    apply le_antisymm
    · exact (hsub (emb (Fin.last n)) (Finset.orderEmbOfFin_mem S hcard_eq (Fin.last n))).2
    · have hb' : b ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin S hcard_eq]; exact hb
      obtain ⟨i, hi⟩ := hb'
      rw [← hi]
      exact emb.monotone (Fin.le_last i)
  exact
    { n := n
      hn := hn
      pts := emb
      strictMono := emb.strictMono
      first_eq := hfirst
      last_eq := hlast
      tags := fun k => emb k.castSucc
      tag_mem := fun k => ⟨le_rfl, emb.monotone Fin.castSucc_lt_succ.le⟩ }

lemma range_ofFinset {a b : ℝ} (hab : a < b) (S : Finset ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (hsub : ∀ x ∈ S, x ∈ Set.Icc a b) :
    Set.range (ofFinset hab S ha hb hsub).pts = (S : Set ℝ) := by
  dsimp only [ofFinset]
  exact Finset.range_orderEmbOfFin S _

end TaggedPartition

/-- Operator Riemann–Stieltjes sum `∑_k f(μ_k) • (E(λ_{k+1}) - E(λ_k))` (Friedman, §6.7, p. 226). -/
def riemannStieltjesSum {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {m M a b : ℝ}
    (E : SpectralFamily 𝕜 H m M) (f : ℝ → 𝕜) (P : TaggedPartition a b) : H →L[𝕜] H :=
  ∑ k : Fin P.n, f (P.tags k) • (E (P.pts k.succ) - E (P.pts k.castSucc))

/-- Scalar Riemann–Stieltjes sum `∑_k f(μ_k) * (g(λ_{k+1}) - g(λ_k))` (Friedman, §6.7, p. 230). -/
def scalarRiemannStieltjesSum {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}
    (g : ℝ → 𝕜) (f : ℝ → 𝕜) (P : TaggedPartition a b) : 𝕜 :=
  ∑ k : Fin P.n, f (P.tags k) * (g (P.pts k.succ) - g (P.pts k.castSucc))

section SumProperties

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {m M a b : ℝ}

/-- Telescoping sum over `Fin n`. -/
private lemma fin_sum_sub {G : Type*} [AddCommGroup G] :
    ∀ {n : ℕ} (f : Fin (n + 1) → G),
      ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub (fun i : Fin (n + 1) => f i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at ih ⊢
    rw [ih]
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    have hcast : (Fin.last n).castSucc = Fin.castSucc (Fin.last n) := rfl
    rw [hlast]
    abel

/-- Telescoping sum of spectral projections over a partition:
`∑_k (E(λ_{k+1}) - E(λ_k)) = E(b) - E(a)`. -/
lemma sum_proj_diff (E : SpectralFamily 𝕜 H m M) (P : TaggedPartition a b) :
    ∑ k : Fin P.n, (E (P.pts k.succ) - E (P.pts k.castSucc)) = E b - E a := by
  rw [fin_sum_sub (fun i : Fin (P.n + 1) => E (P.pts i)), P.last_eq, P.first_eq]

/-- On `[m, M + ε]` (`ε > 0`), `∑_k (E(λ_{k+1}) - E(λ_k)) = 1`. -/
lemma sum_proj_diff_eq_one (E : SpectralFamily 𝕜 H m M) {ε : ℝ} (hε : 0 < ε)
    (P : TaggedPartition m (M + ε)) :
    ∑ k : Fin P.n, (E (P.pts k.succ) - E (P.pts k.castSucc)) = 1 := by
  rw [sum_proj_diff, E.eq_one_of_gt (M + ε) (by linarith), E.apply_left_eq_zero, sub_zero]

lemma riemannStieltjesSum_one (E : SpectralFamily 𝕜 H m M) {ε : ℝ} (hε : 0 < ε)
    (P : TaggedPartition m (M + ε)) :
    riemannStieltjesSum E (fun _ => (1 : 𝕜)) P = 1 := by
  simp only [riemannStieltjesSum, one_smul]
  exact sum_proj_diff_eq_one E hε P

lemma riemannStieltjesSum_add (E : SpectralFamily 𝕜 H m M) (f g : ℝ → 𝕜)
    (P : TaggedPartition a b) :
    riemannStieltjesSum E (fun t => f t + g t) P =
      riemannStieltjesSum E f P + riemannStieltjesSum E g P := by
  simp only [riemannStieltjesSum, add_smul, Finset.sum_add_distrib]

lemma riemannStieltjesSum_smul (E : SpectralFamily 𝕜 H m M) (c : 𝕜) (f : ℝ → 𝕜)
    (P : TaggedPartition a b) :
    riemannStieltjesSum E (fun t => c * f t) P = c • riemannStieltjesSum E f P := by
  simp only [riemannStieltjesSum, Finset.smul_sum, smul_smul]

/-- Multiplicativity of operator Riemann–Stieltjes sums: because the increments `E(Δ_k)` are
mutually orthogonal projections, `S_P(f * g) = S_P(f) * S_P(g)` identically for every partition. -/
lemma riemannStieltjesSum_mul (E : SpectralFamily 𝕜 H m M) (f g : ℝ → 𝕜)
    (P : TaggedPartition a b) :
    riemannStieltjesSum E (fun t => f t * g t) P =
      riemannStieltjesSum E f P * riemannStieltjesSum E g P := by
  simp only [riemannStieltjesSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · rw
      [smul_mul_smul_comm,
      (E.isStarProjection_sub (P.strictMono Fin.castSucc_lt_succ).le).isIdempotentElem.eq]
  · intro j _ hjk
    rw [smul_mul_smul_comm]
    have hzero : (E (P.pts j.succ) - E (P.pts j.castSucc)) *
        (E (P.pts k.succ) - E (P.pts k.castSucc)) = 0 := by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hjk' : j.succ ≤ k.castSucc := by
          change j.val + 1 ≤ k.val
          exact Nat.succ_le_of_lt hlt
        exact E.sub_mul_sub_eq_zero (P.strictMono Fin.castSucc_lt_succ).le
          (P.strictMono.monotone hjk') (P.strictMono Fin.castSucc_lt_succ).le
      · have hkj : k.succ ≤ j.castSucc := by
          change k.val + 1 ≤ j.val
          exact Nat.succ_le_of_lt hgt
        have hcomm : Commute (E (P.pts j.succ) - E (P.pts j.castSucc))
            (E (P.pts k.succ) - E (P.pts k.castSucc)) :=
          ((E.commute _ _).sub_right (E.commute _ _)).sub_left
            ((E.commute _ _).sub_right (E.commute _ _))
        rw [hcomm.eq]
        exact E.sub_mul_sub_eq_zero (P.strictMono Fin.castSucc_lt_succ).le
          (P.strictMono.monotone hkj) (P.strictMono Fin.castSucc_lt_succ).le
    rw [hzero, smul_zero]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

lemma inner_riemannStieltjesSum (E : SpectralFamily 𝕜 H m M) (f : ℝ → 𝕜)
    (P : TaggedPartition a b) (x y : H) :
    ⟪riemannStieltjesSum E f P x, y⟫_𝕜 =
      scalarRiemannStieltjesSum (fun lam => ⟪E lam x, y⟫_𝕜) (fun t => starRingEnd 𝕜 (f t)) P := by
  simp only [riemannStieltjesSum, scalarRiemannStieltjesSum, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, sum_inner, ContinuousLinearMap.smul_apply, inner_smul_left,
    ContinuousLinearMap.sub_apply, inner_sub_left]

/-- Inner product with `f(μ_k)` un-conjugated in the second slot:
`⟪y, S_P x⟫ = ∑ f(μ_k) * ⟪y, E(Δ_k) x⟫`. -/
lemma inner_riemannStieltjesSum_right (E : SpectralFamily 𝕜 H m M) (f : ℝ → 𝕜)
    (P : TaggedPartition a b) (x y : H) :
    ⟪y, riemannStieltjesSum E f P x⟫_𝕜 =
      scalarRiemannStieltjesSum (fun lam => ⟪y, E lam x⟫_𝕜) f P := by
  simp only [riemannStieltjesSum, scalarRiemannStieltjesSum, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, inner_sum, ContinuousLinearMap.smul_apply, inner_smul_right,
    ContinuousLinearMap.sub_apply, inner_sub_right]

/-- For real-valued `f : ℝ → ℝ`, `riemannStieltjesSum E (fun t => (f t : 𝕜)) P` is self-adjoint. -/
lemma isSelfAdjoint_riemannStieltjesSum_ofReal (E : SpectralFamily 𝕜 H m M) (f : ℝ → ℝ)
    (P : TaggedPartition a b) :
    IsSelfAdjoint (riemannStieltjesSum E (fun t => (f t : 𝕜)) P) := by
  rw [IsSelfAdjoint, riemannStieltjesSum, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_smul, RCLike.star_def, RCLike.conj_ofReal,
    ((E.isStarProjection _).isSelfAdjoint.sub (E.isStarProjection _).isSelfAdjoint).star_eq]

/-- Refinement telescoping: if every grid point of `P₁` appears in `P`, then `riemannStieltjesSum`
for `P₁` can be written over the fine intervals of `P` by matching each fine interval `j` to the
unique coarse interval `idx j` containing it. -/
lemma riemannStieltjesSum_refinement (E : SpectralFamily 𝕜 H m M) (f : ℝ → 𝕜)
    (P₁ P : TaggedPartition a b)
        (href : ∀ i : Fin (P₁.n + 1), ∃ r : Fin (P.n + 1), P.pts r = P₁.pts i) :
    ∃ idx : Fin P.n → Fin P₁.n,
      (∀ j : Fin P.n,
        P₁.pts (idx j).castSucc ≤ P.pts j.castSucc ∧ P.pts j.succ ≤ P₁.pts (idx j).succ) ∧
      riemannStieltjesSum E f P₁ =
        ∑ j : Fin P.n, f (P₁.tags (idx j)) • (E (P.pts j.succ) - E (P.pts j.castSucc)) := by
  choose r hr using href
  have hr_mono : StrictMono r := by
    intro i₁ i₂ hlt
    exact P.strictMono.lt_iff_lt.mp (by rw [hr i₁, hr i₂]; exact P₁.strictMono hlt)
  have hr0 : r 0 = 0 := P.strictMono.injective (by rw [hr 0, P₁.first_eq, P.first_eq])
  have hrlast : r (Fin.last P₁.n) = Fin.last P.n :=
    P.strictMono.injective (by rw [hr (Fin.last P₁.n), P₁.last_eq, P.last_eq])
  -- Every fine index `j : Fin P.n` lies in a unique `[r i.castSucc, r i.succ)`.
  have hexists_i : ∀ j : Fin P.n, ∃ i : Fin P₁.n,
      (r i.castSucc).val ≤ j.val ∧ j.val < (r i.succ).val := by
    intro j
    have hS : (Finset.univ.filter (fun i : Fin (P₁.n + 1) => (r i).val ≤ j.val)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hr0]; exact Nat.zero_le _⟩⟩
    let i_max := (Finset.univ.filter (fun i : Fin (P₁.n + 1) => (r i).val ≤ j.val)).max' hS
    have hi_le : (r i_max).val ≤ j.val := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
    have hi_lt_n : i_max.val < P₁.n := by
      by_contra hge
      have hge' : P₁.n ≤ i_max.val := not_lt.mp hge
      have hi_lt : i_max.val < P₁.n + 1 := i_max.isLt
      have heq : i_max = Fin.last P₁.n := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [heq, hrlast, Fin.val_last] at hi_le
      have hj_lt : j.val < P.n := j.isLt
      omega
    refine ⟨⟨i_max.val, hi_lt_n⟩, hi_le, ?_⟩
    by_contra hnot
    push Not at hnot
    have hmem : (⟨i_max.val + 1, by omega⟩ : Fin (P₁.n + 1)) ∈
        Finset.univ.filter (fun i : Fin (P₁.n + 1) => (r i).val ≤ j.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    have hle_max := Finset.le_max' _ _ hmem
    have : i_max.val + 1 ≤ i_max.val := hle_max
    omega
  choose idx hidx using hexists_i
  have hidx_unique : ∀ (j : Fin P.n) (i : Fin P₁.n),
      (r i.castSucc).val ≤ j.val ∧ j.val < (r i.succ).val → idx j = i := by
    intro j i hi
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (idx j).succ ≤ i.castSucc := by
        change (idx j).val + 1 ≤ i.val
        exact Nat.succ_le_of_lt hlt
      have h2 : (r (idx j).succ).val ≤ (r i.castSucc).val := hr_mono.monotone h1
      have h3 := (hidx j).2
      omega
    · have h1 : i.succ ≤ (idx j).castSucc := by
        change i.val + 1 ≤ (idx j).val
        exact Nat.succ_le_of_lt hgt
      have h2 : (r i.succ).val ≤ (r (idx j).castSucc).val := hr_mono.monotone h1
      have h3 := (hidx j).1
      omega
  refine ⟨idx, fun j => ?_, ?_⟩
  · constructor
    · rw [← hr (idx j).castSucc]
      exact P.strictMono.monotone (hidx j).1
    · rw [← hr (idx j).succ]
      have hle : j.succ ≤ r (idx j).succ := by
        change j.val + 1 ≤ (r (idx j).succ).val
        exact Nat.succ_le_of_lt (hidx j).2
      exact P.strictMono.monotone hle
  · -- Group the RHS sum by `idx j = i` and telescope each block.
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
      (fun j _ => Finset.mem_univ (idx j))]
    dsimp only [riemannStieltjesSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin P.n => idx j = i),
        f (P₁.tags (idx j)) • (E (P.pts j.succ) - E (P.pts j.castSucc)) =
        f (P₁.tags i) • ∑ j ∈ Finset.univ.filter (fun j : Fin P.n => idx j = i),
          (E (P.pts j.succ) - E (P.pts j.castSucc)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [hcongr]
    congr 1
    -- Telescope `∑_{j : r(i.castSucc) ≤ j < r(i.succ)} (E(P.pts (j+1)) - E(P.pts j))`.
    let a_idx : ℕ := (r i.castSucc).val
    let b_idx : ℕ := (r i.succ).val
    have hab_idx : a_idx ≤ b_idx := (hr_mono Fin.castSucc_lt_succ).le
    have hb_le : b_idx ≤ P.n := Nat.lt_succ_iff.mp (r i.succ).isLt
    have hfilter_eq : Finset.univ.filter (fun j : Fin P.n => idx j = i) =
        (Finset.Ico a_idx b_idx).attach.image
          (fun k => (⟨k.1, lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 hb_le⟩ : Fin P.n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_Ico]
      constructor
      · intro hj
        refine ⟨j.val, ?_, Fin.ext rfl⟩
        dsimp only [a_idx, b_idx]
        rw [← hj]
        exact hidx j
      · rintro ⟨k, hk, hkj⟩
        have hval : j.val = k := congrArg Fin.val hkj |>.symm
        exact hidx_unique j i (hval ▸ hk)
    rw [hfilter_eq, Finset.sum_image (by
      intro x _ y _ hxy
      exact Subtype.ext (congrArg Fin.val hxy))]
    -- Rewrite via `Finset.sum_Ico_sub` on `ℕ → H →L[𝕜] H`.
    let F : ℕ → H →L[𝕜] H := fun k =>
      if hk : k < P.n + 1 then E (P.pts ⟨k, hk⟩) else 0
    have hterm : ∀ k : {x // x ∈ Finset.Ico a_idx b_idx},
        E (P.pts (⟨k.1, lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 hb_le⟩ : Fin P.n).succ) -
          E (P.pts (⟨k.1, lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 hb_le⟩ : Fin P.n).castSucc) =
          F (k.1 + 1) - F k.1 := by
      intro k
      have hk1 : k.1 < P.n := lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 hb_le
      have hk_lt : k.1 < P.n + 1 := Nat.lt_succ_of_lt hk1
      have hk1_lt : k.1 + 1 < P.n + 1 := Nat.succ_lt_succ hk1
      simp only [F, hk_lt, hk1_lt, ↓reduceDIte, Fin.succ_mk, Fin.castSucc_mk]
    simp_rw [hterm]
    rw [Finset.sum_attach (Finset.Ico a_idx b_idx) (fun k => F (k + 1) - F k),
      Finset.sum_Ico_sub F hab_idx]
    have ha_lt : a_idx < P.n + 1 := (r i.castSucc).isLt
    have hb_lt : b_idx < P.n + 1 := (r i.succ).isLt
    simp only [F, ha_lt, hb_lt, ↓reduceDIte]
    have ha_fin : (⟨a_idx, ha_lt⟩ : Fin (P.n + 1)) = r i.castSucc := Fin.ext rfl
    have hb_fin : (⟨b_idx, hb_lt⟩ : Fin (P.n + 1)) = r i.succ := Fin.ext rfl
    rw [ha_fin, hb_fin, hr i.castSucc, hr i.succ]

/-- Cauchy bound for real-valued `f : ℝ → ℝ`: if `|f x - f y| ≤ η` whenever `|x - y| ≤ δ` on
`[m, M + ε]`, and `P₁, P₂` have mesh `≤ δ`, then `‖S_{P₁} - S_{P₂}‖ ≤ 2 * η`. -/
lemma riemannStieltjesSum_cauchy_real (E : SpectralFamily 𝕜 H m M) {ε η δ : ℝ}
    (hε : 0 < ε) (hmM : m ≤ M) (hη : 0 ≤ η)
    {f : ℝ → ℝ}
    (hf_uc : ∀ x ∈ Set.Icc m (M + ε), ∀ y ∈ Set.Icc m (M + ε), |x - y| ≤ δ → |f x - f y| ≤ η)
    (P₁ P₂ : TaggedPartition m (M + ε)) (h₁ : P₁.mesh ≤ δ) (h₂ : P₂.mesh ≤ δ) :
    ‖riemannStieltjesSum E (fun t => (f t : 𝕜)) P₁ -
      riemannStieltjesSum E (fun t => (f t : 𝕜)) P₂‖ ≤ 2 * η := by
  have hlt : m < M + ε := by linarith
  let S : Finset ℝ := Finset.univ.image P₁.pts ∪ Finset.univ.image P₂.pts
  have hm_mem : m ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P₁.first_eq⟩)
  have hM_mem : M + ε ∈ S := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨Fin.last P₁.n, Finset.mem_univ _, P₁.last_eq⟩)
  have hS_sub : ∀ x ∈ S, x ∈ Set.Icc m (M + ε) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact P₁.pts_mem_Icc i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact P₂.pts_mem_Icc i
  let P : TaggedPartition m (M + ε) := TaggedPartition.ofFinset hlt S hm_mem hM_mem hS_sub
  have href_aux : ∀ P₀ : TaggedPartition m (M + ε),
      (∀ i : Fin (P₀.n + 1), ∃ r : Fin (P.n + 1), P.pts r = P₀.pts i) → P₀.mesh ≤ δ →
      ‖riemannStieltjesSum E (fun t => (f t : 𝕜)) P -
        riemannStieltjesSum E (fun t => (f t : 𝕜)) P₀‖ ≤ η := by
    intro P₀ href hmesh
    obtain ⟨idx, hidx_mem, hsum_eq⟩ :=
      riemannStieltjesSum_refinement E (fun t => (f t : 𝕜)) P₀ P href
    let D : H →L[𝕜] H :=
      riemannStieltjesSum E (fun t => (f t : 𝕜)) P -
        riemannStieltjesSum E (fun t => (f t : 𝕜)) P₀
    have hD_sa : IsSelfAdjoint D :=
      (isSelfAdjoint_riemannStieltjesSum_ofReal E f P).sub
        (isSelfAdjoint_riemannStieltjesSum_ofReal E f P₀)
    have hD_eq : D = ∑ j : Fin P.n,
        ((f (P.tags j) - f (P₀.tags (idx j)) : ℝ) : 𝕜) •
          (E (P.pts j.succ) - E (P.pts j.castSucc)) := by
      dsimp only [D]
      rw [hsum_eq, riemannStieltjesSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul, RCLike.ofReal_sub]
    have hdiff_le : ∀ j : Fin P.n, |f (P.tags j) - f (P₀.tags (idx j))| ≤ η := by
      intro j
      refine hf_uc (P.tags j) (P.tag_mem_Icc j) (P₀.tags (idx j)) (P₀.tag_mem_Icc (idx j)) ?_
      have ht1 : P.tags j ∈ Set.Icc (P₀.pts (idx j).castSucc) (P₀.pts (idx j).succ) :=
        ⟨(hidx_mem j).1.trans (P.tag_mem j).1, (P.tag_mem j).2.trans (hidx_mem j).2⟩
      have ht2 := P₀.tag_mem (idx j)
      have hlen : P₀.pts (idx j).succ - P₀.pts (idx j).castSucc ≤ δ :=
        (P₀.sub_le_mesh (idx j)).trans hmesh
      rw [abs_le]
      constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2]
    have h1_sum : ∑ j : Fin P.n, (E (P.pts j.succ) - E (P.pts j.castSucc)) = 1 :=
      sum_proj_diff_eq_one E hε P
    refine norm_le_of_selfAdjoint_bounds hD_sa hη ?_ ?_
    · rw [le_iff_re_inner_le (isSelfAdjoint_ofReal_smul_one η).neg hD_sa]
      intro x
      rw [ContinuousLinearMap.neg_apply, inner_neg_left, map_neg, re_inner_ofReal_smul_one,
        hD_eq, ContinuousLinearMap.coe_sum', Finset.sum_apply, sum_inner, map_sum]
      have h1x : ‖x‖ ^ 2 = ∑ j : Fin P.n,
          RCLike.re ⟪(E (P.pts j.succ) - E (P.pts j.castSucc)) x, x⟫_𝕜 := by
        have := congrArg (fun T : H →L[𝕜] H => RCLike.re ⟪T x, x⟫_𝕜) h1_sum
        simpa only [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq,
          ContinuousLinearMap.coe_sum', Finset.sum_apply, sum_inner, map_sum] using this.symm
      rw [h1x, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [ContinuousLinearMap.smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
      have hnn : 0 ≤ RCLike.re ⟪(E (P.pts j.succ) - E (P.pts j.castSucc)) x, x⟫_𝕜 :=
        (isPositive_of_isStarProjection
          (E.isStarProjection_sub (P.strictMono Fin.castSucc_lt_succ).le)).re_inner_nonneg_left x
      have hlo := (abs_le.mp (hdiff_le j)).1
      nlinarith
    · rw [le_iff_re_inner_le hD_sa (isSelfAdjoint_ofReal_smul_one η)]
      intro x
      rw [re_inner_ofReal_smul_one, hD_eq, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        sum_inner, map_sum]
      have h1x : ‖x‖ ^ 2 = ∑ j : Fin P.n,
          RCLike.re ⟪(E (P.pts j.succ) - E (P.pts j.castSucc)) x, x⟫_𝕜 := by
        have := congrArg (fun T : H →L[𝕜] H => RCLike.re ⟪T x, x⟫_𝕜) h1_sum
        simpa only [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq,
          ContinuousLinearMap.coe_sum', Finset.sum_apply, sum_inner, map_sum] using this.symm
      rw [h1x, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [ContinuousLinearMap.smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
      have hnn : 0 ≤ RCLike.re ⟪(E (P.pts j.succ) - E (P.pts j.castSucc)) x, x⟫_𝕜 :=
        (isPositive_of_isStarProjection
          (E.isStarProjection_sub (P.strictMono Fin.castSucc_lt_succ).le)).re_inner_nonneg_left x
      have hhi := (abs_le.mp (hdiff_le j)).2
      nlinarith
  have href1 : ∀ i : Fin (P₁.n + 1), ∃ r : Fin (P.n + 1), P.pts r = P₁.pts i := by
    intro i
    have hmem : P₁.pts i ∈ (S : Set ℝ) :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [← TaggedPartition.range_ofFinset hlt S hm_mem hM_mem hS_sub] at hmem
    exact hmem
  have href2 : ∀ i : Fin (P₂.n + 1), ∃ r : Fin (P.n + 1), P.pts r = P₂.pts i := by
    intro i
    have hmem : P₂.pts i ∈ (S : Set ℝ) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [← TaggedPartition.range_ofFinset hlt S hm_mem hM_mem hS_sub] at hmem
    exact hmem
  have hb1 := href_aux P₁ href1 h₁
  have hb2 := href_aux P₂ href2 h₂
  have htri : riemannStieltjesSum E (fun t => (f t : 𝕜)) P₁ -
      riemannStieltjesSum E (fun t => (f t : 𝕜)) P₂ =
      -(riemannStieltjesSum E (fun t => (f t : 𝕜)) P -
        riemannStieltjesSum E (fun t => (f t : 𝕜)) P₁) +
      (riemannStieltjesSum E (fun t => (f t : 𝕜)) P -
        riemannStieltjesSum E (fun t => (f t : 𝕜)) P₂) := by abel
  rw [htri]
  calc ‖-(riemannStieltjesSum E (fun t => (f t : 𝕜)) P -
          riemannStieltjesSum E (fun t => (f t : 𝕜)) P₁) +
        (riemannStieltjesSum E (fun t => (f t : 𝕜)) P -
          riemannStieltjesSum E (fun t => (f t : 𝕜)) P₂)‖
      ≤ ‖-(riemannStieltjesSum E (fun t => (f t : 𝕜)) P -
            riemannStieltjesSum E (fun t => (f t : 𝕜)) P₁)‖ +
        ‖riemannStieltjesSum E (fun t => (f t : 𝕜)) P -
          riemannStieltjesSum E (fun t => (f t : 𝕜)) P₂‖ := norm_add_le _ _
    _ = ‖riemannStieltjesSum E (fun t => (f t : 𝕜)) P -
          riemannStieltjesSum E (fun t => (f t : 𝕜)) P₁‖ +
        ‖riemannStieltjesSum E (fun t => (f t : 𝕜)) P -
          riemannStieltjesSum E (fun t => (f t : 𝕜)) P₂‖ := by rw [norm_neg]
    _ ≤ η + η := add_le_add hb1 hb2
    _ = 2 * η := by ring

end SumProperties

end AnalysisBase.FunctionalAnalysis
