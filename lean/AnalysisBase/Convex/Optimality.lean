/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Conjugate

/-!
# Optimality conditions and the subdifferential sum rule

Fenchel equality relates a zero primal–dual gap to supporting functionals. Weak duality then
certifies optimality. Under the continuity qualification, separation supplies a dual partner
and the subdifferential sum and composition rule.
-/

open Filter Topology Set

namespace AnalysisBase.Convex

private theorem opt_weak_duality {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F) :
    -conjugate f (-(q.comp A)) - conjugate g q ≤ f x + g (A x) := by
  by_cases hfx : f x = ⊤
  · simp [hfx, EReal.top_add_of_ne_bot (hg.1 (A x))]
  by_cases hgx : g (A x) = ⊤
  · simp [hgx, EReal.add_top_of_ne_bot (hf.1 x)]
  by_cases hfp : conjugate f (-(q.comp A)) = ⊤
  · simp [hfp]
  by_cases hgp : conjugate g q = ⊤
  · simp [hgp]
  have h₁ := fenchel_young f hf x (-(q.comp A))
  have h₂ := fenchel_young g hg (A x) q
  lift f x to ℝ using ⟨hfx, hf.1 x⟩ with a ha
  lift g (A x) to ℝ using ⟨hgx, hg.1 (A x)⟩ with b hb
  lift conjugate f (-(q.comp A)) to ℝ using
    ⟨hfp, conjugate_ne_bot f hf _⟩ with c hc
  lift conjugate g q to ℝ using ⟨hgp, conjugate_ne_bot g hg _⟩ with d hd
  simp only [neg_apply, ContinuousLinearMap.comp_apply,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h₁ h₂
  rw [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith


/-- The two Fenchel gaps vanish exactly at a pair of supporting functionals. -/
theorem zero_gap_iff_subgradients {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
    (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
    (hfp : conjugate f (-(q.comp A)) < ⊤) (hgp : conjugate g q < ⊤) :
    (f x + g (A x) + conjugate f (-(q.comp A)) + conjugate g q = 0) ↔
      (-(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x)) := by
  rw [fenchel_equality f hf x, fenchel_equality g hg (A x)]
  have h₁ := fenchel_young f hf x (-(q.comp A))
  have h₂ := fenchel_young g hg (A x) q
  lift f x to ℝ using ⟨ne_of_lt hfx, hf.1 x⟩ with a ha
  lift g (A x) to ℝ using ⟨ne_of_lt hgx, hg.1 (A x)⟩ with b hb
  lift conjugate f (-(q.comp A)) to ℝ using
    ⟨ne_of_lt hfp, conjugate_ne_bot f hf _⟩ with c hc
  lift conjugate g q to ℝ using
    ⟨ne_of_lt hgp, conjugate_ne_bot g hg _⟩ with d hd
  simp only [neg_apply, ContinuousLinearMap.comp_apply,
    ← EReal.coe_add, EReal.coe_le_coe_iff, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff] at h₁ h₂ ⊢
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h, h'⟩
    linarith

private theorem opt_conjugate_lt_top_of_subgradient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (hf : IsProper f) (x : E) (p : StrongDual ℝ E)
    (hp : p ∈ subdifferential f x) : conjugate f p < ⊤ := by
  have h := (fenchel_equality f hf x p).mp hp
  have hn : f x + conjugate f p ≠ ⊤ := by rw [h]; exact EReal.coe_ne_top _
  exact lt_top_iff_ne_top.mpr
    ((EReal.add_ne_top_iff_ne_top₂ (hf.1 x) (conjugate_ne_bot f hf p)).mp hn).2

private theorem opt_values_eq_of_subgradients {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
    (hfx : -(q.comp A) ∈ subdifferential f x) (hgx : q ∈ subdifferential g (A x)) :
    f x + g (A x) = -conjugate f (-(q.comp A)) - conjugate g q := by
  have hfp := opt_conjugate_lt_top_of_subgradient f hf x _ hfx
  have hgp := opt_conjugate_lt_top_of_subgradient g hg (A x) q hgx
  have h := (zero_gap_iff_subgradients f g hf hg A x q
    (lt_top_iff_ne_top.mpr hfx.2.1) (lt_top_iff_ne_top.mpr hgx.2.1) hfp hgp).mpr
      ⟨hfx, hgx⟩
  lift f x to ℝ using ⟨hfx.2.1, hfx.1⟩ with a ha
  lift g (A x) to ℝ using ⟨hgx.2.1, hgx.1⟩ with b hb
  lift conjugate f (-(q.comp A)) to ℝ using
    ⟨ne_of_lt hfp, conjugate_ne_bot f hf _⟩ with c hc
  lift conjugate g q to ℝ using
    ⟨ne_of_lt hgp, conjugate_ne_bot g hg _⟩ with d hd
  simp only [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub,
    ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h ⊢
  linarith

/-- Supporting functionals certify primal and dual optimality and equality of the values. -/
theorem subgradients_certify_optima {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
    (hfx : -(q.comp A) ∈ subdifferential f x) (hgx : q ∈ subdifferential g (A x)) :
    (∀ z, f x + g (A x) ≤ f z + g (A z)) ∧
      (∀ q', -conjugate f (-(q'.comp A)) - conjugate g q' ≤
        -conjugate f (-(q.comp A)) - conjugate g q) ∧
      (⨅ z, f z + g (A z)) =
        (⨆ q', -conjugate f (-(q'.comp A)) - conjugate g q') := by
  have heq := opt_values_eq_of_subgradients f g hf hg A x q hfx hgx
  have hmin : ∀ z, f x + g (A x) ≤ f z + g (A z) := by
    intro z
    rw [heq]
    exact opt_weak_duality f g hf hg A z q
  have hmax : ∀ q', -conjugate f (-(q'.comp A)) - conjugate g q' ≤
      -conjugate f (-(q.comp A)) - conjugate g q :=
    fun q' => (opt_weak_duality f g hf hg A x q').trans_eq heq
  refine ⟨hmin, hmax, ?_⟩
  calc
    (⨅ z, f z + g (A z)) = f x + g (A x) :=
      le_antisymm (iInf_le _ x) (le_iInf hmin)
    _ = -conjugate f (-(q.comp A)) - conjugate g q := heq
    _ = ⨆ q', -conjugate f (-(q'.comp A)) - conjugate g q' :=
      le_antisymm (le_iSup (fun q' : StrongDual ℝ F =>
        -conjugate f (-(q'.comp A)) - conjugate g q') q) (iSup_le hmax)

/-- With equal optimal values, every finite primal optimum and dual optimum satisfy the
subgradient conditions. -/
theorem optima_satisfy_subgradients_of_strong_duality {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
    (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
    (hmin : ∀ z, f x + g (A x) ≤ f z + g (A z))
    (hmax : ∀ q', -conjugate f (-(q'.comp A)) - conjugate g q' ≤
      -conjugate f (-(q.comp A)) - conjugate g q)
    (hstrong : (⨅ z, f z + g (A z)) =
      ⨆ q', -conjugate f (-(q'.comp A)) - conjugate g q') :
    -(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x) := by
  have heq : f x + g (A x) = -conjugate f (-(q.comp A)) - conjugate g q := by
    calc
      f x + g (A x) = ⨅ z, f z + g (A z) :=
        le_antisymm (le_iInf hmin) (iInf_le _ x)
      _ = ⨆ q', -conjugate f (-(q'.comp A)) - conjugate g q' := hstrong
      _ = -conjugate f (-(q.comp A)) - conjugate g q :=
        le_antisymm (iSup_le hmax) (le_iSup (fun q' : StrongDual ℝ F =>
          -conjugate f (-(q'.comp A)) - conjugate g q') q)
  have hn : -conjugate f (-(q.comp A)) - conjugate g q ≠ ⊥ := by
    rw [← heq]
    exact EReal.add_ne_bot_iff.mpr ⟨hf.1 x, hg.1 (A x)⟩
  have hfp : conjugate f (-(q.comp A)) < ⊤ := by
    rw [sub_eq_add_neg, EReal.add_ne_bot_iff, EReal.neg_eq_bot_iff.ne,
      EReal.neg_eq_bot_iff.ne] at hn
    exact lt_top_iff_ne_top.mpr hn.1
  have hgp : conjugate g q < ⊤ := by
    rw [sub_eq_add_neg, EReal.add_ne_bot_iff, EReal.neg_eq_bot_iff.ne,
      EReal.neg_eq_bot_iff.ne] at hn
    exact lt_top_iff_ne_top.mpr hn.2
  apply (zero_gap_iff_subgradients f g hf hg A x q hfx hgx hfp hgp).mp
  lift f x to ℝ using ⟨ne_of_lt hfx, hf.1 x⟩ with a ha
  lift g (A x) to ℝ using ⟨ne_of_lt hgx, hg.1 (A x)⟩ with b hb
  lift conjugate f (-(q.comp A)) to ℝ using
    ⟨ne_of_lt hfp, conjugate_ne_bot f hf _⟩ with c hc
  lift conjugate g q to ℝ using
    ⟨ne_of_lt hgp, conjugate_ne_bot g hg _⟩ with d hd
  simp only [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub,
    ← EReal.coe_zero, EReal.coe_eq_coe_iff] at heq ⊢
  linarith

/-- Separation of the perturbation epigraph decomposes a supporting functional. The continuity
qualification gives this epigraph nonempty interior and a positive vertical separator. -/
private theorem supporting_decomposition {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {z | f z < ⊤} (fun z => (f z).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (A : E →L[ℝ] F)
    (hCQ : ∃ z, f z < ⊤ ∧ g (A z) < ⊤ ∧ ContinuousAt g (A z))
    (x : E) (hfx : f x < ⊤) (hgx : g (A x) < ⊤) (p : StrongDual ℝ E)
    (hmin : ∀ z, f z < ⊤ → g (A z) < ⊤ →
      (f x).toReal + (g (A x)).toReal + p (z - x) ≤
        (f z).toReal + (g (A z)).toReal) :
    ∃ q : StrongDual ℝ F,
      p - q.comp A ∈ subdifferential f x ∧ q ∈ subdifferential g (A x) := by
  let m : ℝ := (f x).toReal + (g (A x)).toReal
  let C : Set (F × ℝ) := {v | ∃ z, f z < ⊤ ∧ g (A z + v.1) < ⊤ ∧
    (f z).toReal + (g (A z + v.1)).toReal - p (z - x) ≤ m + v.2}
  have hC : Convex ℝ C := by
    rintro v ⟨z, hz, hgz, hv⟩ w ⟨u, hu, hgu, hw⟩ a b ha hb hab
    have heq : A (a • z + b • u) + (a • v + b • w).1 =
        a • (A z + v.1) + b • (A u + w.1) := by
      simp only [map_add, map_smul, Prod.fst_add, smul_add]
      abel
    refine ⟨a • z + b • u, hfc.1 hz hu ha hb hab, ?_, ?_⟩
    · rw [heq]
      exact hgc.1 hgz hgu ha hb hab
    · have hfineq := hfc.2 hz hu ha hb hab
      have hgineq := hgc.2 hgz hgu ha hb hab
      rw [heq]
      have hp : p (a • z + b • u - x) = a * p (z - x) + b * p (u - x) := by
        simp only [map_sub, map_add, map_smul, smul_eq_mul]
        linear_combination (p x) * hab
      rw [hp]
      simp only [smul_eq_mul] at hfineq hgineq
      change _ ≤ m + (a * v.2 + b * w.2)
      have hm : a * m + b * m = m := by nlinarith [congrArg (fun t => t * m) hab]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hv), mul_nonneg hb (sub_nonneg.mpr hw)]
  obtain ⟨z₀, hf₀, hg₀, hcont⟩ := hCQ
  let M : ℝ := (f z₀).toReal + (g (A z₀)).toReal - p (z₀ - x) - m + 1
  have hM : 0 < M := by
    have h := hmin z₀ hf₀ hg₀
    dsimp [M, m]
    linarith
  have hint : ((0 : F), M) ∈ interior C := by
    rw [mem_interior_iff_mem_nhds]
    have hbound : g (A z₀) < ((g (A z₀)).toReal + (1 / 2 : ℝ) : ℝ) := by
      rw [← EReal.coe_toReal hg₀.ne (hg.1 (A z₀)), EReal.coe_lt_coe_iff]
      norm_num
    have hgnear : {y : F | g (A z₀ + y) <
        ((g (A z₀)).toReal + (1 / 2 : ℝ) : ℝ)} ∈ 𝓝 (0 : F) := by
      have hc : ContinuousAt (fun y : F => g (A z₀ + y)) 0 :=
        (by simpa using hcont : ContinuousAt g (A z₀ + 0)).comp
          (by fun_prop : ContinuousAt (fun y : F => A z₀ + y) 0)
      exact hc.eventually (eventually_lt_nhds (by simpa using hbound))
    have htnear : Set.Ioi (M - 1 / 2) ∈ 𝓝 M := Ioi_mem_nhds (by linarith)
    refine Filter.mem_of_superset (prod_mem_nhds hgnear htnear) ?_
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    have hgy : g (A z₀ + y) < ⊤ := hy.trans (EReal.coe_lt_top _)
    refine ⟨z₀, hf₀, hgy, ?_⟩
    have hyreal : (g (A z₀ + y)).toReal ≤ (g (A z₀)).toReal + 1 / 2 := by
      exact EReal.toReal_le_toReal hy.le (hg.1 _) (EReal.coe_ne_top _)
    change M - 1 / 2 < t at ht
    dsimp [M] at ht
    change (f z₀).toReal + (g (A z₀ + y)).toReal - p (z₀ - x) ≤ m + t
    linarith
  have hnot : (0 : F × ℝ) ∉ interior C := by
    intro h
    rw [mem_interior_iff_mem_nhds] at h
    have hpull : {t : ℝ | ((0 : F), t) ∈ C} ∈ 𝓝 (0 : ℝ) :=
      (continuous_const.prodMk continuous_id).continuousAt h
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpull
    have hin : -ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_neg, abs_of_pos hε]
      norm_num
      linarith
    obtain ⟨z, hz, hgz, hh⟩ := hball hin
    simp only [add_zero] at hgz hh
    have hm := hmin z hz hgz
    dsimp [m] at hh
    linarith
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hC.interior isOpen_interior hnot
  have hLnonneg : ∀ v ∈ C, 0 ≤ L v := by
    intro v hv
    apply closure_minimal (s := interior C) (t := {v | 0 ≤ L v}) ?_
      (isClosed_le continuous_const L.continuous)
    · simpa [hC.closure_interior_eq_closure_of_nonempty_interior ⟨_, hint⟩] using
        (subset_closure hv : v ∈ closure C)
    · intro w hw
      simpa using (hL w hw).le
  let ψ : StrongDual ℝ F := L.comp (ContinuousLinearMap.inl ℝ F ℝ)
  let α : ℝ := L (0, 1)
  have hdecomp : ∀ y t, L (y, t) = ψ y + α * t := by
    intro y t
    have heq : ((y, t) : F × ℝ) = (y, 0) + t • (0, 1) := by ext <;> simp
    rw [heq, map_add, map_smul, smul_eq_mul]
    change ψ y + t * α = ψ y + α * t
    ring
  have hα : 0 < α := by
    have hh := hL _ hint
    rw [map_zero, hdecomp, map_zero, zero_add] at hh
    exact (mul_pos_iff.mp hh).resolve_right (fun h => (not_lt_of_ge hM.le) h.2) |>.1
  let q : StrongDual ℝ F := (-α⁻¹) • ψ
  have hsupport : ∀ z y, f z < ⊤ → g y < ⊤ →
      m + p (z - x) + q (y - A z) ≤ (f z).toReal + (g y).toReal := by
    intro z y hz hy
    have hh := hLnonneg (y - A z,
      (f z).toReal + (g y).toReal - p (z - x) - m) (by
      have he : A z + (y - A z) = y := by abel
      refine ⟨z, hz, ?_, ?_⟩
      · simpa only [he] using hy
      · simp only [he]
        linarith)
    rw [hdecomp] at hh
    have hi := mul_le_mul_of_nonneg_left hh (inv_pos.mpr hα).le
    simp only [mul_zero] at hi
    have hc : α⁻¹ * (ψ (y - A z) + α *
        ((f z).toReal + (g y).toReal - p (z - x) - m)) =
        α⁻¹ * ψ (y - A z) + ((f z).toReal + (g y).toReal - p (z - x) - m) := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    rw [hc] at hi
    simp only [q, smul_apply, smul_eq_mul]
    linarith
  refine ⟨q, ⟨hf.1 x, hfx.ne, ?_⟩, ⟨hg.1 (A x), hgx.ne, ?_⟩⟩
  · intro z
    by_cases hz : f z = ⊤
    · simp [hz]
    have hs := hsupport z (A x) (lt_top_iff_ne_top.mpr hz) hgx
    rw [← EReal.coe_toReal hfx.ne (hf.1 x), ← EReal.coe_toReal hz (hf.1 z),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    simp only [map_sub] at hs ⊢
    dsimp [m] at hs
    linarith
  · intro y
    by_cases hy : g y = ⊤
    · simp [hy]
    have hs := hsupport x y hfx (lt_top_iff_ne_top.mpr hy)
    rw [← EReal.coe_toReal hgx.ne (hg.1 (A x)), ← EReal.coe_toReal hy (hg.1 y),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [sub_self, map_zero, add_zero] at hs
    dsimp [m] at hs
    linarith
/-- A finite primal minimizer has a dual supporting partner under the continuity qualification. -/
theorem primal_minimizer_has_dual_partner {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (x : E) (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
    (hmin : ∀ z, f x + g (A x) ≤ f z + g (A z)) :
    ∃ q : StrongDual ℝ F,
      -(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x) := by
  obtain ⟨q, hqf, hqg⟩ := supporting_decomposition f g hf hg hfc hgc A hCQ x hfx hgx 0 (by
    intro z hz hgz
    have hh := hmin z
    rw [← EReal.coe_toReal hfx.ne (hf.1 x), ← EReal.coe_toReal hgx.ne (hg.1 (A x)),
      ← EReal.coe_toReal hz.ne (hf.1 z), ← EReal.coe_toReal hgz.ne (hg.1 (A z)),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
    simpa using hh)
  exact ⟨q, by simpa using hqf, hqg⟩

/-- Under the continuity qualification, subgradients of a sum with a linear composition are
exactly sums of the corresponding subgradients. -/
theorem sum_comp_subdifferential {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (x : E) (hfx : f x < ⊤) (hgx : g (A x) < ⊤) :
    subdifferential (fun z => f z + g (A z)) x =
      {p | ∃ u ∈ subdifferential f x, ∃ q ∈ subdifferential g (A x), p = u + q.comp A} := by
  ext p
  constructor
  · intro hp
    have hb : ∀ z, f z < ⊤ → g (A z) < ⊤ →
        (f x).toReal + (g (A x)).toReal + p (z - x) ≤
          (f z).toReal + (g (A z)).toReal := by
      intro z hfz hgz
      have h := hp.2.2 z
      dsimp only at h
      rw [← EReal.coe_toReal hfx.ne (hf.1 x),
        ← EReal.coe_toReal hgx.ne (hg.1 (A x)),
        ← EReal.coe_toReal hfz.ne (hf.1 z),
        ← EReal.coe_toReal hgz.ne (hg.1 (A z))] at h
      exact_mod_cast h
    obtain ⟨q, hqf, hqg⟩ := supporting_decomposition f g hf hg hfc hgc A hCQ x hfx hgx p hb
    exact ⟨p - q.comp A, hqf, q, hqg, (sub_add_cancel p (q.comp A)).symm⟩
  · rintro ⟨u, hu, q, hq, rfl⟩
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨hf.1 x, hg.1 (A x)⟩,
      EReal.add_ne_top hfx.ne hgx.ne, ?_⟩
    intro z
    have h := add_le_add (hu.2.2 z) (hq.2.2 (A z))
    have hpval : (u + q.comp A) (z - x) = u (z - x) + q (A z - A x) := by
      simp only [add_apply, ContinuousLinearMap.comp_apply, map_sub]
      ring
    dsimp only
    rw [hpval, EReal.coe_add]
    convert h using 1
    ac_rfl

end AnalysisBase.Convex
