/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.RadialWells
import PDEBase.HamiltonJacobi.EffectiveHamiltonianComparison

/-!
# Structural properties of radial well profiles and branches

Helper module for `EffectiveHamiltonianTwoWells` and `EffectiveHamiltonianRadialWells`, carrying
out part (a) of the radial-wells plan (`chapter-periodic.tex`, Section 4.6, lines 1819–1840 and
2044–2073):
1. General radial/periodic lemmas restated from private helpers in `EffectiveHamiltonianComparison`
   and `EffectiveHamiltonianOneWell` (existence of extrema for periodic continuous functions,
   quasiconvexity/quasiconcavity of radial monotone functions, glued monotonicity, coercivity of
   radial and reflected Hamiltonians).
2. Ordering and extremal properties of `IsRadialWellProfile` and `IsRadialWellBranches` (`min_lt`,
   `max_lt`, branch truncation identities, and the predecessor step `φ_{m-1} = max φ (φs (2m-2))`
   for `2 ≤ m`).

No new `def` is introduced.
-/

set_option autoImplicit false

open Set Filter Topology Metric AnalysisBase.Domains

open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### General periodic and radial helpers -/

private lemma periodic_eq_shift_radial {n : ℕ} {f : E n → ℝ} (hper : IsPeriodic f) (x : E n)
    (k : Fin n → ℤ) : f x = f (x - WithLp.toLp 2 (fun i => (k i : ℝ))) := by
  have := hper k (x - WithLp.toLp 2 (fun i => (k i : ℝ)))
  rwa [sub_add_cancel] at this

/-- A continuous `ℤⁿ`-periodic function attains both its global maximum and minimum on `ℝⁿ`.
(Restated from private helper in `EffectiveHamiltonianComparison.lean`.) -/
lemma exists_isMax_isMin_of_periodic_radial {n : ℕ} {v : E n → ℝ} (hv : Continuous v)
    (hper : IsPeriodic v) :
    (∃ y₁, ∀ y, v y ≤ v y₁) ∧ ∃ y₀, ∀ y, v y₀ ≤ v y := by
  have h0 : (0 : E n) ∈ cellCube n := fun i => by simp
  obtain ⟨x₁, -, hx₁⟩ := (isCompact_cellCube n).exists_isMaxOn ⟨0, h0⟩ hv.continuousOn
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_cellCube n).exists_isMinOn ⟨0, h0⟩ hv.continuousOn
  refine ⟨⟨x₁, fun y => ?_⟩, ⟨x₀, fun y => ?_⟩⟩
  · obtain ⟨k, hk⟩ := exists_cellCube_shift y
    rw [periodic_eq_shift_radial hper y k]
    exact isMaxOn_iff.mp hx₁ _ hk
  · obtain ⟨k, hk⟩ := exists_cellCube_shift y
    rw [periodic_eq_shift_radial hper y k]
    exact isMinOn_iff.mp hx₀ _ hk

/-- A radial function `p ↦ f ‖p‖` is continuous when `f` is continuous on `[0, ∞)`.
(Restated from private helper in `EffectiveHamiltonianOneWell.lean`.) -/
lemma continuous_radial_of_continuousOn {n : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) : Continuous (fun p : E n => f ‖p‖) :=
  continuousOn_univ.mp (hf.comp continuous_norm.continuousOn fun _ _ => norm_nonneg _)

/-- `p ↦ f ‖p‖` tends to `+∞` along `cocompact (E n)` when `f → +∞` at `+∞`. -/
lemma tendsto_radial_atTop {n : ℕ} {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun p : E n => f ‖p‖) (cocompact (E n)) atTop :=
  hf.comp tendsto_norm_cocompact_atTop

/-- `p ↦ f ‖p‖` tends to `-∞` along `cocompact (E n)` when `f → -∞` at `+∞`. -/
lemma tendsto_radial_atBot {n : ℕ} {f : ℝ → ℝ} (hf : Tendsto f atTop atBot) :
    Tendsto (fun p : E n => f ‖p‖) (cocompact (E n)) atBot :=
  hf.comp tendsto_norm_cocompact_atTop

/-- A continuous radial function tending to `+∞` minus a continuous periodic potential defines a
periodic coercive Hamiltonian. -/
lemma isPeriodicCoerciveHamiltonian_of_radial {n : ℕ} {f : ℝ → ℝ} {V : E n → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_lim : Tendsto f atTop atTop)
    (hV : Continuous V) (hVp : IsPeriodic V) :
    IsPeriodicCoerciveHamiltonian (fun y q => f ‖q‖ - V y) where
  continuous := ((continuous_radial_of_continuousOn hf_cont).comp continuous_snd).sub
    (hV.comp continuous_fst)
  periodic k y q := by simp only [hVp k y]
  coercive M := by
    obtain ⟨B, hB⟩ := (isBounded_range_of_periodic hV hVp).subset_closedBall (0 : ℝ)
    have hVB : ∀ y, V y ≤ B := fun y =>
      (abs_le.mp (by simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hB ⟨y, rfl⟩)).2
    have hlim : ∀ᶠ q in Bornology.cobounded (E n), M + B ≤ f ‖q‖ := by
      rw [Metric.cobounded_eq_cocompact]
      exact (tendsto_radial_atTop hf_lim).eventually_ge_atTop (M + B)
    obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hlim
    exact ⟨R, fun y q hq => by linarith [hR hq, hVB y]⟩

/-- Scaling down a nonnegative potential `V ↦ σ * V` (`σ ≤ 1`) preserves periodic coercivity.
(Restated from private helper in `EffectiveHamiltonianOneWell.lean`.) -/
lemma isPeriodicCoerciveHamiltonian_scale_sub_radial {n : ℕ} {K V : E n → ℝ}
    (hKV : IsPeriodicCoerciveHamiltonian (fun y q => K q - V y))
    (hV : Continuous V) (hVp : IsPeriodic V) (hVnn : ∀ y, 0 ≤ V y)
    {σ : ℝ} (hσ1 : σ ≤ 1) :
    IsPeriodicCoerciveHamiltonian (fun y q => K q - σ * V y) where
  continuous := by
    have hK_cont : Continuous K := by
      have h0 : Continuous fun q : E n => K q - V 0 :=
        hKV.continuous.comp (continuous_const.prodMk continuous_id)
      have h1 : Continuous fun q : E n => (K q - V 0) + V 0 := h0.add continuous_const
      have heq : (fun q => (K q - V 0) + V 0) = K := funext fun q => sub_add_cancel _ _
      rwa [heq] at h1
    exact (hK_cont.comp continuous_snd).sub (continuous_const.mul (hV.comp continuous_fst))
  periodic k y q := by simp only [hVp k y]
  coercive M := by
    obtain ⟨R, hR⟩ := hKV.coercive M
    exact ⟨R, fun y q hq => by
      linarith [hR y q hq, mul_le_of_le_one_left (hVnn y) hσ1]⟩

/-- Reflecting an anti-coercive Hamiltonian `(y, q) ↦ -K(-q) + V(y)` gives a periodic coercive
Hamiltonian. (Restated from private helper in `EffectiveHamiltonianComparison.lean`.) -/
lemma isPeriodicCoerciveHamiltonian_reflect_anti_radial {n : ℕ} {K V : E n → ℝ}
    (hK_cont : Continuous K) (hK_lim : Tendsto K (cocompact (E n)) atBot)
    (hV_cont : Continuous V) (hV_per : IsPeriodic V) :
    IsPeriodicCoerciveHamiltonian (fun y q => -K (-q) + V y) where
  continuous := ((hK_cont.comp continuous_snd.neg).neg).add (hV_cont.comp continuous_fst)
  periodic k y q := by simp only [hV_per k y]
  coercive M := by
    obtain ⟨B, hB⟩ := (isBounded_range_of_periodic hV_cont hV_per).subset_closedBall (0 : ℝ)
    have hVB : ∀ y, -B ≤ V y := fun y =>
      (abs_le.mp (by simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hB ⟨y, rfl⟩)).1
    have hlim : ∀ᶠ q in Bornology.cobounded (E n), K q ≤ -(M + B) := by
      rw [Metric.cobounded_eq_cocompact]
      exact hK_lim.eventually_le_atBot (-(M + B))
    obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hlim
    exact ⟨R, fun y q hq => by linarith [hR (by simpa using hq : (-q) ∈ {x | R ≤ ‖x‖}), hVB y]⟩

private lemma norm_comb_le_max_radial {n : ℕ} {p q : E n} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ‖a • p + b • q‖ ≤ max ‖p‖ ‖q‖ := by
  calc ‖a • p + b • q‖ ≤ ‖a • p‖ + ‖b • q‖ := norm_add_le _ _
    _ = a * ‖p‖ + b * ‖q‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * max ‖p‖ ‖q‖ + b * max ‖p‖ ‖q‖ := by gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = max ‖p‖ ‖q‖ := by rw [← add_mul, hab, one_mul]

/-- A monotone function on `[0, ∞)` composed with `‖·‖` is quasiconvex on `ℝⁿ`. -/
lemma quasiconvexOn_radial_of_monoOn {n : ℕ} {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0)) :
    QuasiconvexOn ℝ Set.univ (fun q : E n => f ‖q‖) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hn := norm_comb_le_max_radial (p := x) (q := y) ha hb hab
  rcases le_total ‖x‖ ‖y‖ with h | h <;> simp only [max_eq_right, max_eq_left, h] at hn
  exacts [(hf (norm_nonneg _) (norm_nonneg _) hn).trans (le_max_right _ _),
    (hf (norm_nonneg _) (norm_nonneg _) hn).trans (le_max_left _ _)]

/-- An antitone function on `[0, ∞)` composed with `‖·‖` is quasiconcave on `ℝⁿ`. -/
lemma quasiconcaveOn_radial_of_antiOn {n : ℕ} {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0)) :
    QuasiconcaveOn ℝ Set.univ (fun q : E n => f ‖q‖) := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hn := norm_comb_le_max_radial (p := x) (q := y) ha hb hab
  rcases le_total ‖x‖ ‖y‖ with h | h <;> simp only [max_eq_right, max_eq_left, h] at hn
  exacts [(min_le_right _ _).trans (hf (norm_nonneg _) (norm_nonneg _) hn),
    (min_le_left _ _).trans (hf (norm_nonneg _) (norm_nonneg _) hn)]

/-- Subtracting a constant preserves `QuasiconvexOn`. -/
lemma quasiconvexOn_sub_const_radial {n : ℕ} {f : E n → ℝ}
    (hf : QuasiconvexOn ℝ Set.univ f) (c : ℝ) :
    QuasiconvexOn ℝ Set.univ (fun p => f p - c) := by
  intro r a ha b hb s t hs ht hst
  refine ⟨Set.mem_univ _, ?_⟩
  have hm := (hf (r + c)) ⟨trivial, by linarith [ha.2]⟩ ⟨trivial, by linarith [hb.2]⟩ hs ht hst
  linarith [hm.2]

/-- Reflection `q ↦ -K(-q) + a` turns a quasiconcave function into a quasiconvex one. -/
lemma quasiconvexOn_reflect_add_radial {n : ℕ} {K : E n → ℝ}
    (hK_qconc : QuasiconcaveOn ℝ Set.univ K) (a : ℝ) :
    QuasiconvexOn ℝ Set.univ (fun q => -K (-q) + a) := by
  intro r x hx y hy s t hs ht hst
  refine ⟨Set.mem_univ _, ?_⟩
  have hmem := (hK_qconc (a - r)) ⟨trivial, by have := hx.2; dsimp only at this; linarith⟩
    ⟨trivial, by have := hy.2; dsimp only at this; linarith⟩ hs ht hst
  have hneg : -(s • x + t • y) = s • (-x) + t • (-y) := by module
  change -K (-(s • x + t • y)) + a ≤ r
  rw [hneg]
  linarith [hmem.2]

/-- Taking the pointwise maximum of a quasiconvex function with a constant preserves
quasiconvexity. -/
lemma quasiconvexOn_max_const_radial {n : ℕ} {f : E n → ℝ}
    (hf : QuasiconvexOn ℝ Set.univ f) (c : ℝ) :
    QuasiconvexOn ℝ Set.univ (fun p => max (f p) c) := by
  rw [quasiconvexOn_iff_le_max] at hf ⊢
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
  have hfx := hf.2 hx hy ha hb hab
  exact max_le (hfx.trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
    (le_max_of_le_left (le_max_right _ _))

/-- Glue strict monotonicity from `[0, b]` and `[b, ∞)`. -/
lemma strictMonoOn_glue_Icc_Ici {f : ℝ → ℝ} {b : ℝ} (hb0 : 0 ≤ b)
    (h1 : StrictMonoOn f (Icc 0 b)) (h2 : StrictMonoOn f (Ici b)) :
    StrictMonoOn f (Ici 0) := by
  intro x hx y hy hxy
  rcases le_or_gt x b with hx' | hx' <;> rcases le_or_gt y b with hy' | hy'
  · exact h1 ⟨hx, hx'⟩ ⟨hy, hy'⟩ hxy
  · exact (h1.monotoneOn ⟨hx, hx'⟩ ⟨hb0, le_rfl⟩ hx').trans_lt (h2 (mem_Ici.2 le_rfl) hy'.le hy')
  · exfalso; linarith
  · exact h2 hx'.le hy'.le hxy

/-- Glue strict antitonicity from `[0, b]` and `[b, c]`. -/
lemma strictAntiOn_glue_Icc_Icc {f : ℝ → ℝ} {b c : ℝ} (hb0 : 0 ≤ b) (hbc : b ≤ c)
    (h1 : StrictAntiOn f (Icc 0 b)) (h2 : StrictAntiOn f (Icc b c)) :
    StrictAntiOn f (Icc 0 c) := by
  intro x hx y hy hxy
  rcases le_or_gt x b with hx' | hx' <;> rcases le_or_gt y b with hy' | hy'
  · exact h1 ⟨hx.1, hx'⟩ ⟨hy.1, hy'⟩ hxy
  · have hxb := h1.antitoneOn ⟨hx.1, hx'⟩ ⟨hb0, le_rfl⟩ hx'
    have hby := h2 ⟨le_rfl, hbc⟩ ⟨hy'.le, hy.2⟩ hy'
    exact hby.trans_le hxb
  · exfalso; linarith
  · exact h2 ⟨hx'.le, hx.2⟩ ⟨hy'.le, hy.2⟩ hxy

/-- Glue strict antitonicity from `[0, b]` and `[b, ∞)`. -/
lemma strictAntiOn_glue_Icc_Ici {f : ℝ → ℝ} {b : ℝ} (hb0 : 0 ≤ b)
    (h1 : StrictAntiOn f (Icc 0 b)) (h2 : StrictAntiOn f (Ici b)) :
    StrictAntiOn f (Ici 0) := by
  intro x hx y hy hxy
  rcases le_or_gt x b with hx' | hx' <;> rcases le_or_gt y b with hy' | hy'
  · exact h1 ⟨hx, hx'⟩ ⟨hy, hy'⟩ hxy
  · exact (h2 (mem_Ici.2 le_rfl) hy'.le hy').trans_le (h1.antitoneOn ⟨hx, hx'⟩ ⟨hb0, le_rfl⟩ hx')
  · exfalso; linarith
  · exact h2 hx'.le hy'.le hxy

/-- Squeeze a value bounded by constant `⨅` and `⨆` over `E n` to `a`. -/
lemma eq_of_rough_const_radial {n : ℕ} {c₀ a : ℝ}
    (h : (⨅ _ : E n, a) ≤ c₀ ∧ c₀ ≤ ⨆ _ : E n, a) : c₀ = a := by
  rw [ciInf_const, ciSup_const] at h
  exact le_antisymm h.2 h.1

/-- Lipschitz bound on `[0, 1]` implies `ContinuousOn` on `[0, 1]`. -/
lemma continuousOn_Icc_of_lip_radial {f : ℝ → ℝ} {B : ℝ} (hB_nn : 0 ≤ B)
    (hlip : ∀ σ₁ ∈ Icc (0 : ℝ) 1, ∀ σ₂ ∈ Icc (0 : ℝ) 1, |f σ₁ - f σ₂| ≤ B * |σ₁ - σ₂|) :
    ContinuousOn f (Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro σ hσ ε hε
  refine ⟨ε / (B + 1), div_pos hε (by linarith), fun τ hτ hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |f τ - f σ| ≤ B * |τ - σ| := hlip τ hτ σ hσ
    _ < (B + 1) * (ε / (B + 1)) := by
      by_cases h0 : τ - σ = 0
      · rw [h0, abs_zero, mul_zero, mul_div_cancel₀ _ (by linarith)]; exact hε
      · have hpos : 0 < |τ - σ| := abs_pos.mpr h0; nlinarith
    _ = ε := mul_div_cancel₀ _ (by linarith)

/-! ### Ordering and branch identities for `IsRadialWellProfile` and `IsRadialWellBranches` -/

namespace IsRadialWellProfile

/-- `s` is strictly increasing on `{0, …, 2m}`. -/
lemma s_strictMono {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * m) :
    s i < s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj_lt : j < 2 * m := by omega
    have hstep : s j < s (j + 1) := hφ.s_lt j hj_lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hij' | rfl
    · exact (ih hij' (by omega)).trans hstep
    · exact hstep

/-- `s i ≥ 0` for all `i ≤ 2m`. -/
lemma s_nonneg {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) {i : ℕ} (hi : i ≤ 2 * m) : 0 ≤ s i := by
  rcases Nat.eq_zero_or_pos i with rfl | hip
  · simp [hφ.s_zero]
  · rw [← hφ.s_zero]
    exact (hφ.s_strictMono hip hi).le

/-- `s i > 0` for `1 ≤ i ≤ 2m`. -/
lemma s_pos {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) {i : ℕ} (hi0 : 0 < i) (hi : i ≤ 2 * m) :
    0 < s i := by
  rw [← hφ.s_zero]
  exact hφ.s_strictMono hi0 hi

/-- Local minima `φ(s(2i))` strictly decrease with `i`. -/
lemma min_strictAnti {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    φ (s (2 * j)) < φ (s (2 * i)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : φ (s (2 * j + 2)) < φ (s (2 * j)) := hφ.min_lt j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hij' | rfl
    · exact hstep.trans (ih hij' (by omega))
    · exact hstep

/-- Local maxima `φ(s(2i + 1))` strictly increase with `i`. -/
lemma max_strictMono {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) {i j : ℕ} (hij : i < j) (hj : j < m) :
    φ (s (2 * i + 1)) < φ (s (2 * j + 1)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : φ (s (2 * j + 1)) < φ (s (2 * j + 3)) := hφ.max_lt j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hij' | rfl
    · exact (ih hij' (by omega)).trans hstep
    · exact hstep

/-- On `[0, s(2k)]` (`k ≤ m`), `φ` attains its strict minimum at `s(2k)`. -/
lemma le_on_Icc_even {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) {k : ℕ} (hk : k ≤ m) {r : ℝ}
    (hr : r ∈ Icc 0 (s (2 * k))) :
    φ (s (2 * k)) ≤ φ r ∧ (r < s (2 * k) → φ (s (2 * k)) < φ r) := by
  induction k generalizing r with
  | zero =>
    have hs0 : s 0 = 0 := hφ.s_zero
    have hr0 : r = 0 := by linarith [hr.1, hr.2, hs0]
    subst hr0
    simp only [mul_zero, hs0, lt_self_iff_false, false_implies, and_true, le_rfl]
  | succ k ih =>
    have hk_lt : k < m := by omega
    have h2k : s (2 * k) < s (2 * k + 1) := hφ.s_lt (2 * k) (by omega)
    have h2k1 : s (2 * k + 1) < s (2 * k + 2) := hφ.s_lt (2 * k + 1) (by omega)
    have hmin := hφ.min_lt k hk_lt
    rcases lt_or_ge r (s (2 * k)) with hr1 | hr1
    · obtain ⟨hle, hlt⟩ := ih (by omega) ⟨hr.1, hr1.le⟩
      exact ⟨(hmin.le.trans hle), fun _ => hmin.trans (hlt hr1)⟩
    · rcases le_or_gt r (s (2 * k + 1)) with hr2 | hr2
      · have hinc := (hφ.strictMonoOn k hk_lt).monotoneOn ⟨le_rfl, h2k.le⟩ ⟨hr1, hr2⟩ hr1
        exact ⟨hmin.le.trans hinc, fun _ => hmin.trans_le hinc⟩
      · have hdec := hφ.strictAntiOn k hk_lt
        have hr_mem : r ∈ Icc (s (2 * k + 1)) (s (2 * k + 2)) := ⟨hr2.le, hr.2⟩
        have hs_mem : s (2 * k + 2) ∈ Icc (s (2 * k + 1)) (s (2 * k + 2)) := ⟨h2k1.le, le_rfl⟩
        exact ⟨hdec.antitoneOn hr_mem hs_mem hr.2, fun hlt => hdec hr_mem hs_mem hlt⟩

/-- `s(2m)` is the unique global minimizer of `φ` on `[0, ∞)`. -/
lemma le_last {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) {r : ℝ} (hr : 0 ≤ r) :
    φ (s (2 * m)) ≤ φ r ∧ (φ r = φ (s (2 * m)) ↔ r = s (2 * m)) := by
  rcases lt_trichotomy r (s (2 * m)) with hlt | rfl | hgt
  · obtain ⟨hle, hlt'⟩ := hφ.le_on_Icc_even le_rfl ⟨hr, hlt.le⟩
    exact ⟨hle, ⟨fun h => absurd h (hlt' hlt).ne', fun h => absurd h hlt.ne⟩⟩
  · exact ⟨le_rfl, by simp⟩
  · have hlt' := hφ.strictMonoOn_last (mem_Ici.2 le_rfl) hgt.le hgt
    exact ⟨hlt'.le, ⟨fun h => absurd h hlt'.ne', fun h => absurd h hgt.ne'⟩⟩

/-- On `[0, s(2m)]`, `φ` attains its unique global maximum at `s(2m - 1)`. -/
lemma le_prev_max {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) {r : ℝ} (hr : r ∈ Icc 0 (s (2 * m))) :
    φ r ≤ φ (s (2 * m - 1)) ∧ (φ r = φ (s (2 * m - 1)) ↔ r = s (2 * m - 1)) := by
  have hm := hφ.one_le
  have hmem : ∀ i < m, ∀ x ∈ Icc (s (2 * i)) (s (2 * i + 2)),
      φ x ≤ φ (s (2 * i + 1)) ∧ (x ≠ s (2 * i + 1) → φ x < φ (s (2 * i + 1))) := by
    intro i hi x hx
    have hlt1 := hφ.s_lt (2 * i) (by omega)
    have hlt2 := hφ.s_lt (2 * i + 1) (by omega)
    rcases lt_trichotomy x (s (2 * i + 1)) with h | rfl | h
    · have hst := hφ.strictMonoOn i hi ⟨hx.1, h.le⟩ ⟨hlt1.le, le_rfl⟩ h
      exact ⟨hst.le, fun _ => hst⟩
    · exact ⟨le_rfl, fun hne => absurd rfl hne⟩
    · have hst := hφ.strictAntiOn i hi ⟨le_rfl, hlt2.le⟩ ⟨h.le, hx.2⟩ h
      exact ⟨hst.le, fun _ => hst⟩
  have hsplit : ∀ k < m, ∀ x ∈ Icc 0 (s (2 * k + 2)),
      φ x ≤ φ (s (2 * k + 1)) ∧ (x ≠ s (2 * k + 1) → φ x < φ (s (2 * k + 1))) := by
    intro k hk x hx
    induction k generalizing x with
    | zero =>
      have hs0 := hφ.s_zero
      exact hmem 0 hk x ⟨by linarith [hx.1, hs0], hx.2⟩
    | succ k ih =>
      rcases lt_or_ge x (s (2 * k + 2)) with hx' | hx'
      · obtain ⟨hle, _⟩ := ih (by omega) x ⟨hx.1, hx'.le⟩
        have hmax := hφ.max_lt k (by omega)
        exact ⟨hle.trans hmax.le, fun _ => hle.trans_lt hmax⟩
      · exact hmem (k + 1) hk x ⟨hx', hx.2⟩
  have heq_idx : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  have heq_idx2 : 2 * (m - 1) + 2 = 2 * m := by omega
  rw [← heq_idx2] at hr
  obtain ⟨hle, hlt⟩ := hsplit (m - 1) (by omega) r hr
  rw [heq_idx] at hle hlt
  refine ⟨hle, ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  by_contra hne
  exact (hlt hne).ne h

end IsRadialWellProfile

namespace IsRadialWellBranches

/-- For every `r ≥ 0`, `φs (2m) r ≤ φ r`, and `φs (2m) r < φ (s(2m))` for `0 ≤ r < s(2m)`. -/
lemma last_le_phi {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    {r : ℝ} (hr : 0 ≤ r) :
    φs (2 * m) r ≤ φ r ∧ (r < s (2 * m) → φs (2 * m) r < φ (s (2 * m))) := by
  rcases lt_or_ge r (s (2 * m)) with hr' | hr'
  · have hm_lt := hφs.strictMonoOn_even m le_rfl hr (hφ.s_nonneg le_rfl) hr'
    rw [hφs.eqOn_last (mem_Ici.2 le_rfl)] at hm_lt
    exact ⟨hm_lt.le.trans (hφ.le_last hr).1, fun _ => hm_lt⟩
  · rw [hφs.eqOn_last hr']
    exact ⟨le_rfl, fun h => absurd h (not_lt.mpr hr')⟩

/-- `min (φ r) (φs (2m - 1) r) = φ r` on `[0, s(2m)]`. -/
lemma k_eq_phi_on_Icc {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    {r : ℝ} (hr : r ∈ Icc 0 (s (2 * m))) :
    min (φ r) (φs (2 * m - 1) r) = φ r := by
  have hm := hφ.one_le
  have heq_1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  have heq_2 : 2 * (m - 1) + 2 = 2 * m := by omega
  have hs_le : s (2 * m - 1) ≤ s (2 * m) := by
    rw [← heq_1, ← heq_2]
    exact (hφ.s_lt (2 * (m - 1) + 1) (by omega)).le
  have hs_nn : 0 ≤ s (2 * m - 1) := hφ.s_nonneg (by omega)
  have hodd_eq : φs (2 * m - 1) (s (2 * m - 1)) = φ (s (2 * m - 1)) := by
    rw [← heq_1]
    exact hφs.eqOn_odd (m - 1) (by omega) ⟨le_rfl, by rw [heq_1, heq_2]; exact hs_le⟩
  have hle : φ r ≤ φs (2 * m - 1) r := by
    rcases le_or_gt r (s (2 * m - 1)) with hr1 | hr1
    · have ha := (hφs.strictAntiOn_odd (m - 1) (by omega)).antitoneOn hr.1 hs_nn hr1
      rw [heq_1, hodd_eq] at ha
      exact (hφ.le_prev_max hr).1.trans ha
    · have heq : φs (2 * m - 1) r = φ r := by
        rw [← heq_1]
        exact hφs.eqOn_odd (m - 1) (by omega)
          ⟨by rw [heq_1]; exact hr1.le, by rw [heq_2]; exact hr.2⟩
      exact heq.ge
  exact min_eq_left hle

/-- `min (φ r) (φs (2m - 1) r) = φs (2m - 1) r` for `r ≥ s(2m - 1)`. -/
lemma k_eq_odd_on_Ici {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    {r : ℝ} (hr : s (2 * m - 1) ≤ r) :
    min (φ r) (φs (2 * m - 1) r) = φs (2 * m - 1) r := by
  have hm := hφ.one_le
  have heq_1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  have heq_2 : 2 * (m - 1) + 2 = 2 * m := by omega
  have hle : φs (2 * m - 1) r ≤ φ r := by
    rcases le_or_gt r (s (2 * m)) with hr1 | hr1
    · have heq : φs (2 * m - 1) r = φ r := by
        rw [← heq_1]
        exact hφs.eqOn_odd (m - 1) (by omega)
          ⟨by rw [heq_1]; exact hr, by rw [heq_2]; exact hr1⟩
      exact heq.le
    · have h2m_nn := hφ.s_nonneg (i := 2 * m) le_rfl
      have ha := (hφs.strictAntiOn_odd (m - 1) (by omega)).antitoneOn h2m_nn
        (h2m_nn.trans hr1.le) hr1.le
      have hs12 : s (2 * m - 1) ≤ s (2 * m) := by
        rw [← heq_1, ← heq_2]
        exact (hφ.s_lt (2 * (m - 1) + 1) (by omega)).le
      have hodd_2m : φs (2 * m - 1) (s (2 * m)) = φ (s (2 * m)) := by
        rw [← heq_1]
        exact hφs.eqOn_odd (m - 1) (by omega)
          ⟨by rw [heq_1]; exact hs12, by rw [heq_2]⟩
      rw [heq_1, hodd_2m] at ha
      exact ha.trans (hφ.strictMonoOn_last (mem_Ici.2 le_rfl) hr1.le hr1).le
  exact min_eq_right hle

/-- Decomposition `φ r = max (φs (2m) r) (min (φ r) (φs (2m - 1) r))` for all `r ≥ 0`. -/
lemma phi_eq_max_last_k {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    {r : ℝ} (hr : 0 ≤ r) :
    φ r = max (φs (2 * m) r) (min (φ r) (φs (2 * m - 1) r)) := by
  rcases le_or_gt r (s (2 * m)) with hr1 | hr1
  · rw [k_eq_phi_on_Icc hφ hφs ⟨hr, hr1⟩, max_eq_right (hφs.last_le_phi hφ hr).1]
  · have heq := hφs.eqOn_last hr1.le
    have hk_le : min (φ r) (φs (2 * m - 1) r) ≤ φs (2 * m) r :=
      (min_le_left _ _).trans heq.ge
    exact heq.symm.trans (max_eq_left hk_le).symm

/-- For `r ∈ [0, s(2m - 1)]`, `max (φ r) (φs (2m - 2) r) = φ r`. -/
lemma hm1_eq_phi_on_Icc {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    {r : ℝ} (hr : r ∈ Icc 0 (s (2 * m - 1))) :
    max (φ r) (φs (2 * m - 2) r) = φ r := by
  have hm := hφ.one_le
  have heq_idx : 2 * (m - 1) = 2 * m - 2 := by omega
  have heq_idx1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  have hle : φs (2 * m - 2) r ≤ φ r := by
    rcases le_or_gt r (s (2 * m - 2)) with hr1 | hr1
    · have hmono := (hφs.strictMonoOn_even (m - 1) (by omega)).monotoneOn hr.1
        (hφ.s_nonneg (i := 2 * (m - 1)) (by omega)) (by rw [heq_idx]; exact hr1)
      have heq_end : φs (2 * (m - 1)) (s (2 * (m - 1))) = φ (s (2 * (m - 1))) := by
        have hlt := hφ.s_lt (2 * (m - 1)) (by omega)
        exact hφs.eqOn_even (m - 1) (by omega) ⟨le_rfl, hlt.le⟩
      rw [heq_end] at hmono
      have hmin := (hφ.le_on_Icc_even (k := m - 1) (by omega)
        ⟨hr.1, by rw [heq_idx]; exact hr1⟩).1
      rw [← heq_idx]
      exact hmono.trans hmin
    · have ha : s (2 * (m - 1)) ≤ r := by rw [heq_idx]; exact hr1.le
      have hb : r ≤ s (2 * (m - 1) + 1) := by rw [heq_idx1]; exact hr.2
      have hev := hφs.eqOn_even (m - 1) (by omega) ⟨ha, hb⟩
      rw [heq_idx] at hev
      exact hev.le
  exact max_eq_left hle

/-- For `r ≥ s(2m - 2)`, `max (φ r) (φs (2m - 2) r) = φs (2m - 2) r`. -/
lemma hm1_eq_even_on_Ici {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    {r : ℝ} (hr : s (2 * m - 2) ≤ r) :
    max (φ r) (φs (2 * m - 2) r) = φs (2 * m - 2) r := by
  have hm := hφ.one_le
  have heq_idx : 2 * (m - 1) = 2 * m - 2 := by omega
  have heq_idx1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  have heq_idx2 : 2 * (m - 1) + 2 = 2 * m := by omega
  have hle : φ r ≤ φs (2 * m - 2) r := by
    rcases le_or_gt r (s (2 * m - 1)) with hr1 | hr1
    · have ha : s (2 * (m - 1)) ≤ r := by rw [heq_idx]; exact hr
      have hb : r ≤ s (2 * (m - 1) + 1) := by rw [heq_idx1]; exact hr1
      have hev := hφs.eqOn_even (m - 1) (by omega) ⟨ha, hb⟩
      rw [heq_idx] at hev
      exact hev.ge
    · rcases le_or_gt r (s (2 * m)) with hr2 | hr2
      · have hs_nn : 0 ≤ s (2 * m - 1) := hφ.s_nonneg (by omega)
        have hlt1 : s (2 * (m - 1) + 1) ≤ s (2 * (m - 1) + 2) :=
          (hφ.s_lt (2 * (m - 1) + 1) (by omega)).le
        have h1' : s (2 * (m - 1) + 1) ≤ r := by rw [heq_idx1]; exact hr1.le
        have h2' : r ≤ s (2 * (m - 1) + 2) := by rw [heq_idx2]; exact hr2
        have hanti := (hφ.strictAntiOn (m - 1) (by omega)).antitoneOn ⟨le_rfl, hlt1⟩ ⟨h1', h2'⟩ h1'
        have hmono := (hφs.strictMonoOn_even (m - 1) (by omega)).monotoneOn hs_nn
          (hs_nn.trans hr1.le) hr1.le
        have hlt0 : s (2 * (m - 1)) ≤ s (2 * (m - 1) + 1) :=
          (hφ.s_lt (2 * (m - 1)) (by omega)).le
        have heq_end : φs (2 * (m - 1)) (s (2 * m - 1)) = φ (s (2 * m - 1)) := by
          rw [← heq_idx1]
          exact hφs.eqOn_even (m - 1) (by omega) ⟨hlt0, le_rfl⟩
        rw [heq_end] at hmono
        rw [heq_idx] at hmono
        rw [heq_idx1] at hanti
        exact hanti.trans hmono
      · rw [← hφs.eqOn_last hr2.le]
        have hev := hφs.even_le (m - 1) (by omega) r ((hφ.s_nonneg le_rfl).trans hr2.le)
        rw [heq_idx2, heq_idx] at hev
        exact hev
  exact max_eq_right hle

/-- `min (φ r) (φs (2m - 1) r) = min (max (φ r) (φs (2m - 2) r)) (φs (2m - 1) r)` on
`[0, ∞)`. -/
lemma k_eq_min_hm1_odd {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    {r : ℝ} (hr : 0 ≤ r) :
    min (φ r) (φs (2 * m - 1) r) =
      min (max (φ r) (φs (2 * m - 2) r)) (φs (2 * m - 1) r) := by
  rcases le_or_gt r (s (2 * m - 1)) with hr1 | hr1
  · rw [hm1_eq_phi_on_Icc hφ hφs ⟨hr, hr1⟩]
  · rw [k_eq_odd_on_Ici hφ hφs hr1.le, min_eq_right]
    exact (k_eq_odd_on_Ici hφ hφs hr1.le ▸ min_le_left _ _).trans (le_max_left _ _)

/-- For `2 ≤ m` and `r ≥ 0`, `k_{m-2}(r) ≤ k_{m-1}(r)`. -/
lemma k_pred_le_k {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    (hm2 : 2 ≤ m) (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    {r : ℝ} (hr : 0 ≤ r) :
    min (max (φ r) (φs (2 * m - 2) r)) (φs (2 * m - 3) r) ≤
      min (φ r) (φs (2 * m - 1) r) := by
  have hodd : φs (2 * m - 3) r ≤ φs (2 * m - 1) r := by
    have h1 : 2 * (m - 2) + 1 = 2 * m - 3 := by omega
    have h2 : 2 * (m - 2) + 3 = 2 * m - 1 := by omega
    have hev := hφs.odd_le (m - 2) (by omega) r hr
    rw [h1, h2] at hev
    exact hev
  rcases le_or_gt r (s (2 * m - 1)) with hr1 | hr1
  · rw [hm1_eq_phi_on_Icc hφ hφs ⟨hr, hr1⟩]
    exact min_le_min le_rfl hodd
  · rw [k_eq_odd_on_Ici hφ hφs hr1.le]
    exact (min_le_right _ _).trans hodd

/-- For `2 ≤ m`, `φ_{m-1} := max φ (φs (2m - 2))` is a radial well profile with `m - 1` wells. -/
lemma isRadialWellProfile_pred {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    (hm2 : 2 ≤ m) (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs) :
    IsRadialWellProfile (m - 1) s (fun r => max (φ r) (φs (2 * m - 2) r)) where
  one_le := by omega
  s_zero := hφ.s_zero
  s_lt i hi := hφ.s_lt i (by omega)
  continuousOn := by
    have h0 : 2 * (m - 1) = 2 * m - 2 := by omega
    exact hφ.continuousOn.sup (by rw [← h0]; exact hφs.continuousOn_even (m - 1) (by omega))
  strictMonoOn i hi := by
    have hsub : Icc (s (2 * i)) (s (2 * i + 1)) ⊆ Icc 0 (s (2 * m - 1)) := fun x hx =>
      ⟨(hφ.s_nonneg (by omega)).trans hx.1,
        hx.2.trans (hφ.s_strictMono (by omega) (by omega)).le⟩
    exact (hφ.strictMonoOn i (by omega)).congr fun x hx =>
      (hm1_eq_phi_on_Icc hφ hφs (hsub hx)).symm
  strictMonoOn_last := by
    have heq_idx : 2 * (m - 1) = 2 * m - 2 := by omega
    have hcongr : EqOn (fun r => max (φ r) (φs (2 * m - 2) r)) (φs (2 * m - 2))
        (Ici (s (2 * (m - 1)))) := fun x hx =>
      hm1_eq_even_on_Ici hφ hφs (by rw [← heq_idx]; exact hx)
    have hsm : StrictMonoOn (φs (2 * m - 2)) (Ici (s (2 * (m - 1)))) := by
      rw [← heq_idx]
      exact (hφs.strictMonoOn_even (m - 1) (by omega)).mono
        (Ici_subset_Ici.2 (hφ.s_nonneg (i := 2 * (m - 1)) (by omega)))
    exact hsm.congr fun x hx => (hcongr hx).symm
  strictAntiOn i hi := by
    have hsub : Icc (s (2 * i + 1)) (s (2 * i + 2)) ⊆ Icc 0 (s (2 * m - 1)) := fun x hx =>
      ⟨(hφ.s_nonneg (by omega)).trans hx.1,
        hx.2.trans (hφ.s_strictMono (by omega) (by omega)).le⟩
    exact (hφ.strictAntiOn i (by omega)).congr fun x hx =>
      (hm1_eq_phi_on_Icc hφ hφs (hsub hx)).symm
  min_lt i hi := by
    have h1 : s (2 * i + 2) ∈ Icc 0 (s (2 * m - 1)) :=
      ⟨hφ.s_nonneg (by omega), (hφ.s_strictMono (by omega) (by omega)).le⟩
    have h2 : s (2 * i) ∈ Icc 0 (s (2 * m - 1)) :=
      ⟨hφ.s_nonneg (by omega), (hφ.s_strictMono (by omega) (by omega)).le⟩
    rw [hm1_eq_phi_on_Icc hφ hφs h1, hm1_eq_phi_on_Icc hφ hφs h2]
    exact hφ.min_lt i (by omega)
  max_lt i hi := by
    have h1 : s (2 * i + 1) ∈ Icc 0 (s (2 * m - 1)) :=
      ⟨hφ.s_nonneg (by omega), (hφ.s_strictMono (by omega) (by omega)).le⟩
    have h2 : s (2 * i + 3) ∈ Icc 0 (s (2 * m - 1)) :=
      ⟨hφ.s_nonneg (by omega), (hφ.s_strictMono (by omega) (by omega)).le⟩
    rw [hm1_eq_phi_on_Icc hφ hφs h1, hm1_eq_phi_on_Icc hφ hφs h2]
    exact hφ.max_lt i (by omega)
  tendsto_atTop := tendsto_atTop_mono (fun r => le_max_left _ _) hφ.tendsto_atTop

/-- For `2 ≤ m`, `φs 0, …, φs (2m - 2)` are monotone branches of `φ_{m-1} = max φ (φs (2m - 2))`. -/
lemma isRadialWellBranches_pred {m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    (hm2 : 2 ≤ m) (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs) :
    IsRadialWellBranches (m - 1) s (fun r => max (φ r) (φs (2 * m - 2) r)) φs where
  continuousOn_even i hi := hφs.continuousOn_even i (by omega)
  strictMonoOn_even i hi := hφs.strictMonoOn_even i (by omega)
  eqOn_even i hi x hx := by
    have hsub : x ∈ Icc 0 (s (2 * m - 1)) :=
      ⟨(hφ.s_nonneg (by omega)).trans hx.1,
        hx.2.trans (hφ.s_strictMono (by omega) (by omega)).le⟩
    dsimp only
    rw [hm1_eq_phi_on_Icc hφ hφs hsub]
    exact hφs.eqOn_even i (by omega) hx
  eqOn_last x hx := by
    have heq : 2 * (m - 1) = 2 * m - 2 := by omega
    dsimp only
    rw [heq]
    exact (hm1_eq_even_on_Ici hφ hφs (by rw [← heq]; exact hx)).symm
  tendsto_even i hi := hφs.tendsto_even i (by omega)
  even_le i hi := hφs.even_le i (by omega)
  continuousOn_odd i hi := hφs.continuousOn_odd i (by omega)
  strictAntiOn_odd i hi := hφs.strictAntiOn_odd i (by omega)
  eqOn_odd i hi x hx := by
    have hsub : x ∈ Icc 0 (s (2 * m - 1)) :=
      ⟨(hφ.s_nonneg (by omega)).trans hx.1,
        hx.2.trans (hφ.s_strictMono (by omega) (by omega)).le⟩
    dsimp only
    rw [hm1_eq_phi_on_Icc hφ hφs hsub]
    exact hφs.eqOn_odd i (by omega) hx
  tendsto_odd i hi := hφs.tendsto_odd i (by omega)
  odd_le i hi := hφs.odd_le i (by omega)

end IsRadialWellBranches

end PDEBase.HamiltonJacobi

end
