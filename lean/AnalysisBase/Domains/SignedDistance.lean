/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The oriented distance to the boundary of a set, and its concavity for convex sets

For a set `Ω` in a real normed space `E`, `signedDist Ω x` is `dist(x, ∂Ω)` for `x ∈ Ω` and
`-dist(x, ∂Ω)` for `x ∉ Ω`, with `∂Ω = frontier Ω` and `dist(x, ∅) = 0` as in Mathlib's
`Metric.infDist`.  This is the oriented distance `d` of Gomes–Ricciardi (lines 664–671), and agrees
with the `signedDist` of the draft `MainTheoremsSmooth.lean`.

Everything is stated in a real normed space; no inner product and no finite dimension is used.

* `signedDist_lipschitz`: `signedDist Ω` is `1`-Lipschitz, for every `Ω`.
* `signedDist_pos_iff`, `signedDist_eq_zero_iff`, `signedDist_neg_iff`: sign characterisation for
  open `Ω` with nonempty frontier.
* `signedDist_of_mem`, `ball_signedDist_subset`, `signedDist_of_notMem`: formulas in terms of the
  distance to `Ωᶜ` and to `Ω`.
* `signedDist_concaveOn`: for `Ω` convex, open, nonempty and different from the whole space,
  `signedDist Ω` is concave on `E`.  The proof writes `signedDist Ω` as the infimum of the affine
  functions `x ↦ c - f x` over the half-spaces `{f ≤ c} ⊇ Ω` with `‖f‖ = 1`, using the Hahn–Banach
  separation theorems.
* `dilation_mem`, `signedDist_dilation_ge`: dilating `closure Ω` towards an interior point.
-/

namespace AnalysisBase.Domains

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The oriented distance to the boundary of `Ω`: `dist(x, ∂Ω)` inside `Ω` and `-dist(x, ∂Ω)`
outside. -/
noncomputable def signedDist (Ω : Set E) (x : E) : ℝ :=
  open Classical in
  if x ∈ Ω then Metric.infDist x (frontier Ω) else -Metric.infDist x (frontier Ω)

section Basic

variable {Ω : Set E} {x : E}

omit [NormedSpace ℝ E] in
theorem signedDist_of_mem_frontier_form (h : x ∈ Ω) :
    signedDist Ω x = infDist x (frontier Ω) := by
  simp [signedDist, h]

omit [NormedSpace ℝ E] in
theorem signedDist_of_notMem_frontier_form (h : x ∉ Ω) :
    signedDist Ω x = -infDist x (frontier Ω) := by
  simp [signedDist, h]

/-- A segment from a point of `Ω` to a point outside `Ω` meets the frontier of `Ω`, and the
meeting point splits the segment metrically. -/
theorem exists_frontier_mem_segment {a b : E} (ha : a ∈ Ω) (hb : b ∉ Ω) :
    ∃ p ∈ frontier Ω, dist a p + dist p b = dist a b := by
  by_contra hcon
  push Not at hcon
  have hseg : IsPreconnected (segment ℝ a b) := (convex_segment a b).isPreconnected
  have hdisj : ∀ p ∈ segment ℝ a b, p ∉ frontier Ω := fun p hp hf =>
    hcon p hf (dist_add_dist_of_mem_segment hp)
  have key := hseg (interior Ω) (closure Ω)ᶜ isOpen_interior isClosed_closure.isOpen_compl
    (fun p hp => by
      by_cases hc : p ∈ closure Ω
      · left
        by_contra hi
        exact hdisj p hp ⟨hc, hi⟩
      · right
        exact hc)
    ⟨a, left_mem_segment ℝ a b, by
      by_contra hi
      exact hdisj a (left_mem_segment ℝ a b) ⟨subset_closure ha, hi⟩⟩
    ⟨b, right_mem_segment ℝ a b, by
      intro hc
      have hc' : b ∈ closure Ω := by simpa using hc
      exact hdisj b (right_mem_segment ℝ a b) ⟨hc', fun hi => hb (interior_subset hi)⟩⟩
  obtain ⟨p, -, hp1, hp2⟩ := key
  exact hp2 (interior_subset.trans subset_closure hp1)

/-- The frontier of a nonempty proper subset of a real normed space is nonempty. -/
theorem frontier_nonempty_of_ne_univ (hne : Ω.Nonempty) (hu : Ω ≠ univ) :
    (frontier Ω).Nonempty := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem Ω).1 hu
  obtain ⟨p, hp, -⟩ := exists_frontier_mem_segment ha hb
  exact ⟨p, hp⟩

/-- `signedDist Ω` is `1`-Lipschitz, for every `Ω`. -/
theorem signedDist_lipschitz (Ω : Set E) : LipschitzWith 1 (signedDist Ω) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω
  · rw [signedDist_of_mem_frontier_form hx, signedDist_of_mem_frontier_form hy]
    exact infDist_le_infDist_add_dist
  · obtain ⟨p, hp, hsum⟩ := exists_frontier_mem_segment hx hy
    rw [signedDist_of_mem_frontier_form hx, signedDist_of_notMem_frontier_form hy]
    have h1 : infDist x (frontier Ω) ≤ dist x p := infDist_le_dist_of_mem hp
    have h2 : infDist y (frontier Ω) ≤ dist y p := infDist_le_dist_of_mem hp
    rw [dist_comm y p] at h2
    linarith
  · rw [signedDist_of_notMem_frontier_form hx, signedDist_of_mem_frontier_form hy]
    have := infDist_nonneg (x := x) (s := frontier Ω)
    have := infDist_nonneg (x := y) (s := frontier Ω)
    have := dist_nonneg (x := x) (y := y)
    linarith
  · rw [signedDist_of_notMem_frontier_form hx, signedDist_of_notMem_frontier_form hy,
      dist_comm x y]
    have := infDist_le_infDist_add_dist (x := y) (y := x) (s := frontier Ω)
    linarith

end Basic

section Open

variable {Ω : Set E} {x : E}

omit [NormedSpace ℝ E] in
/-- For open `Ω` with nonempty frontier, `signedDist Ω x > 0` exactly on `Ω`. -/
theorem signedDist_pos_iff (hΩ : IsOpen Ω) (hF : (frontier Ω).Nonempty) :
    0 < signedDist Ω x ↔ x ∈ Ω := by
  by_cases hx : x ∈ Ω
  · rw [signedDist_of_mem_frontier_form hx]
    have : x ∉ frontier Ω := by rw [hΩ.frontier_eq]; exact fun h => h.2 hx
    simp only [hx, iff_true]
    exact isClosed_frontier.notMem_iff_infDist_pos hF |>.1 this
  · rw [signedDist_of_notMem_frontier_form hx]
    simp only [hx, iff_false, not_lt, Left.neg_nonpos_iff]
    exact infDist_nonneg

omit [NormedSpace ℝ E] in
/-- For open `Ω` with nonempty frontier, `signedDist Ω x = 0` exactly on `frontier Ω`. -/
theorem signedDist_eq_zero_iff (hΩ : IsOpen Ω) (hF : (frontier Ω).Nonempty) :
    signedDist Ω x = 0 ↔ x ∈ frontier Ω := by
  by_cases hx : x ∈ Ω
  · have hxF : x ∉ frontier Ω := by rw [hΩ.frontier_eq]; exact fun h => h.2 hx
    have := (signedDist_pos_iff hΩ hF (x := x)).2 hx
    simp only [hxF, iff_false]
    exact this.ne'
  · rw [signedDist_of_notMem_frontier_form hx, neg_eq_zero]
    exact (isClosed_frontier.mem_iff_infDist_zero hF).symm

omit [NormedSpace ℝ E] in
/-- For open `Ω` with nonempty frontier, `signedDist Ω x < 0` exactly outside `closure Ω`. -/
theorem signedDist_neg_iff (hΩ : IsOpen Ω) (hF : (frontier Ω).Nonempty) :
    signedDist Ω x < 0 ↔ x ∉ closure Ω := by
  by_cases hx : x ∈ Ω
  · have := (signedDist_pos_iff hΩ hF (x := x)).2 hx
    simp only [subset_closure hx, not_true_eq_false, iff_false, not_lt]
    exact this.le
  · rw [signedDist_of_notMem_frontier_form hx, neg_lt_zero,
      ← isClosed_frontier.notMem_iff_infDist_pos hF, hΩ.frontier_eq]
    constructor
    · intro h hc
      exact h ⟨hc, fun h' => hx (by simpa [hΩ.interior_eq] using h')⟩
    · intro h hc
      exact h hc.1

/-- For `x ∈ Ω`, `Ω` open with nonempty frontier: `signedDist Ω x = infDist x Ωᶜ`. -/
theorem signedDist_of_mem (hΩ : IsOpen Ω) (hF : (frontier Ω).Nonempty) (hx : x ∈ Ω) :
    signedDist Ω x = infDist x Ωᶜ := by
  rw [signedDist_of_mem_frontier_form hx]
  refine le_antisymm ?_ ?_
  · rw [le_infDist (by obtain ⟨p, hp⟩ := hF; exact ⟨p, by
      rw [hΩ.frontier_eq] at hp; exact hp.2⟩)]
    intro b hb
    obtain ⟨p, hp, hsum⟩ := exists_frontier_mem_segment hx hb
    have := infDist_le_dist_of_mem (x := x) hp
    linarith [dist_nonneg (x := p) (y := b)]
  · refine infDist_le_infDist_of_subset ?_ hF
    rw [hΩ.frontier_eq]
    exact fun p hp => hp.2

/-- For `x ∈ Ω`, the ball of radius `signedDist Ω x` about `x` lies in `Ω`. -/
theorem ball_signedDist_subset (hΩ : IsOpen Ω) (hF : (frontier Ω).Nonempty) (hx : x ∈ Ω) :
    ball x (signedDist Ω x) ⊆ Ω := by
  intro y hy
  by_contra hyΩ
  rw [signedDist_of_mem hΩ hF hx] at hy
  have := infDist_le_dist_of_mem (x := x) (show y ∈ Ωᶜ from hyΩ)
  rw [mem_ball, dist_comm] at hy
  linarith

/-- For `x ∉ Ω` and `Ω` nonempty: `signedDist Ω x = -infDist x Ω = -infDist x (closure Ω)`. -/
theorem signedDist_of_notMem (hne : Ω.Nonempty) (hx : x ∉ Ω) :
    signedDist Ω x = -infDist x Ω := by
  rw [signedDist_of_notMem_frontier_form hx, neg_inj]
  refine le_antisymm ?_ ?_
  · rw [le_infDist hne]
    intro a ha
    obtain ⟨p, hp, hsum⟩ := exists_frontier_mem_segment ha hx
    have := infDist_le_dist_of_mem (x := x) hp
    rw [dist_comm x p] at this
    rw [dist_comm x a]
    linarith [dist_nonneg (x := a) (y := p)]
  · rw [← infDist_closure (s := Ω)]
    refine infDist_le_infDist_of_subset ?_ ?_
    · exact frontier_subset_closure
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨p, hp, -⟩ := exists_frontier_mem_segment ha hx
      exact ⟨p, hp⟩

/-- Closure form of `signedDist_of_notMem`. -/
theorem signedDist_of_notMem_closure (hne : Ω.Nonempty) (hx : x ∉ Ω) :
    signedDist Ω x = -infDist x (closure Ω) := by
  rw [signedDist_of_notMem hne hx, infDist_closure]

end Open

section Concave

variable {Ω : Set E}

/-- For a unit-norm functional and `r < 1`, some vector of norm `< 1` has `r < f v`. -/
theorem exists_lt_apply_of_norm_eq_one (f : StrongDual ℝ E) (hf : ‖f‖ = 1) {r : ℝ} (hr : r < 1) :
    ∃ v : E, ‖v‖ < 1 ∧ r < f v := by
  obtain ⟨v, hv, hlt⟩ := f.exists_lt_apply_of_lt_opNorm (show r < ‖f‖ by rwa [hf])
  rcases le_total 0 (f v) with h | h
  · exact ⟨v, hv, by rwa [Real.norm_eq_abs, abs_of_nonneg h] at hlt⟩
  · refine ⟨-v, by simpa using hv, ?_⟩
    rw [map_neg]
    rwa [Real.norm_eq_abs, abs_of_nonpos h] at hlt

/-- A nonzero functional is a positive multiple of a unit-norm one. -/
theorem exists_unit_functional (f0 : StrongDual ℝ E) (h : f0 ≠ 0) :
    ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ ∃ k : ℝ, 0 < k ∧ ∀ x, f0 x = k * f x := by
  have hk : 0 < ‖f0‖ := norm_pos_iff.2 h
  refine ⟨‖f0‖⁻¹ • f0, ?_, ‖f0‖, hk, fun x => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk.ne']
  · simp only [smul_apply, smul_eq_mul]
    field_simp

/-- A unit-norm functional is `1`-Lipschitz. -/
theorem apply_sub_le_dist (f : StrongDual ℝ E) (hf : ‖f‖ = 1) (x a : E) :
    f x - f a ≤ dist x a := by
  have h := f.le_opNorm (x - a)
  rw [hf, one_mul, ← dist_eq_norm] at h
  rw [← map_sub]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)

/-- **Upper bound by half-spaces.** If `‖f‖ = 1` and `f ≤ c` on the open set `Ω` (nonempty, with
nonempty frontier), then `signedDist Ω x ≤ c - f x`. -/
theorem signedDist_le_of_halfspace (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hF : (frontier Ω).Nonempty) {f : StrongDual ℝ E} {c : ℝ} (hf : ‖f‖ = 1)
    (hc : ∀ a ∈ Ω, f a ≤ c) (x : E) : signedDist Ω x ≤ c - f x := by
  by_cases hx : x ∈ Ω
  · rw [signedDist_of_mem hΩ hF hx]
    set r := infDist x Ωᶜ with hr_def
    by_contra hlt
    push Not at hlt
    have hr : 0 < r := lt_of_le_of_lt (sub_nonneg.2 (hc x hx)) hlt
    obtain ⟨v, hv, hfv⟩ := exists_lt_apply_of_norm_eq_one f hf
      (r := (c - f x) / r) ((div_lt_one hr).2 hlt)
    have hmem : x + r • v ∈ Ω := by
      refine ball_signedDist_subset hΩ hF hx ?_
      rw [signedDist_of_mem hΩ hF hx, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
    have h1 := hc _ hmem
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 := (div_lt_iff₀ hr).1 hfv
    nlinarith
  · rw [signedDist_of_notMem hne hx]
    have : f x - c ≤ infDist x Ω := by
      rw [le_infDist hne]
      intro a ha
      have h1 := apply_sub_le_dist f hf x a
      have h2 := hc a ha
      linarith
    linarith

/-- Separation of a point from an open convex set by a unit-norm functional. -/
theorem exists_unit_separating_point (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {p : E} (hp : p ∉ Ω) : ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ ∀ a ∈ Ω, f a ≤ f p := by
  obtain ⟨f0, hf0⟩ := geometric_hahn_banach_open_point hconv hΩ hp
  obtain ⟨a, ha⟩ := hne
  have hne0 : f0 ≠ 0 := by
    intro h
    have := hf0 a ha
    simp [h] at this
  obtain ⟨f, hf1, k, hk, hrel⟩ := exists_unit_functional f0 hne0
  refine ⟨f, hf1, fun b hb => ?_⟩
  have := hf0 b hb
  rw [hrel b, hrel p] at this
  exact (lt_of_mul_lt_mul_left this hk.le).le

/-- **Lower bound by half-spaces.** For `Ω` convex, open, nonempty and proper, the infimum of
`c - f x` over unit half-spaces `{f ≤ c} ⊇ Ω` is attained up to any `ε > 0`. -/
theorem exists_halfspace_near (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hu : Ω ≠ univ) (z : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : StrongDual ℝ E) (c : ℝ), ‖f‖ = 1 ∧ (∀ a ∈ Ω, f a ≤ c) ∧
      c - f z ≤ signedDist Ω z + ε := by
  have hF := frontier_nonempty_of_ne_univ hne hu
  by_cases hz : z ∈ Ω
  · rw [signedDist_of_mem hΩ hF hz]
    have hcne : Ωᶜ.Nonempty := by
      obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem Ω).1 hu
      exact ⟨b, hb⟩
    obtain ⟨p, hp, hdp⟩ := (infDist_lt_iff hcne).1
      (show infDist z Ωᶜ < infDist z Ωᶜ + ε by linarith)
    obtain ⟨f, hf1, hf⟩ := exists_unit_separating_point hconv hΩ hne (show p ∉ Ω from hp)
    refine ⟨f, f p, hf1, hf, ?_⟩
    have h1 := apply_sub_le_dist f hf1 p z
    rw [dist_comm] at h1
    linarith
  · by_cases hρ : infDist z Ω ≤ ε
    · obtain ⟨f, hf1, hf⟩ := exists_unit_separating_point hconv hΩ hne hz
      refine ⟨f, f z, hf1, hf, ?_⟩
      rw [signedDist_of_notMem hne hz]
      linarith
    · push Not at hρ
      set ρ := infDist z Ω with hρ_def
      have hρpos : 0 < ρ := hε.trans hρ
      have hdisj : Disjoint Ω (ball z ρ) := by
        rw [Set.disjoint_left]
        intro a ha hb
        have := infDist_le_dist_of_mem (x := z) ha
        rw [mem_ball, dist_comm] at hb
        linarith
      obtain ⟨f0, u, hΩu, hbu⟩ := geometric_hahn_banach_open_open hconv hΩ
        (convex_ball z ρ) isOpen_ball hdisj
      obtain ⟨a, ha⟩ := id hne
      have hne0 : f0 ≠ 0 := by
        intro h
        have h1 := hΩu a ha
        have h2 := hbu z (mem_ball_self hρpos)
        simp [h] at h1 h2
        linarith
      obtain ⟨f, hf1, k, hk, hrel⟩ := exists_unit_functional f0 hne0
      refine ⟨f, u / k, hf1, fun b hb => ?_, ?_⟩
      · have := hΩu b hb
        rw [hrel b] at this
        rw [le_div_iff₀ hk]
        linarith
      · rw [signedDist_of_notMem hne hz]
        obtain ⟨v, hv, hfv⟩ := exists_lt_apply_of_norm_eq_one f hf1
          (r := 1 - ε / ρ) (by have : 0 < ε / ρ := div_pos hε hρpos; linarith)
        have hmem : z - ρ • v ∈ ball z ρ := by
          rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos hρpos]
          nlinarith
        have h1 := hbu _ hmem
        rw [hrel, map_sub, map_smul, smul_eq_mul] at h1
        have h2 : ρ * (1 - ε / ρ) < ρ * f v := mul_lt_mul_of_pos_left hfv hρpos
        have h3 : ρ * (1 - ε / ρ) = ρ - ε := by field_simp
        have h4 : u / k < f z - ρ * f v := by
          rw [div_lt_iff₀ hk]
          linarith
        linarith

/-- **Main theorem.** For a convex, open, nonempty `Ω ≠ univ` in a real normed space, the signed
distance to the boundary is concave on the whole space. -/
theorem signedDist_concaveOn (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hu : Ω ≠ univ) : ConcaveOn ℝ univ (signedDist Ω) := by
  have hF := frontier_nonempty_of_ne_univ hne hu
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, c, hf1, hc, hz⟩ := exists_halfspace_near hconv hΩ hne hu (a • x + b • y) hε
  have hx := signedDist_le_of_halfspace hΩ hne hF hf1 hc x
  have hy := signedDist_le_of_halfspace hΩ hne hF hf1 hc y
  simp only [smul_eq_mul]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hz
  have h1 : a * signedDist Ω x ≤ a * (c - f x) := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * signedDist Ω y ≤ b * (c - f y) := mul_le_mul_of_nonneg_left hy hb
  have h3 : a * (c - f x) + b * (c - f y) = c - (a * f x + b * f y) := by
    have : c = (a + b) * c := by rw [hab, one_mul]
    nlinarith
  linarith

end Concave

section Dilation

variable {Ω : Set E}

/-- **Dilation inclusion.** For `Ω` convex and open, `x₀ ∈ Ω` and `0 ≤ t < 1`, the dilation of
`closure Ω` about `x₀` by the factor `t` lies in `Ω`. -/
theorem dilation_mem (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (fun x => x₀ + t • (x - x₀)) '' closure Ω ⊆ Ω := by
  rintro _ ⟨x, hx, rfl⟩
  have h := hconv.combo_interior_closure_mem_interior (x := x₀) (y := x) (a := 1 - t) (b := t)
    (by rwa [hΩ.interior_eq]) hx (by linarith) ht0 (by ring)
  rw [hΩ.interior_eq] at h
  convert h using 1
  simp only [smul_sub, sub_smul, one_smul]
  abel

/-- **Quantitative dilation.** If `ball x₀ ρ ⊆ Ω` for `Ω` convex, open and proper, and
`x ∈ closure Ω`, then the dilate `x₀ + t (x - x₀)` is at signed distance `≥ (1 - t) ρ`. -/
theorem signedDist_dilation_ge (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω) (hu : Ω ≠ univ) {x₀ : E}
    {ρ : ℝ} (hx₀ : x₀ ∈ Ω) (hball : ball x₀ ρ ⊆ Ω) {x : E} (hx : x ∈ closure Ω) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) * ρ ≤ signedDist Ω (x₀ + t • (x - x₀)) := by
  have hne : Ω.Nonempty := ⟨x₀, hx₀⟩
  have hF := frontier_nonempty_of_ne_univ hne hu
  have hw : x₀ + t • (x - x₀) ∈ Ω := dilation_mem hconv hΩ hx₀ ht0 ht1 ⟨x, hx, rfl⟩
  rw [signedDist_of_mem hΩ hF hw]
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem Ω).1 hu
  rw [le_infDist ⟨b, hb⟩]
  intro y hy
  by_contra hlt
  push Not at hlt
  apply hy
  set w := x₀ + t • (x - x₀) with hw_def
  have hpos : 0 < 1 - t := by linarith
  set q := x₀ + (1 - t)⁻¹ • (y - w) with hq
  have hqmem : q ∈ Ω := by
    refine hball ?_
    rw [mem_ball, hq, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hpos, ← dist_eq_norm, dist_comm]
    rw [inv_mul_lt_iff₀ hpos]
    exact hlt
  have h := hconv.combo_interior_closure_mem_interior (x := q) (y := x) (a := 1 - t) (b := t)
    (by rwa [hΩ.interior_eq]) hx hpos ht0 (by ring)
  rw [hΩ.interior_eq] at h
  convert h using 1
  rw [hq, hw_def]
  have : (1 - t) • (1 - t)⁻¹ • (y - (x₀ + t • (x - x₀))) = y - (x₀ + t • (x - x₀)) := by
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [smul_add, this]
  simp only [smul_sub, sub_smul, one_smul]
  abel

end Dilation
end AnalysisBase.Domains
