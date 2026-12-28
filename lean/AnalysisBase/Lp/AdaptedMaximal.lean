/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# A maximal function for one-sided cylinders of independent sizes

On `ℝ × ℝᵈ` fix two positive antitone sequences `ξₙ` (spatial radii) and `τₙ` (time lengths) and
the half-open cylinders `C_{ξₙ,τₙ}(t,x) = [t, t+τₙ) × closedBall x ξₙ`. Their eccentricity `τₙ/ξₙ`
is unbounded, so no Vitali or Besicovitch family of Mathlib applies. The *adapted maximal function*
is `M[f](z) = supₙ ⨍_{C_n(z)} f`.

* `AnalysisBase.Lp.AdaptedMaximal.halfCylinder`, `adaptedMax`: the cylinders and the maximal
  function with values in `ℝ≥0∞`.
* `adaptedMax_weak_type`: the weak type `(1,1)` estimate `δ · |{M f > δ}| ≤ 3^(d+1) ∫ f`
  (Gomes–Üçer, Lemma `lem:HL-max-analogue-weak-1-1`, `main.tex` 1250–1280).

The paper selects a disjoint subfamily by a greedy procedure, one size index after another. Here
that procedure is Mathlib's `Vitali.exists_disjoint_subfamily_covering_enlargement` with the size
function `(1/2)^n` and the enlargement factor `3/2`: two cylinders `a, b` with
`size a ≤ (3/2) size b` have indices `n_a ≥ n_b`, which gives `ξ_{n_a} ≤ ξ_{n_b}` and
`τ_{n_a} ≤ τ_{n_b}`, hence `a ⊆ (s - τ, s + 2τ) × closedBall y (3ξ)` as in the paper. The result
is on the whole space (Euclidean); the periodic cylinder is treated by lifting.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace AnalysisBase.Lp.AdaptedMaximal

noncomputable section

variable {d : ℕ}

/-- The one-sided cylinder `[t, t + τ) × closedBall x ξ` with corner `z = (t, x)`. -/
def halfCylinder (τ ξ : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Ico z.1 (z.1 + τ) ×ˢ closedBall z.2 ξ

/-- The adapted maximal function: the supremum over `n` of the averages of `f` over
`C_{ξₙ,τₙ}(z)`, with values in `ℝ≥0∞` (the paper's "extended real valued"). -/
def adaptedMax (ξ τ : ℕ → ℝ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ n, (∫⁻ w in halfCylinder (τ n) (ξ n) z, f w) / volume (halfCylinder (τ n) (ξ n) z)

theorem measurableSet_halfCylinder (τ ξ : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (halfCylinder τ ξ z) :=
  measurableSet_Ico.prod isClosed_closedBall.measurableSet

theorem mem_halfCylinder_self {τ ξ : ℝ} (hτ : 0 < τ) (hξ : 0 ≤ ξ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : z ∈ halfCylinder τ ξ z :=
  ⟨⟨le_rfl, by linarith⟩, mem_closedBall_self hξ⟩

/-- The volume of a half cylinder is `τ ξᵈ |B₁|`. -/
theorem volume_halfCylinder {τ ξ : ℝ} (hξ : 0 ≤ ξ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    volume (halfCylinder τ ξ z) =
      ENNReal.ofReal τ *
        (ENNReal.ofReal (ξ ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  unfold halfCylinder
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    Measure.addHaar_closedBall _ _ hξ, finrank_euclideanSpace_fin]
  simp

theorem volume_halfCylinder_pos {τ ξ : ℝ} (hτ : 0 < τ) (hξ : 0 < ξ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : 0 < volume (halfCylinder τ ξ z) := by
  rw [volume_halfCylinder hξ.le]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 hτ).ne' ?_
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (pow_pos hξ d)).ne'
    (measure_ball_pos _ _ one_pos).ne').ne'

theorem volume_halfCylinder_lt_top {τ ξ : ℝ} (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    volume (halfCylinder τ ξ z) < ∞ := by
  unfold halfCylinder
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by simp) measure_closedBall_lt_top

/-- The dilated cylinder `(s - τ, s + 2τ) × closedBall y (3ξ)`, with `3^(d+1)` times the volume of
the original one. -/
theorem volume_dilated {τ ξ : ℝ} (hξ : 0 ≤ ξ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    volume (Ioo (s - τ) (s + 2 * τ) ×ˢ closedBall y (3 * ξ)) =
      3 ^ (d + 1) * volume (halfCylinder τ ξ (s, y)) := by
  rw [volume_halfCylinder hξ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
  have h1 : ENNReal.ofReal (s + 2 * τ - (s - τ)) = 3 * ENNReal.ofReal τ := by
    rw [show s + 2 * τ - (s - τ) = 3 * τ by ring, ENNReal.ofReal_mul (by norm_num)]
    simp
  have h2 : ENNReal.ofReal ((3 * ξ) ^ d) = 3 ^ d * ENNReal.ofReal (ξ ^ d) := by
    rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
    simp
  rw [h1, h2]
  ring

/-- If two cylinders of indices `m ≤ n` meet, the smaller is inside the dilated larger. -/
theorem halfCylinder_subset_dilated {τ₁ ξ₁ τ₂ ξ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (hξ : ξ₁ ≤ ξ₂)
    {a b : ℝ × EuclideanSpace ℝ (Fin d)}
    (hab : (halfCylinder τ₁ ξ₁ a ∩ halfCylinder τ₂ ξ₂ b).Nonempty) :
    halfCylinder τ₁ ξ₁ a ⊆ Ioo (b.1 - τ₂) (b.1 + 2 * τ₂) ×ˢ closedBall b.2 (3 * ξ₂) := by
  obtain ⟨p, ⟨⟨hp1, hp2⟩, hp3⟩, ⟨⟨hq1, hq2⟩, hq3⟩⟩ := hab
  intro w ⟨⟨hw1, hw2⟩, hw3⟩
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [mem_closedBall] at hp3 hq3 hw3 ⊢
  have h1 := dist_triangle w.2 a.2 b.2
  have h2 := dist_triangle a.2 p.2 b.2
  rw [dist_comm a.2 p.2] at h2
  linarith

/-- **Weak type `(1,1)` of the adapted maximal function** (Gomes–Üçer, Lemma
`lem:HL-max-analogue-weak-1-1`): for decreasing positive sequences `ξₙ`, `τₙ`,
`δ · |{M[f] > δ}| ≤ 3^(d+1) ∫ f`. No measurability of `f` is needed. -/
theorem adaptedMax_weak_type {ξ τ : ℕ → ℝ} (hξ : Antitone ξ) (hτ : Antitone τ)
    (hξ0 : ∀ n, 0 < ξ n) (hτ0 : ∀ n, 0 < τ n)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (δ : ℝ≥0∞) :
    δ * volume {z | δ < adaptedMax ξ τ f z} ≤ 3 ^ (d + 1) * ∫⁻ w, f w := by
  rcases eq_or_ne δ 0 with rfl | hδ0
  · simp
  rcases eq_or_ne δ ⊤ with rfl | hδt
  · have : {z | (⊤ : ℝ≥0∞) < adaptedMax ξ τ f z} = ∅ := by
      ext z; simp
    rw [this]; simp
  set B : (ℝ × EuclideanSpace ℝ (Fin d)) × ℕ → Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    fun p => halfCylinder (τ p.2) (ξ p.2) p.1 with hB
  set t : Set ((ℝ × EuclideanSpace ℝ (Fin d)) × ℕ) :=
    {p | δ < (∫⁻ w in B p, f w) / volume (B p)} with ht
  obtain ⟨u, hut, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B t
    (fun p => (1 / 2 : ℝ) ^ p.2) (3 / 2) (by norm_num) (fun p _ => by positivity) 1
    (fun p _ => pow_le_one₀ (by norm_num) (by norm_num))
    (fun p _ => ⟨p.1, mem_halfCylinder_self (hτ0 _) (hξ0 _).le _⟩)
  have hucount : u.Countable := by
    refine hdisj.countable_of_nonempty_interior fun p _ => ?_
    have hτp := hτ0 p.2
    have hξp := hξ0 p.2
    refine ⟨(p.1.1 + τ p.2 / 2, p.1.2), ?_⟩
    rw [hB]
    simp only [halfCylinder, interior_prod_eq, interior_Ico, interior_closedBall _ hξp.ne']
    exact ⟨⟨by linarith, by linarith⟩, by simpa using hξp⟩
  -- the covering by dilated cylinders
  have hsub : {z | δ < adaptedMax ξ τ f z} ⊆
      ⋃ b ∈ u, Ioo (b.1.1 - τ b.2) (b.1.1 + 2 * τ b.2) ×ˢ closedBall b.1.2 (3 * ξ b.2) := by
    intro z hz
    have hz' : δ < ⨆ n, (∫⁻ w in halfCylinder (τ n) (ξ n) z, f w) /
        volume (halfCylinder (τ n) (ξ n) z) := hz
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 hz'
    have hzt : (z, n) ∈ t := hn
    obtain ⟨b, hbu, hbint, hsz⟩ := hcov _ hzt
    have hnb : b.2 ≤ n := by
      by_contra hlt
      have hlt' : n < b.2 := not_le.1 hlt
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt'
      have h1 : ((1 : ℝ) / 2) ^ b.2 * 2 ≤ (1 / 2) ^ n := by
        rw [hk, pow_add, pow_add, pow_succ]
        have : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
        nlinarith
      have h2 : ((1 : ℝ) / 2) ^ b.2 > 0 := by positivity
      have hsz' : ((1 : ℝ) / 2) ^ n ≤ 3 / 2 * (1 / 2) ^ b.2 := hsz
      linarith
    refine mem_biUnion hbu ?_
    exact halfCylinder_subset_dilated (hτ hnb) (hξ hnb) hbint (mem_halfCylinder_self (hτ0 _)
      (hξ0 _).le z)
  have hbound : ∀ b ∈ u, δ * volume (B b) ≤ ∫⁻ w in B b, f w := by
    intro b hb
    have hb' := hut hb
    have hV0 : volume (B b) ≠ 0 := (volume_halfCylinder_pos (hτ0 _) (hξ0 _) _).ne'
    have hVt : volume (B b) ≠ ⊤ := (volume_halfCylinder_lt_top _).ne
    exact ((ENNReal.lt_div_iff_mul_lt (Or.inl hV0) (Or.inl hVt)).1 hb').le
  have hE : ∀ b : u, volume (Ioo (b.1.1.1 - τ b.1.2) (b.1.1.1 + 2 * τ b.1.2) ×ˢ
      closedBall b.1.1.2 (3 * ξ b.1.2)) = 3 ^ (d + 1) * volume (B b.1) := fun b =>
    volume_dilated (hξ0 _).le b.1.1.1 b.1.1.2
  have hmeas : ∀ b : u, MeasurableSet (B b.1) := fun b => measurableSet_halfCylinder _ _ _
  have hdisj' : Pairwise (Function.onFun Disjoint fun b : u => B b.1) := fun x y hxy =>
    hdisj x.2 y.2 (fun h => hxy (Subtype.ext h))
  have : Countable u := hucount.to_subtype
  calc δ * volume {z | δ < adaptedMax ξ τ f z}
      ≤ δ * volume (⋃ b ∈ u, Ioo (b.1.1 - τ b.2) (b.1.1 + 2 * τ b.2) ×ˢ
          closedBall b.1.2 (3 * ξ b.2)) := by gcongr
    _ ≤ δ * ∑' b : u, volume (Ioo (b.1.1.1 - τ b.1.2) (b.1.1.1 + 2 * τ b.1.2) ×ˢ
          closedBall b.1.1.2 (3 * ξ b.1.2)) := by
        gcongr
        exact measure_biUnion_le volume hucount _
    _ = ∑' b : u, 3 ^ (d + 1) * (δ * volume (B b.1)) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun b => ?_
        rw [hE b]; ring
    _ ≤ ∑' b : u, 3 ^ (d + 1) * ∫⁻ w in B b.1, f w := by
        gcongr with b
        exact hbound b.1 b.2
    _ = 3 ^ (d + 1) * ∫⁻ w in ⋃ b : u, B b.1, f w := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion hmeas hdisj']
    _ ≤ 3 ^ (d + 1) * ∫⁻ w, f w := by
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-! ### Averages over the cylinders -/

/-- The average of `φ` over `C_{ξₙ,τₙ}(z)`, in `ℝ≥0∞`. -/
def cylAvg (ξ τ : ℕ → ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (n : ℕ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (∫⁻ w in halfCylinder (τ n) (ξ n) z, φ w) / volume (halfCylinder (τ n) (ξ n) z)

theorem cylAvg_le_adaptedMax (ξ τ : ℕ → ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (n : ℕ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : cylAvg ξ τ φ n z ≤ adaptedMax ξ τ φ z :=
  le_iSup (fun n => (∫⁻ w in halfCylinder (τ n) (ξ n) z, φ w) /
    volume (halfCylinder (τ n) (ξ n) z)) n

section avg

variable {ξ τ : ℕ → ℝ} (hξ0 : ∀ n, 0 < ξ n) (hτ0 : ∀ n, 0 < τ n)
include hξ0 hτ0

theorem cylAvg_const (c : ℝ≥0∞) (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    cylAvg ξ τ (fun _ => c) n z = c := by
  unfold cylAvg
  rw [setLIntegral_const]
  exact ENNReal.mul_div_cancel_right (volume_halfCylinder_pos (hτ0 n) (hξ0 n) z).ne'
    (volume_halfCylinder_lt_top z).ne

omit hξ0 hτ0 in
theorem cylAvg_mono {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (h : ∀ w, φ w ≤ ψ w) (n : ℕ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : cylAvg ξ τ φ n z ≤ cylAvg ξ τ ψ n z := by
  unfold cylAvg
  exact ENNReal.div_le_div_right (lintegral_mono h) _

omit hξ0 hτ0 in
theorem cylAvg_add {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hφ : AEMeasurable φ) (n : ℕ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    cylAvg ξ τ (fun w => φ w + ψ w) n z = cylAvg ξ τ φ n z + cylAvg ξ τ ψ n z := by
  unfold cylAvg
  rw [lintegral_add_left' hφ.restrict, ENNReal.add_div]

omit hξ0 hτ0 in
theorem cylAvg_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    cylAvg ξ τ (fun w => c * φ w) n z = c * cylAvg ξ τ φ n z := by
  unfold cylAvg
  rw [lintegral_const_mul' c φ hc, mul_div_assoc]

end avg

/-- Small powers: for `σ > 0` and `η ≠ 0` there is a nonzero `r` with `r ^ σ ≤ η`. -/
theorem exists_rpow_le {σ : ℝ} (hσ : 0 < σ) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ^ σ ≤ η := by
  have h : Tendsto (fun r : ℝ≥0∞ => r ^ σ) (𝓝 0) (𝓝 0) := by
    simpa [ENNReal.zero_rpow_of_pos hσ] using
      (ENNReal.continuous_rpow_const (y := σ)).tendsto 0
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ≥0∞), r ^ σ ≤ η :=
    h.eventually (Iic_mem_nhds (pos_iff_ne_zero.2 hη))
  obtain ⟨r, hr1, hr2⟩ := ((h2.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    self_mem_nhdsWithin).exists
  exact ⟨r, hr2, hr1⟩

/-- A uniformly continuous function has averages of `‖g w - g z‖^σ` over the shrinking cylinders
tending to `0`, at every point. -/
theorem cylAvg_continuous_tendsto {ξ τ : ℕ → ℝ} (hξ0 : ∀ n, 0 < ξ n) (hτ0 : ∀ n, 0 < τ n)
    (hξ : Tendsto ξ atTop (𝓝 0)) (hτ : Tendsto τ atTop (𝓝 0)) {σ : ℝ} (hσ : 0 < σ)
    {F : Type*} [NormedAddCommGroup F] {g : ℝ × EuclideanSpace ℝ (Fin d) → F}
    (hg : UniformContinuous g) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n => cylAvg ξ τ (fun w => ‖g w - g z‖ₑ ^ σ) n z) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hr⟩ := exists_rpow_le hσ hε.ne'
  rcases eq_or_ne r ⊤ with rfl | hrt
  · have : (⊤ : ℝ≥0∞) ^ σ = ⊤ := ENNReal.top_rpow_of_pos hσ
    rw [this, top_le_iff] at hr
    exact Eventually.of_forall fun n => by rw [hr]; exact le_top
  set e : ℝ := r.toReal with he
  have he0 : 0 < e := ENNReal.toReal_pos hr0 hrt
  obtain ⟨η, hη, hηg⟩ := Metric.uniformContinuous_iff.1 hg e he0
  have hev : ∀ᶠ n in atTop, τ n < η ∧ ξ n < η :=
    ((hτ.eventually (gt_mem_nhds hη)).and (hξ.eventually (gt_mem_nhds hη)))
  filter_upwards [hev] with n ⟨hτn, hξn⟩
  unfold cylAvg
  calc (∫⁻ w in halfCylinder (τ n) (ξ n) z, ‖g w - g z‖ₑ ^ σ) /
        volume (halfCylinder (τ n) (ξ n) z)
      ≤ (∫⁻ w in halfCylinder (τ n) (ξ n) z, r ^ σ) / volume (halfCylinder (τ n) (ξ n) z) := by
        refine ENNReal.div_le_div_right (setLIntegral_mono' (measurableSet_halfCylinder _ _ _)
          fun w hw => ?_) _
        gcongr
        have hd : dist w z < η := by
          rw [Prod.dist_eq]
          refine max_lt ?_ ?_
          · rw [Real.dist_eq, abs_lt]
            obtain ⟨⟨h1, h2⟩, -⟩ := hw
            constructor <;> linarith
          · exact lt_of_le_of_lt (mem_closedBall.1 hw.2) hξn
        have := hηg hd
        rw [dist_eq_norm] at this
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal hrt]
        exact ENNReal.ofReal_le_ofReal this.le
    _ = r ^ σ := cylAvg_const hξ0 hτ0 _ n z
    _ ≤ ε := hr

/-- The pointwise comparison with a continuous function `g`: the average of `‖θ w - θ z‖^σ` is at
most `K (M[h](z) + avg ‖g w - g z‖^σ + h(z))` with `h = ‖θ - g‖^σ` and `K = 4^(σ-1)`. -/
theorem cylAvg_le_of_approx {ξ τ : ℕ → ℝ} (hξ0 : ∀ n, 0 < ξ n) (hτ0 : ∀ n, 0 < τ n) {σ : ℝ}
    (hσ : 1 ≤ σ) {F : Type*} [NormedAddCommGroup F] {θ g : ℝ × EuclideanSpace ℝ (Fin d) → F}
    (z : ℝ × EuclideanSpace ℝ (Fin d))
    (hθ : AEMeasurable (fun w => ‖θ w - g w‖ₑ ^ σ)) (hg : AEMeasurable (fun w => ‖g w - g z‖ₑ ^ σ))
    (n : ℕ) :
    cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z ≤
      (2 ^ (σ - 1) * 2 ^ (σ - 1)) * (adaptedMax ξ τ (fun w => ‖θ w - g w‖ₑ ^ σ) z +
        (cylAvg ξ τ (fun w => ‖g w - g z‖ₑ ^ σ) n z + ‖g z - θ z‖ₑ ^ σ)) := by
  have hK : (2 : ℝ≥0∞) ^ (σ - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hσ) (by simp)
  have hK1 : 1 ≤ (2 : ℝ≥0∞) ^ (σ - 1) := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (sub_nonneg.2 hσ)
  have hpt : ∀ w, ‖θ w - θ z‖ₑ ^ σ ≤ (2 ^ (σ - 1) * 2 ^ (σ - 1)) *
      (‖θ w - g w‖ₑ ^ σ + (‖g w - g z‖ₑ ^ σ + ‖g z - θ z‖ₑ ^ σ)) := by
    intro w
    have h1 : ‖θ w - θ z‖ₑ ≤ ‖θ w - g w‖ₑ + (‖g w - g z‖ₑ + ‖g z - θ z‖ₑ) := by
      calc ‖θ w - θ z‖ₑ = ‖(θ w - g w) + ((g w - g z) + (g z - θ z))‖ₑ := by congr 1; abel
        _ ≤ ‖θ w - g w‖ₑ + ‖(g w - g z) + (g z - θ z)‖ₑ := enorm_add_le _ _
        _ ≤ _ := by gcongr; exact enorm_add_le _ _
    calc ‖θ w - θ z‖ₑ ^ σ ≤ (‖θ w - g w‖ₑ + (‖g w - g z‖ₑ + ‖g z - θ z‖ₑ)) ^ σ := by gcongr
      _ ≤ 2 ^ (σ - 1) * (‖θ w - g w‖ₑ ^ σ + (‖g w - g z‖ₑ + ‖g z - θ z‖ₑ) ^ σ) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hσ
      _ ≤ 2 ^ (σ - 1) * (‖θ w - g w‖ₑ ^ σ + 2 ^ (σ - 1) * (‖g w - g z‖ₑ ^ σ +
            ‖g z - θ z‖ₑ ^ σ)) := by
          gcongr
          exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hσ
      _ ≤ 2 ^ (σ - 1) * (2 ^ (σ - 1) * (‖θ w - g w‖ₑ ^ σ + (‖g w - g z‖ₑ ^ σ +
            ‖g z - θ z‖ₑ ^ σ))) := by
          gcongr
          calc ‖θ w - g w‖ₑ ^ σ + 2 ^ (σ - 1) * (‖g w - g z‖ₑ ^ σ + ‖g z - θ z‖ₑ ^ σ)
              ≤ 2 ^ (σ - 1) * ‖θ w - g w‖ₑ ^ σ + 2 ^ (σ - 1) * (‖g w - g z‖ₑ ^ σ +
                ‖g z - θ z‖ₑ ^ σ) := by
                gcongr
                exact le_mul_of_one_le_left' hK1
            _ = _ := (mul_add _ _ _).symm
      _ = _ := by ring
  calc cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z
      ≤ cylAvg ξ τ (fun w => (2 ^ (σ - 1) * 2 ^ (σ - 1)) *
          (‖θ w - g w‖ₑ ^ σ + (‖g w - g z‖ₑ ^ σ + ‖g z - θ z‖ₑ ^ σ))) n z :=
        cylAvg_mono hpt n z
    _ = (2 ^ (σ - 1) * 2 ^ (σ - 1)) * (cylAvg ξ τ (fun w => ‖θ w - g w‖ₑ ^ σ) n z +
          (cylAvg ξ τ (fun w => ‖g w - g z‖ₑ ^ σ) n z + ‖g z - θ z‖ₑ ^ σ)) := by
        rw [cylAvg_const_mul (ENNReal.mul_ne_top hK hK), cylAvg_add hθ,
          cylAvg_add hg, cylAvg_const hξ0 hτ0]
    _ ≤ _ := by
        gcongr
        exact cylAvg_le_adaptedMax ξ τ _ n z

/-- Density of uniformly continuous functions in `L^σ`, in the form needed below: for every
`η ≠ 0` there is a uniformly continuous `g` with `∫⁻ ‖θ - g‖^σ ≤ η`. -/
theorem exists_continuous_lintegral_le {σ : ℝ} (hσ : 1 ≤ σ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {θ : ℝ × EuclideanSpace ℝ (Fin d) → F}
    (hθ : MemLp θ (ENNReal.ofReal σ) volume) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ g : ℝ × EuclideanSpace ℝ (Fin d) → F, UniformContinuous g ∧
      ∫⁻ w, ‖θ w - g w‖ₑ ^ σ ≤ η := by
  have hσ0 : 0 < σ := by linarith
  obtain ⟨r, hr0, hr⟩ := exists_rpow_le hσ0 hη
  obtain ⟨g, hgc, hgn, hgcont, -⟩ := hθ.exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) hr0
  refine ⟨g, hgc.uniformContinuous_of_continuous hgcont, ?_⟩
  have hne : ENNReal.ofReal σ ≠ 0 := by simpa using hσ0
  rw [eLpNorm_eq_eLpNorm' hne (by simp), ENNReal.toReal_ofReal hσ0.le] at hgn
  have h1 : ∫⁻ w, ‖θ w - g w‖ₑ ^ σ = eLpNorm' (θ - g) σ volume ^ σ :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' hσ0
  have h2 : eLpNorm' (θ - g) σ volume ^ σ ≤ r ^ σ := ENNReal.rpow_le_rpow hgn hσ0.le
  exact h1.le.trans (h2.trans hr)
  exact hθ.aestronglyMeasurable.sub hgcont.aestronglyMeasurable

/-- **One-sided Lebesgue differentiation along the adapted cylinders** (Gomes–Üçer, Lemma
`lem:mollification-convergence-with-adapted.Lebesgue`, first half, `main.tex` 1295–1310): if `θ ∈
L^σ` with `σ ≥ 1` and `ξₙ, τₙ ↓ 0` then for almost every `z` the averages of `‖θ - θ(z)‖^σ` over
`C_{ξₙ,τₙ}(z)` tend to `0`. -/
theorem adaptedMax_lebesgue {ξ τ : ℕ → ℝ} (hξ : Antitone ξ) (hτ : Antitone τ)
    (hξ0 : ∀ n, 0 < ξ n) (hτ0 : ∀ n, 0 < τ n) (hξl : Tendsto ξ atTop (𝓝 0))
    (hτl : Tendsto τ atTop (𝓝 0)) {σ : ℝ} (hσ : 1 ≤ σ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {θ : ℝ × EuclideanSpace ℝ (Fin d) → F}
    (hθ : MemLp θ (ENNReal.ofReal σ) volume) :
    ∀ᵐ z, Tendsto (fun n => cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z) atTop (𝓝 0) := by
  have hσ0 : 0 < σ := by linarith
  set K : ℝ≥0∞ := 2 ^ (σ - 1) * 2 ^ (σ - 1) with hKdef
  have hK0 : (2 : ℝ≥0∞) ^ (σ - 1) ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by simp)).ne'
  have hKt : (2 : ℝ≥0∞) ^ (σ - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hσ) (by simp)
  have hK3 : 3 * K ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hK0 hK0)
  have hK3t : 3 * K ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hKt hKt)
  -- the exceptional set for a threshold `ε` has measure zero
  have hN : ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ⊤ →
      volume {z | ¬ ∀ᶠ n in atTop, cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z ≤ ε} = 0 := by
    intro ε hε0 hεt
    set a : ℝ≥0∞ := ε / (3 * K) with ha
    have ha0 : a ≠ 0 := (ENNReal.div_pos hε0 hK3t).ne'
    have hKa : K * (a + (a + a)) ≤ ε := by
      calc K * (a + (a + a)) = (3 * K) * a := by ring
        _ = ε := ENNReal.mul_div_cancel hK3 hK3t
        _ ≤ ε := le_rfl
    set C : ℝ≥0∞ := 3 ^ (d + 1) + 1 with hC
    have hCt : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top (by simp), by simp⟩
    have hC0 : C ≠ 0 := by simp [hC]
    have hbound : ∀ η : ℝ≥0∞, η ≠ 0 → a * volume {z | ¬ ∀ᶠ n in atTop,
        cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z ≤ ε} ≤ C * η := by
      intro η hη
      obtain ⟨g, hg, hgη⟩ := exists_continuous_lintegral_le hσ hθ hη
      set h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w => ‖θ w - g w‖ₑ ^ σ with hh
      have hgcont : Continuous g := hg.continuous
      have hhm : AEMeasurable h := by
        have := (hθ.aestronglyMeasurable.sub hgcont.aestronglyMeasurable).enorm
        exact this.pow_const σ
      have hsub : {z | ¬ ∀ᶠ n in atTop, cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z ≤ ε} ⊆
          {z | a < adaptedMax ξ τ h z} ∪ {z | a ≤ h z} := by
        intro z hz
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hcon
        obtain ⟨hM, hhz⟩ := hcon
        apply hz
        have hb := cylAvg_continuous_tendsto hξ0 hτ0 hξl hτl hσ0 hg z
        have hbev : ∀ᶠ n in atTop, cylAvg ξ τ (fun w => ‖g w - g z‖ₑ ^ σ) n z ≤ a :=
          hb.eventually (Iic_mem_nhds (pos_iff_ne_zero.2 ha0))
        filter_upwards [hbev] with n hn
        have hgm : AEMeasurable (fun w => ‖g w - g z‖ₑ ^ σ) :=
          ((hgcont.aestronglyMeasurable.sub aestronglyMeasurable_const).enorm).pow_const σ
        have hzz : ‖g z - θ z‖ₑ ^ σ ≤ a := by
          rw [enorm_sub_rev]; exact hhz.le
        refine (cylAvg_le_of_approx hξ0 hτ0 hσ z hhm hgm n).trans ?_
        refine le_trans ?_ hKa
        gcongr
      have hw := adaptedMax_weak_type hξ hτ hξ0 hτ0 h a
      have hm := mul_meas_ge_le_lintegral₀ hhm a
      calc a * volume {z | ¬ ∀ᶠ n in atTop, cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z ≤ ε}
          ≤ a * (volume {z | a < adaptedMax ξ τ h z} + volume {z | a ≤ h z}) := by
            gcongr
            exact (measure_mono hsub).trans (measure_union_le _ _)
        _ = a * volume {z | a < adaptedMax ξ τ h z} + a * volume {z | a ≤ h z} := mul_add _ _ _
        _ ≤ 3 ^ (d + 1) * (∫⁻ w, h w) + (∫⁻ w, h w) := add_le_add hw hm
        _ = C * (∫⁻ w, h w) := by rw [hC, add_mul, one_mul]
        _ ≤ C * η := by gcongr
    have : a * volume {z | ¬ ∀ᶠ n in atTop,
        cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z ≤ ε} ≤ 0 := by
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      rw [zero_add]
      have h1 := hbound ((δ : ℝ≥0∞) / C) (by simpa [ENNReal.div_eq_zero_iff, hCt] using hδ.ne')
      refine h1.trans ?_
      rw [ENNReal.mul_div_cancel hC0 hCt]
    have h2 := le_antisymm this zero_le
    exact (mul_eq_zero.1 h2).resolve_left ha0
  have hall : ∀ᵐ z, ∀ k : ℕ, ∀ᶠ n in atTop,
      cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z ≤ ((k : ℝ≥0∞) + 1)⁻¹ := by
    rw [ae_all_iff]
    intro k
    have := hN (((k : ℝ≥0∞) + 1)⁻¹) (by simp) (by simp)
    exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun z hz => by simpa using hz
  filter_upwards [hall] with z hz
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  filter_upwards [hz k] with n hn
  refine hn.trans (le_trans ?_ hk.le)
  gcongr
  exact le_self_add

end

end AnalysisBase.Lp.AdaptedMaximal
