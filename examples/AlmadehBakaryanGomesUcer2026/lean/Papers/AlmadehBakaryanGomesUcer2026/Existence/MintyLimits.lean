/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.RectangleZero
import AnalysisBase.BoundedVariation.RectangleLimit
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.Perspective
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Operator
import Papers.AlmadehBakaryanGomesUcer2026.Existence.OperatorBounds
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Compactness

/-!
# The limits of the individual terms in Minty's argument

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, proof of Proposition 3.22
(`existence of psi`, lines 1384-1467): the limit, as `ε → 0` along the subsequence of
`CompactnessLimit`, of each term of `⟨A_ε η̃, η̃ - ψ^ε⟩`, for a test function `η̃ ∈ S⁺`.

For `η̃ ∈ C¹(Ω̄)` with `η̃_x + φ⁰_x > 0` on `Ω̄` (the paper's `S⁺`) and `s ∈ [0, 1]`:

* `mintyA s = F̃_j(t, x, η̃_t, η̃_x + s)` and `mintyB s = F̃_m(t, x, η̃_t, η̃_x + s)`, and
  `mintyC s = mintyB s + (η̃ + φ⁰)`, the coefficients of `ψ_t` and `ψ_x`
  in `⟨A_ε η̃, ψ⟩` (`secondterm`, line 1450).
* Step 3 (lines 1432-1444): `(z, s) ↦ mintyA s z` is continuous on the compact set
  `Ω̄ × [0, 1]`, since `η̃_x + s + φ⁰_x ≥ η̃_x + φ⁰_x > 0` keeps the density away from `0`
  (`continuousOn_mintyA_joint`); hence it is uniformly continuous, and `mintyA s → mintyA 0`
  uniformly on `Ω̄` as `s → 0` (`minty_unif`, `minty_unif_seq`).
* Step 4 (lines 1446-1449): the bulk integral converges (`minty_bulk_tendsto`).
* Step 5 (lines 1452-1462): the pairings with `ψ^ε_t`, `ψ^ε_x` converge, by the library's
  `tendsto_integral_mul_deriv_t_of_zero_trace` / `..._x_...` (`lem:limit_bv`), to the measure
  pairings minus the boundary terms (`minty_pairing_t`, `minty_pairing_x`).
* Step 6 (line 1466): the `ε`-regularizer terms tend to `0` (`minty_reg_tendsto`). The
  paper's argument works for the library's `RectW1p0.regularizer`: `R(η̃)(ψ^ε)` is a sum of three
  integrals of a continuous coefficient times `ψ^ε`, `ψ^ε_t`, `ψ^ε_x`, and the three are bounded
  in `L¹` by the estimates. Only `q ≥ 2` is used, to make `|u|^{q-2}` continuous.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev AnalysisBase.BoundedVariation
open scoped ENNReal

namespace RankingMFPChallenge.Existence

section Limits

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T : ℝ}

/-! ## 1. Generic analysis -/

/-- The open rectangle has finite volume. -/
theorem minty_volume_lt_top (T : ℝ) : volume (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top

/-- A function continuous on a compact set times `[0, 1]` is uniformly continuous there, so
`g (z, s) → g (z, 0)` uniformly in `z ∈ K` as `s → 0`, `s ≥ 0`. -/
theorem minty_unif {K : Set SpaceTime} (hK : IsCompact K) {g : SpaceTime × ℝ → ℝ}
    (hg : ContinuousOn g (K ×ˢ Icc (0 : ℝ) 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → ∀ z ∈ K, |g (z, s) - g (z, 0)| ≤ δ := by
  have hc : IsCompact (K ×ˢ Icc (0 : ℝ) 1) := hK.prod isCompact_Icc
  have huc := hc.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨d, hd, h⟩ := huc δ hδ
  refine ⟨min (d / 2) 1, lt_min (half_pos hd) one_pos, fun s hs0 hs z hz => ?_⟩
  have hs1 : s ≤ 1 := hs.trans (min_le_right _ _)
  have hsd : s < d := (hs.trans (min_le_left _ _)).trans_lt (half_lt_self hd)
  have hdist : dist (z, s) (z, (0 : ℝ)) < d := by
    rw [Prod.dist_eq]
    change max (dist z z) (dist s (0 : ℝ)) < d
    rw [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hs0]
    exact max_lt hd hsd
  have := h (z, s) ⟨hz, hs0, hs1⟩ (z, 0) ⟨hz, le_refl _, zero_le_one⟩ hdist
  rw [Real.dist_eq] at this
  exact this.le

/-- `minty_unif` along a sequence `e k → 0`, `e k ≥ 0`. -/
theorem minty_unif_seq {K : Set SpaceTime} (hK : IsCompact K) {g : SpaceTime × ℝ → ℝ}
    (hg : ContinuousOn g (K ×ˢ Icc (0 : ℝ) 1)) {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k)
    (he : Tendsto e atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ z ∈ K, |g (z, e k) - g (z, 0)| ≤ δ := by
  obtain ⟨s₀, hs₀, h⟩ := minty_unif hK hg hδ
  filter_upwards [he.eventually (eventually_le_nhds hs₀)] with k hk z hz
  exact h (e k) (he0 k) hk z hz

/-- Uniform convergence on a set of finite measure gives convergence of the integrals. -/
theorem minty_tendsto_integral {s : Set SpaceTime} (hs : volume s < ⊤) {F : ℕ → SpaceTime → ℝ}
    {G : SpaceTime → ℝ} (hF : ∀ k, IntegrableOn (F k) s volume) (hG : IntegrableOn G s volume)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ z ∈ s, |F k z - G z| ≤ δ) :
    Tendsto (fun k => ∫ z in s, F k z) atTop (𝓝 (∫ z in s, G z)) := by
  rw [Metric.tendsto_nhds]
  intro e he
  have hV : 0 ≤ volume.real s := measureReal_nonneg
  have hV1 : 0 < volume.real s + 1 := by linarith
  have hδ : 0 < e / (2 * (volume.real s + 1)) := div_pos he (by linarith)
  filter_upwards [h _ hδ] with k hk
  rw [Real.dist_eq, ← integral_sub (hF k) hG]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun z => F k z - G z)
    (C := e / (2 * (volume.real s + 1))) hs
    (fun z hz => by simpa [Real.norm_eq_abs] using hk z hz)
  rw [Real.norm_eq_abs] at h1
  have e1 : e / (2 * (volume.real s + 1)) * volume.real s =
      e / 2 * (volume.real s / (volume.real s + 1)) := by
    field_simp
  have hVV : volume.real s / (volume.real s + 1) ≤ 1 := by
    rw [div_le_one hV1]; linarith
  have h2 : e / 2 * (volume.real s / (volume.real s + 1)) ≤ e / 2 * 1 :=
    mul_le_mul_of_nonneg_left hVV (by linarith)
  linarith

/-- A continuous function on the closed rectangle is integrable on the open one. -/
theorem minty_integrableOn_cont {f : SpaceTime → ℝ} (hf : ContinuousOn f (closedRect T)) :
    IntegrableOn f (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
  (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- The product of a continuous function on the closed rectangle and an integrable one. -/
theorem minty_integrableOn_mul {c g : SpaceTime → ℝ} (hc : ContinuousOn c (closedRect T))
    (hg : IntegrableOn g (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume) :
    IntegrableOn (fun z => c z * g z) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
  IntegrableOn.continuousOn_mul_of_subset hc hg (isCompact_Icc.prod isCompact_Icc)
    (measurableSet_Ioo.prod measurableSet_Ioo)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- A continuous coefficient is bounded: `|∫ c g| ≤ B ∫ |g|`, with `B` independent of `g`. -/
theorem minty_coeff_bound {c : SpaceTime → ℝ} (hc : ContinuousOn c (closedRect T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : SpaceTime → ℝ) (C : ℝ),
      IntegrableOn g (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume →
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |g z|) ≤ C →
      |∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, c z * g z| ≤ B * C := by
  obtain ⟨B₀, hB₀⟩ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact (closedRect T)).exists_bound_of_continuousOn hc
  refine ⟨max B₀ 0, le_max_right _ _, fun g C hg hgC => ?_⟩
  have hΩ : MeasurableSet (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 ⊆ closedRect T :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hpt : ∀ z ∈ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |c z| ≤ max B₀ 0 := fun z hz => by
    have := hB₀ z (hsub hz)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  calc |∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, c z * g z|
      ≤ ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |c z * g z| := abs_integral_le_integral_abs
    _ ≤ ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, max B₀ 0 * |g z| := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
          (hg.abs.const_mul _) (ae_restrict_of_forall_mem hΩ fun z hz => ?_)
        change |c z * g z| ≤ max B₀ 0 * |g z|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hpt z hz) (abs_nonneg _)
    _ = max B₀ 0 * ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |g z| := integral_const_mul _ _
    _ ≤ max B₀ 0 * C := mul_le_mul_of_nonneg_left hgC (le_max_right _ _)

/-! ## 2. The coefficients and their continuity (Step 3) -/

/-- `F̃_j(t, x, η̃_t, η̃_x + s)`: the coefficient of `ζ_t` in `⟨A_ε η̃, ζ⟩` for `s = ε`
(`reg. operator`, line 1041). -/
def mintyA (H : ℝ → ℝ → ℝ) (T : ℝ) (m₀ mT : ℝ → ℝ) (η : SpaceTime → ℝ) (s : ℝ)
    (z : SpaceTime) : ℝ :=
  Ftj H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z + s)

/-- `F̃_m(t, x, η̃_t, η̃_x + s)`: the coefficient of `ζ_x` in `⟨A_ε η̃, ζ⟩` for `s = ε`. -/
def mintyB (H : ℝ → ℝ → ℝ) (T : ℝ) (m₀ mT : ℝ → ℝ) (η : SpaceTime → ℝ) (s : ℝ)
    (z : SpaceTime) : ℝ :=
  Ftm H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z + s)

/-- `F̃_m(t, x, η̃_t, η̃_x + s) + (η̃ + φ⁰)`: the full coefficient of `ψ_x` in `⟨A_ε η̃, ψ⟩`. -/
def mintyC (H : ℝ → ℝ → ℝ) (T : ℝ) (m₀ mT : ℝ → ℝ) (η : SpaceTime → ℝ) (s : ℝ)
    (z : SpaceTime) : ℝ :=
  mintyB H T m₀ mT η s z + (η z + phi0 T m₀ mT z)

/-- The bulk integrand of `⟨A_ε η̃, η̃⟩` (`s = ε`, first integral of line 1446). -/
def mintyBulk (H : ℝ → ℝ → ℝ) (T : ℝ) (m₀ mT : ℝ → ℝ) (η : SpaceTime → ℝ) (s : ℝ)
    (z : SpaceTime) : ℝ :=
  mintyA H T m₀ mT η s z * partialT T η z + mintyB H T m₀ mT η s z * partialX T η z +
    (η z + phi0 T m₀ mT z) * partialX T η z

/-- The arguments `(x, -η̃_t - φ⁰_t, η̃_x + s + φ⁰_x)` of `F_j`, `F_m`, as a function of
`(z, s)`. -/
def mintyMap (T : ℝ) (m₀ mT : ℝ → ℝ) (η : SpaceTime → ℝ) (p : SpaceTime × ℝ) : ℝ × ℝ × ℝ :=
  (p.1.2, -(partialT T η p.1) - partialT T (phi0 T m₀ mT) p.1,
    partialX T η p.1 + p.2 + partialX T (phi0 T m₀ mT) p.1)

theorem mintyA_zero (H : ℝ → ℝ → ℝ) (T : ℝ) (m₀ mT : ℝ → ℝ) (η : SpaceTime → ℝ)
    (z : SpaceTime) :
    mintyA H T m₀ mT η 0 z = Ftj H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z) := by
  simp [mintyA]

theorem mintyB_zero (H : ℝ → ℝ → ℝ) (T : ℝ) (m₀ mT : ℝ → ℝ) (η : SpaceTime → ℝ)
    (z : SpaceTime) :
    mintyB H T m₀ mT η 0 z = Ftm H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z) := by
  simp [mintyB]

theorem continuousOn_mintyMap (hT : 0 < T) (hdata : HypothesisData m₀ mT) {η : SpaceTime → ℝ}
    (hη : ContDiffOn ℝ 1 η (closedRect T)) :
    ContinuousOn (mintyMap T m₀ mT η) (closedRect T ×ˢ Icc (0 : ℝ) 1) := by
  have hηt : ContinuousOn (partialT T η) (closedRect T) :=
    (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hη).1
  have hηx : ContinuousOn (partialX T η) (closedRect T) :=
    (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hη).2
  have hφt := continuousOn_partialT_phi0 hT hdata
  have hφx := continuousOn_partialX_phi0 hT hdata
  have hmp : MapsTo Prod.fst (closedRect T ×ˢ Icc (0 : ℝ) 1) (closedRect T) := fun p hp => hp.1
  have h1 : ContinuousOn (fun p : SpaceTime × ℝ => partialT T η p.1)
      (closedRect T ×ˢ Icc (0 : ℝ) 1) := hηt.comp continuousOn_fst hmp
  have h2 : ContinuousOn (fun p : SpaceTime × ℝ => partialT T (phi0 T m₀ mT) p.1)
      (closedRect T ×ˢ Icc (0 : ℝ) 1) := hφt.comp continuousOn_fst hmp
  have h3 : ContinuousOn (fun p : SpaceTime × ℝ => partialX T η p.1)
      (closedRect T ×ˢ Icc (0 : ℝ) 1) := hηx.comp continuousOn_fst hmp
  have h4 : ContinuousOn (fun p : SpaceTime × ℝ => partialX T (phi0 T m₀ mT) p.1)
      (closedRect T ×ˢ Icc (0 : ℝ) 1) := hφx.comp continuousOn_fst hmp
  exact ((continuous_snd.comp continuous_fst).continuousOn).prodMk
    ((h1.neg.sub h2).prodMk ((h3.add continuousOn_snd).add h4))

theorem mapsTo_mintyMap {η : SpaceTime → ℝ}
    (hpos : ∀ z ∈ closedRect T, 0 < partialX T η z + partialX T (phi0 T m₀ mT) z) :
    MapsTo (mintyMap T m₀ mT η) (closedRect T ×ˢ Icc (0 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) := by
  intro p hp
  refine ⟨hp.1.2, mem_univ _, ?_⟩
  have h1 := hpos p.1 hp.1
  have h2 : 0 ≤ p.2 := hp.2.1
  show 0 < partialX T η p.1 + p.2 + partialX T (phi0 T m₀ mT) p.1
  linarith

/-- Step 3 (lines 1432-1444): `(z, s) ↦ F̃_j(z, η̃_t, η̃_x + s)` is continuous on
`Ω̄ × [0, 1]`. -/
theorem continuousOn_mintyA_joint (hH : HypothesisH H DpH) (hT : 0 < T)
    (hdata : HypothesisData m₀ mT) {η : SpaceTime → ℝ} (hη : ContDiffOn ℝ 1 η (closedRect T))
    (hpos : ∀ z ∈ closedRect T, 0 < partialX T η z + partialX T (phi0 T m₀ mT) z) :
    ContinuousOn (fun p : SpaceTime × ℝ => mintyA H T m₀ mT η p.2 p.1)
      (closedRect T ×ˢ Icc (0 : ℝ) 1) := by
  have hF := (contDiffOn_Fj hH).continuousOn
  have key := (hF.comp (continuousOn_mintyMap hT hdata hη) (mapsTo_mintyMap hpos)).neg
  exact key.congr fun p _ => rfl

/-- Step 3, for `F̃_m`. -/
theorem continuousOn_mintyB_joint (hH : HypothesisH H DpH) (hT : 0 < T)
    (hdata : HypothesisData m₀ mT) {η : SpaceTime → ℝ} (hη : ContDiffOn ℝ 1 η (closedRect T))
    (hpos : ∀ z ∈ closedRect T, 0 < partialX T η z + partialX T (phi0 T m₀ mT) z) :
    ContinuousOn (fun p : SpaceTime × ℝ => mintyB H T m₀ mT η p.2 p.1)
      (closedRect T ×ˢ Icc (0 : ℝ) 1) := by
  have hF := (contDiffOn_Fm hH).continuousOn
  have key := hF.comp (continuousOn_mintyMap hT hdata hη) (mapsTo_mintyMap hpos)
  exact key.congr fun p _ => rfl

theorem continuousOn_mintyA (hH : HypothesisH H DpH) (hT : 0 < T) (hdata : HypothesisData m₀ mT)
    {η : SpaceTime → ℝ} (hη : ContDiffOn ℝ 1 η (closedRect T))
    (hpos : ∀ z ∈ closedRect T, 0 < partialX T η z + partialX T (phi0 T m₀ mT) z) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ContinuousOn (mintyA H T m₀ mT η s) (closedRect T) := by
  have h := (continuousOn_mintyA_joint hH hT hdata hη hpos).comp
    (continuousOn_id.prodMk continuousOn_const) (fun z hz => ⟨hz, hs⟩)
  exact h.congr fun z _ => rfl

theorem continuousOn_mintyB (hH : HypothesisH H DpH) (hT : 0 < T) (hdata : HypothesisData m₀ mT)
    {η : SpaceTime → ℝ} (hη : ContDiffOn ℝ 1 η (closedRect T))
    (hpos : ∀ z ∈ closedRect T, 0 < partialX T η z + partialX T (phi0 T m₀ mT) z) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ContinuousOn (mintyB H T m₀ mT η s) (closedRect T) := by
  have h := (continuousOn_mintyB_joint hH hT hdata hη hpos).comp
    (continuousOn_id.prodMk continuousOn_const) (fun z hz => ⟨hz, hs⟩)
  exact h.congr fun z _ => rfl

theorem continuousOn_phi0_add (hdata : HypothesisData m₀ mT) {η : SpaceTime → ℝ}
    (hη : ContDiffOn ℝ 1 η (closedRect T)) :
    ContinuousOn (fun z => η z + phi0 T m₀ mT z) (closedRect T) :=
  hη.continuousOn.add (contDiffOn_phi0 (T := T) hdata).continuousOn

theorem continuousOn_mintyC (hH : HypothesisH H DpH) (hT : 0 < T) (hdata : HypothesisData m₀ mT)
    {η : SpaceTime → ℝ} (hη : ContDiffOn ℝ 1 η (closedRect T))
    (hpos : ∀ z ∈ closedRect T, 0 < partialX T η z + partialX T (phi0 T m₀ mT) z) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ContinuousOn (mintyC H T m₀ mT η s) (closedRect T) :=
  (continuousOn_mintyB hH hT hdata hη hpos hs).add (continuousOn_phi0_add hdata hη)

theorem continuousOn_mintyBulk (hH : HypothesisH H DpH) (hT : 0 < T)
    (hdata : HypothesisData m₀ mT) {η : SpaceTime → ℝ} (hη : ContDiffOn ℝ 1 η (closedRect T))
    (hpos : ∀ z ∈ closedRect T, 0 < partialX T η z + partialX T (phi0 T m₀ mT) z) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ContinuousOn (mintyBulk H T m₀ mT η s) (closedRect T) := by
  have hηt : ContinuousOn (partialT T η) (closedRect T) :=
    (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hη).1
  have hηx : ContinuousOn (partialX T η) (closedRect T) :=
    (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hη).2
  exact (((continuousOn_mintyA hH hT hdata hη hpos hs).mul hηt).add
    ((continuousOn_mintyB hH hT hdata hη hpos hs).mul hηx)).add
    ((continuousOn_phi0_add hdata hη).mul hηx)

/-! ## 3. Step 4: the bulk terms -/

/-- Step 4 (lines 1446-1449): the bulk integral of `⟨A_ε η̃, η̃⟩` converges as `ε → 0`, by the
uniform convergence of the coefficients (Step 3). -/
theorem minty_bulk_tendsto (hH : HypothesisH H DpH) (hT : 0 < T) (hdata : HypothesisData m₀ mT)
    {η : SpaceTime → ℝ} (hη : ContDiffOn ℝ 1 η (closedRect T))
    (hpos : ∀ z ∈ closedRect T, 0 < partialX T η z + partialX T (phi0 T m₀ mT) z)
    {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k ≤ 1) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyBulk H T m₀ mT η (e k) z)
      atTop (𝓝 (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyBulk H T m₀ mT η 0 z)) := by
  have hcomp : IsCompact (closedRect T) := isCompact_Icc.prod isCompact_Icc
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have hηt : ContinuousOn (partialT T η) (closedRect T) :=
    (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hη).1
  have hηx : ContinuousOn (partialX T η) (closedRect T) :=
    (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hη).2
  obtain ⟨Mt, hMt⟩ := hcomp.exists_bound_of_continuousOn hηt
  obtain ⟨Mx, hMx⟩ := hcomp.exists_bound_of_continuousOn hηx
  have hM : 0 < |Mt| + |Mx| + 1 := by positivity
  refine minty_tendsto_integral (minty_volume_lt_top T)
    (fun k => minty_integrableOn_cont (continuousOn_mintyBulk hH hT hdata hη hpos
      ⟨he0 k, he1 k⟩))
    (minty_integrableOn_cont (continuousOn_mintyBulk hH hT hdata hη hpos h0)) ?_
  intro δ hδ
  set M := |Mt| + |Mx| + 1 with hMdef
  have hδ' : 0 < δ / (2 * M) := div_pos hδ (by linarith)
  have hA := minty_unif_seq hcomp (continuousOn_mintyA_joint hH hT hdata hη hpos) he0 he hδ'
  have hB := minty_unif_seq hcomp (continuousOn_mintyB_joint hH hT hdata hη hpos) he0 he hδ'
  filter_upwards [hA, hB] with k hkA hkB z hzo
  have hz : z ∈ closedRect T := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hzo
  have a1 := hkA z hz
  have a2 := hkB z hz
  have t1 : |partialT T η z| ≤ M := by
    have := hMt z hz
    rw [Real.norm_eq_abs] at this
    have := le_abs_self Mt
    linarith [abs_nonneg Mx]
  have t2 : |partialX T η z| ≤ M := by
    have := hMx z hz
    rw [Real.norm_eq_abs] at this
    have := le_abs_self Mx
    linarith [abs_nonneg Mt]
  have e1 : mintyBulk H T m₀ mT η (e k) z - mintyBulk H T m₀ mT η 0 z =
      (mintyA H T m₀ mT η (e k) z - mintyA H T m₀ mT η 0 z) * partialT T η z +
        (mintyB H T m₀ mT η (e k) z - mintyB H T m₀ mT η 0 z) * partialX T η z := by
    simp only [mintyBulk]; ring
  rw [e1]
  have b1 : |(mintyA H T m₀ mT η (e k) z - mintyA H T m₀ mT η 0 z) * partialT T η z| ≤
      δ / (2 * M) * M := by
    rw [abs_mul]
    exact mul_le_mul a1 t1 (abs_nonneg _) hδ'.le
  have b2 : |(mintyB H T m₀ mT η (e k) z - mintyB H T m₀ mT η 0 z) * partialX T η z| ≤
      δ / (2 * M) * M := by
    rw [abs_mul]
    exact mul_le_mul a2 t2 (abs_nonneg _) hδ'.le
  have e2 : δ / (2 * M) * M = δ / 2 := by field_simp
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ δ / 2 + δ / 2 := by linarith
    _ = δ := by ring

/-! ## 4. Step 5: the pairings with the derivatives of `ψ^ε` -/

section Pairings

variable {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] {κ : ℝ} {ε : ℕ → ℝ}

/-- Step 5, `t`-component (lines 1452-1456): by the library's `lem:limit_bv`, with traces `f_a`,
`f_b` of the limit on `t = 0`, `t = T`. -/
theorem minty_pairing_t {hT : 0 < T} {ψ : ℕ → W hT (ENNReal.ofReal q)}
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ)
    {f_a f_b : ℝ → ℝ} (hfa : IntegrableOn f_a (Ioo (0 : ℝ) 1) volume)
    (hfb : IntegrableOn f_b (Ioo (0 : ℝ) 1) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, L.lim z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂L.νt.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂L.νt.toJordanDecomposition.negPart) +
          ∫ x in (0 : ℝ)..1, (f_b x * ζ (T, x) - f_a x * ζ (0, x)))
    {φ_k : ℕ → SpaceTime → ℝ} {φ : SpaceTime → ℝ}
    (hφ_k : ∀ k, ContinuousOn (φ_k k) (closedRect T)) (hφ : ContinuousOn φ (closedRect T))
    (hunif : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ z ∈ closedRect T, |φ_k k z - φ z| ≤ δ) :
    Integrable φ L.νt.toJordanDecomposition.posPart ∧
      Integrable φ L.νt.toJordanDecomposition.negPart ∧
      Tendsto (fun k => ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        φ_k k z * Wt hT q (ψ (L.phi k)) z) atTop
        (𝓝 (integralSigned L.νt φ - ∫ x in (0 : ℝ)..1, (f_b x * φ (T, x) - f_a x * φ (0, x)))) := by
  obtain ⟨-, hp, hn, -, ht⟩ := tendsto_integral_mul_deriv_t_of_zero_trace hT
    (zero_lt_one : (0 : ℝ) < 1) L.integrableOn_lim L.carried_t hfa hfb hgreen
    (f_k := fun k => Wv hT q (ψ (L.phi k))) (g_k := fun k => Wt hT q (ψ (L.phi k)))
    (fun k => (compact_integrableOn hT (ψ (L.phi k))).1)
    (fun k => (compact_integrableOn hT (ψ (L.phi k))).2.1) L.ibp_t L.tendsto_L1 L.Wt_le
    hφ_k hφ hunif
  exact ⟨hp, hn, by unfold integralSigned; exact ht⟩

/-- Step 5, `x`-component: traces `f_c`, `f_d` of the limit on `x = 0`, `x = 1`. -/
theorem minty_pairing_x {hT : 0 < T} {ψ : ℕ → W hT (ENNReal.ofReal q)}
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ)
    {f_c f_d : ℝ → ℝ} (hfc : IntegrableOn f_c (Ioo (0 : ℝ) T) volume)
    (hfd : IntegrableOn f_d (Ioo (0 : ℝ) T) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, L.lim z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂L.νx.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂L.νx.toJordanDecomposition.negPart) +
          ∫ t in (0 : ℝ)..T, (f_d t * ζ (t, 1) - f_c t * ζ (t, 0)))
    {φ_k : ℕ → SpaceTime → ℝ} {φ : SpaceTime → ℝ}
    (hφ_k : ∀ k, ContinuousOn (φ_k k) (closedRect T)) (hφ : ContinuousOn φ (closedRect T))
    (hunif : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ z ∈ closedRect T, |φ_k k z - φ z| ≤ δ) :
    Integrable φ L.νx.toJordanDecomposition.posPart ∧
      Integrable φ L.νx.toJordanDecomposition.negPart ∧
      Tendsto (fun k => ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        φ_k k z * Wx hT q (ψ (L.phi k)) z) atTop
        (𝓝 (integralSigned L.νx φ - ∫ t in (0 : ℝ)..T, (f_d t * φ (t, 1) - f_c t * φ (t, 0)))) := by
  obtain ⟨-, hp, hn, -, ht⟩ := tendsto_integral_mul_deriv_x_of_zero_trace hT
    (zero_lt_one : (0 : ℝ) < 1) L.integrableOn_lim L.carried_x hfc hfd hgreen
    (f_k := fun k => Wv hT q (ψ (L.phi k))) (h_k := fun k => Wx hT q (ψ (L.phi k)))
    (fun k => (compact_integrableOn hT (ψ (L.phi k))).1)
    (fun k => (compact_integrableOn hT (ψ (L.phi k))).2.2) L.ibp_x L.tendsto_L1 L.Wx_le
    hφ_k hφ hunif
  exact ⟨hp, hn, by unfold integralSigned; exact ht⟩

end Pairings

/-! ## 5. Step 6: the regularizer -/

section Regularizer

variable {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] {κ : ℝ} {ε : ℕ → ℝ}

/-- `η̃ ∈ S⁺` as an element of `W`: its value is `η̃` almost everywhere. -/
theorem minty_toW_ae_v (hT : 0 < T) {η : SpaceTime → ℝ} (hη : η ∈ SPlus T m₀ mT) :
    (Wv hT q (SPlus.toW hT (ENNReal.ofReal q) hη) : SpaceTime → ℝ) =ᵐ[rectMeasure 0 T 0 1] η :=
  MemLp.coeFn_toLp (memLp_of_continuousOn hη.1.continuousOn (ENNReal.ofReal q))

/-- Its `t`-derivative is `η̃_t` almost everywhere. -/
theorem minty_toW_ae_t (hT : 0 < T) {η : SpaceTime → ℝ} (hη : η ∈ SPlus T m₀ mT) :
    (Wt hT q (SPlus.toW hT (ENNReal.ofReal q) hη) : SpaceTime → ℝ) =ᵐ[rectMeasure 0 T 0 1]
      partialT T η := by
  have hc : ContinuousOn (partialT T η) (closedRect T) :=
    (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hη.1).1
  exact MemLp.coeFn_toLp (memLp_of_continuousOn hc (ENNReal.ofReal q))

/-- Its `x`-derivative is `η̃_x` almost everywhere. -/
theorem minty_toW_ae_x (hT : 0 < T) {η : SpaceTime → ℝ} (hη : η ∈ SPlus T m₀ mT) :
    (Wx hT q (SPlus.toW hT (ENNReal.ofReal q) hη) : SpaceTime → ℝ) =ᵐ[rectMeasure 0 T 0 1]
      partialX T η := by
  have hc : ContinuousOn (partialX T η) (closedRect T) :=
    (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hη.1).2
  exact MemLp.coeFn_toLp (memLp_of_continuousOn hc (ENNReal.ofReal q))

theorem minty_continuousOn_pow {u : SpaceTime → ℝ} (hq2 : 2 ≤ q)
    (hu : ContinuousOn u (closedRect T)) :
    ContinuousOn (fun z => |u z| ^ (q - 2) * u z) (closedRect T) :=
  (((Real.continuous_rpow_const (by linarith : 0 ≤ q - 2)).comp
    continuous_abs).comp_continuousOn hu).mul hu

/-- Step 6 (line 1466): the regularizer pairings `R(η̃)(ψ^ε)` are bounded, uniformly along the
subsequence, because `ψ^ε`, `ψ^ε_t`, `ψ^ε_x` are bounded in `L¹` and `|η̃|^{q-2} η̃`,
`|η̃_t|^{q-2} η̃_t`, `|η̃_x|^{q-2} η̃_x` are continuous on the closed rectangle. -/
theorem minty_reg_bound (hT : 0 < T) (hq1 : 1 < q) (hq2 : 2 ≤ q)
    {ψ : ℕ → W hT (ENNReal.ofReal q)} (L : CompactnessLimit T hT q m₀ mT ε ψ κ)
    {η : SpaceTime → ℝ} (hη : η ∈ SPlus T m₀ mT) :
    ∃ B : ℝ, ∀ k, |RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq1
      (SPlus.toW hT (ENNReal.ofReal q) hη) (ψ (L.phi k))| ≤ B := by
  have hηt : ContinuousOn (partialT T η) (closedRect T) :=
    (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hη.1).1
  have hηx : ContinuousOn (partialX T η) (closedRect T) :=
    (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hη.1).2
  obtain ⟨B1, hB1, hB1'⟩ := minty_coeff_bound (minty_continuousOn_pow hq2 hη.1.continuousOn)
  obtain ⟨B2, hB2, hB2'⟩ := minty_coeff_bound (minty_continuousOn_pow hq2 hηt)
  obtain ⟨B3, hB3, hB3'⟩ := minty_coeff_bound (minty_continuousOn_pow hq2 hηx)
  refine ⟨B1 * L.C + B2 * L.C + B3 * L.C, fun k => ?_⟩
  set w := SPlus.toW hT (ENNReal.ofReal q) hη with hw
  have key : RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq1 w
      (ψ (L.phi k)) =
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        |Wv hT q w z| ^ (q - 2) * Wv hT q w z * Wv hT q (ψ (L.phi k)) z) +
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        |Wt hT q w z| ^ (q - 2) * Wt hT q w z * Wt hT q (ψ (L.phi k)) z) +
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        |Wx hT q w z| ^ (q - 2) * Wx hT q w z * Wx hT q (ψ (L.phi k)) z) :=
    RectW1p0.regularizer_apply hq1 w (ψ (L.phi k))
  have e1 : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        |Wv hT q w z| ^ (q - 2) * Wv hT q w z * Wv hT q (ψ (L.phi k)) z) =
      ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        (|η z| ^ (q - 2) * η z) * Wv hT q (ψ (L.phi k)) z :=
    integral_congr_ae (by filter_upwards [minty_toW_ae_v (q := q) hT hη] with z hz; rw [hz])
  have e2 : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        |Wt hT q w z| ^ (q - 2) * Wt hT q w z * Wt hT q (ψ (L.phi k)) z) =
      ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        (|partialT T η z| ^ (q - 2) * partialT T η z) * Wt hT q (ψ (L.phi k)) z :=
    integral_congr_ae (by filter_upwards [minty_toW_ae_t (q := q) hT hη] with z hz; rw [hz])
  have e3 : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        |Wx hT q w z| ^ (q - 2) * Wx hT q w z * Wx hT q (ψ (L.phi k)) z) =
      ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        (|partialX T η z| ^ (q - 2) * partialX T η z) * Wx hT q (ψ (L.phi k)) z :=
    integral_congr_ae (by filter_upwards [minty_toW_ae_x (q := q) hT hη] with z hz; rw [hz])
  have i1 := hB1' (Wv hT q (ψ (L.phi k))) L.C (compact_integrableOn hT (ψ (L.phi k))).1
    (L.Wv_le k)
  have i2 := hB2' (Wt hT q (ψ (L.phi k))) L.C (compact_integrableOn hT (ψ (L.phi k))).2.1
    (L.Wt_le k)
  have i3 := hB3' (Wx hT q (ψ (L.phi k))) L.C (compact_integrableOn hT (ψ (L.phi k))).2.2
    (L.Wx_le k)
  rw [key, e1, e2, e3]
  calc _ ≤ |∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        (|η z| ^ (q - 2) * η z) * Wv hT q (ψ (L.phi k)) z| +
      |∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        (|partialT T η z| ^ (q - 2) * partialT T η z) * Wt hT q (ψ (L.phi k)) z| +
      |∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        (|partialX T η z| ^ (q - 2) * partialX T η z) * Wx hT q (ψ (L.phi k)) z| :=
      abs_add_three _ _ _
    _ ≤ _ := by linarith

/-- Step 6: `ε_k R(η̃)(ψ^{ε_k}) → 0`. -/
theorem minty_reg_tendsto (hT : 0 < T) (hq1 : 1 < q) (hq2 : 2 ≤ q)
    {ψ : ℕ → W hT (ENNReal.ofReal q)} (L : CompactnessLimit T hT q m₀ mT ε ψ κ)
    {η : SpaceTime → ℝ} (hη : η ∈ SPlus T m₀ mT) :
    Tendsto (fun k => ε (L.phi k) *
      RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq1
        (SPlus.toW hT (ENNReal.ofReal q) hη) (ψ (L.phi k))) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := minty_reg_bound hT hq1 hq2 L hη
  refine squeeze_zero_norm (fun k => ?_) (by simpa using L.eps_tendsto.mul_const B)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (L.eps_pos k)]
  exact mul_le_mul_of_nonneg_left (hB k) (L.eps_pos k).le

end Regularizer

end Limits

end RankingMFPChallenge.Existence
end
