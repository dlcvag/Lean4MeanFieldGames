/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityLipschitzExt
import Papers.GomesRicciardi2026.Instances

/-!
# The pairing `⟨m(t), φ⟩` by formula (`defmt`, 994) and its basic properties

Record: `docs/proposals/GR-SLICES.md`. The paper obtains the time slice `m(t)` as a
distribution through a normal-trace theorem for divergence-free fields (`gap:normal-trace`). Here
(design note, question 6, recommendation (a)) the pairing is *defined* by the formula the paper's
formula `defmt` gives for time-independent tests:

`⟨m(t), φ⟩ = ∫_{Q_t} w·∇φ + ∫_Ω φ m₀ + ∫_{(0,t)×∂Ω} j φ`.

New definitions, internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28):
`slicePairing`, `lipDt`, `lipDx`.

* `slicePairing`: the pairing; `slicePairing_top` says that at `t = T` it is `terminalPairing`;
* measure identities for the truncated cylinders `Q_t` and `(0,t) × ∂Ω`;
* the toolkit for globally Lipschitz functions: `fderiv` bounds, measurability, integrability of
  the integrands against `L¹` data, a.e. differentiability of the space section.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ}

/-! ### The pairing -/

/-- **The pairing `⟨m(t), φ⟩`** (`defmt`, 994): the value on a test `φ` of the time slice `m(t)`,
by the formula the continuity equation gives,
`∫_{Q_t} w·∇φ + ∫_Ω φ m₀ + ∫_{(0,t)×∂Ω} j φ`. -/
def slicePairing (a b : Point N) (m0 : Point N → ℝ) (j : SpaceTime N → ℝ)
    (w : SpaceTime N → Point N) (t : ℝ) (φ : Point N → ℝ) : ℝ :=
  (∫ z, (w z ⬝ gradField φ z.2) ∂(cylMeasure a b t))
    + (∫ x, φ x * m0 x ∂(boxMeasure a b))
    + ∫ z, j z * φ z.2 ∂(lateralMeasure a b t)

/-- At `t = T` the pairing is the challenge's `terminalPairing`. -/
theorem slicePairing_top (w : SpaceTime N → Point N) (uT : Point N → ℝ) :
    slicePairing a b m0 j w T uT = terminalPairing a b T m0 j uT w := rfl

/-! ### Truncated cylinders -/

theorem cylMeasure_eq_volume_prod (a b : Point N) (T : ℝ) :
    cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) := by
  unfold cylMeasure cylinder boxMeasure
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

theorem cylinder_mono (a b : Point N) {s t : ℝ} (h : s ≤ t) : cylinder a b s ⊆ cylinder a b t :=
  Set.prod_mono (Ioo_subset_Ioo_right h) subset_rfl

theorem closedCylinder_mono (a b : Point N) {s t : ℝ} (h : s ≤ t) :
    closedCylinder a b s ⊆ closedCylinder a b t :=
  Set.prod_mono (Icc_subset_Icc_right h) subset_rfl

theorem cylMeasure_mono (a b : Point N) {s t : ℝ} (h : s ≤ t) :
    cylMeasure a b s ≤ cylMeasure a b t :=
  Measure.restrict_mono (cylinder_mono a b h) le_rfl

theorem lateralMeasure_mono (a b : Point N) {s t : ℝ} (h : s ≤ t) :
    lateralMeasure a b s ≤ lateralMeasure a b t :=
  Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right h) le_rfl) le_rfl

theorem cylMeasure_restrict_lt (a b : Point N) {t T : ℝ} (ht : t ≤ T) :
    (cylMeasure a b T).restrict {z | z.1 < t} = cylMeasure a b t := by
  unfold cylMeasure
  rw [Measure.restrict_restrict (measurableSet_lt measurable_fst measurable_const)]
  congr 1
  ext z
  simp only [cylinder, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioo]
  constructor
  · rintro ⟨h1, ⟨h2, _⟩, h3⟩
    exact ⟨⟨h2, h1⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h2, ⟨h1, lt_of_lt_of_le h2 ht⟩, h3⟩

theorem lateralMeasure_restrict_lt (a b : Point N) {t T : ℝ} (ht : t ≤ T) :
    (lateralMeasure a b T).restrict {z | z.1 < t} = lateralMeasure a b t := by
  have hset : {z : SpaceTime N | z.1 < t} = Iio t ×ˢ (univ : Set (Point N)) := by
    ext z; simp
  unfold lateralMeasure
  rw [hset, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict measurableSet_Iio]
  congr 2
  ext s
  simp only [mem_inter_iff, mem_Iio, mem_Ioo]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_lt_of_le h2 ht⟩

theorem cylMeasure_zero (a b : Point N) : cylMeasure a b 0 = 0 := by
  simp [cylMeasure, cylinder]

theorem lateralMeasure_zero (a b : Point N) : lateralMeasure a b 0 = 0 := by
  simp [lateralMeasure]

/-! ### Globally Lipschitz functions: derivatives -/

/-- `∂_t g`. -/
def lipDt (g : SpaceTime N → ℝ) (z : SpaceTime N) : ℝ := fderiv ℝ g z (1, 0)

/-- `∇_x g` (the space-time function's gradient in the space variables). -/
def lipDx (g : SpaceTime N → ℝ) (z : SpaceTime N) : Point N :=
  fun i => fderiv ℝ g z (0, Pi.single i 1)

theorem norm_single_le_one' (i : Fin N) : ‖(Pi.single i (1 : ℝ) : Point N)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  by_cases h : k = i <;> simp [h]

section Lip

variable {K : ℝ≥0}

theorem abs_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    (hg : LipschitzWith K g) (z v : E) : |fderiv ℝ g z v| ≤ K * ‖v‖ := by
  have h1 := norm_fderiv_le_of_lipschitz ℝ hg (x₀ := z)
  calc |fderiv ℝ g z v| = ‖fderiv ℝ g z v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ g z‖ * ‖v‖ := (fderiv ℝ g z).le_opNorm v
    _ ≤ K * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

theorem abs_lipDt_le {g : SpaceTime N → ℝ} (hg : LipschitzWith K g) (z : SpaceTime N) :
    |lipDt g z| ≤ K :=
  (abs_fderiv_le hg z (1, 0)).trans (by
    calc (K : ℝ) * ‖((1, 0) : SpaceTime N)‖ ≤ K * 1 :=
          mul_le_mul_of_nonneg_left norm_time_unit_le K.coe_nonneg
      _ = K := mul_one _)

theorem abs_lipDx_le {g : SpaceTime N → ℝ} (hg : LipschitzWith K g) (z : SpaceTime N) (i : Fin N) :
    |lipDx g z i| ≤ K :=
  (abs_fderiv_le hg z _).trans (by
    calc (K : ℝ) * ‖((0, Pi.single i 1) : SpaceTime N)‖ ≤ K * 1 :=
          mul_le_mul_of_nonneg_left (norm_unit_le i) K.coe_nonneg
      _ = K := mul_one _)

theorem abs_gradField_le {ψ : Point N → ℝ} (hψ : LipschitzWith K ψ) (x : Point N) (i : Fin N) :
    |gradField ψ x i| ≤ K :=
  (abs_fderiv_le hψ x _).trans (by
    calc (K : ℝ) * ‖(Pi.single i (1 : ℝ) : Point N)‖ ≤ K * 1 :=
          mul_le_mul_of_nonneg_left (norm_single_le_one' i) K.coe_nonneg
      _ = K := mul_one _)

theorem measurable_lipDt (g : SpaceTime N → ℝ) : Measurable (lipDt g) :=
  measurable_fderiv_apply_const ℝ g _

theorem measurable_lipDx (g : SpaceTime N → ℝ) (i : Fin N) : Measurable fun z => lipDx g z i :=
  measurable_fderiv_apply_const ℝ g _

theorem measurable_gradField (ψ : Point N → ℝ) (i : Fin N) : Measurable fun x => gradField ψ x i :=
  measurable_fderiv_apply_const ℝ ψ _

/-- Integrable function times a bounded measurable one. -/
theorem integrable_mul_lipDt {μ : Measure (SpaceTime N)} {g : SpaceTime N → ℝ}
    (hg : LipschitzWith K g) {m : SpaceTime N → ℝ} (hm : Integrable m μ) :
    Integrable (fun z => m z * lipDt g z) μ :=
  hm.mul_bdd (c := K) (measurable_lipDt g).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_lipDt_le hg z)

theorem integrable_dot {μ : Measure (SpaceTime N)} {w : SpaceTime N → Point N}
    (hw : ∀ i, Integrable (fun z => w z i) μ) {h : SpaceTime N → Point N}
    (hh : ∀ i, Measurable fun z => h z i) {L : ℝ} (hb : ∀ z i, |h z i| ≤ L) :
    Integrable (fun z => w z ⬝ h z) μ := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun i _ => (hw i).mul_bdd (c := L) (hh i).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z i)

theorem integrable_dot_lipDx {μ : Measure (SpaceTime N)} {w : SpaceTime N → Point N}
    (hw : ∀ i, Integrable (fun z => w z i) μ) {g : SpaceTime N → ℝ} (hg : LipschitzWith K g) :
    Integrable (fun z => w z ⬝ lipDx g z) μ :=
  integrable_dot hw (measurable_lipDx g) (L := K) (abs_lipDx_le hg)

theorem integrable_dot_gradField {μ : Measure (SpaceTime N)} {w : SpaceTime N → Point N}
    (hw : ∀ i, Integrable (fun z => w z i) μ) {ψ : Point N → ℝ} (hψ : LipschitzWith K ψ) :
    Integrable (fun z => w z ⬝ gradField ψ z.2) μ :=
  integrable_dot hw (fun i => (measurable_gradField ψ i).comp measurable_snd) (L := K)
    (fun z i => abs_gradField_le hψ z.2 i)

/-- Rademacher in the space variable, lifted to space-time. -/
theorem ae_differentiableAt_snd {ψ : Point N → ℝ} (hψ : LipschitzWith K ψ) :
    ∀ᵐ z ∂(volume : Measure (SpaceTime N)), DifferentiableAt ℝ ψ z.2 := by
  have h1 : ∀ᵐ x ∂(volume : Measure (Point N)), DifferentiableAt ℝ ψ x := hψ.ae_differentiableAt
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Point N)))).ae h1
  exact h2

/-- Rademacher in space-time. -/
theorem ae_differentiableAt_lip {g : SpaceTime N → ℝ} (hg : LipschitzWith K g) :
    ∀ᵐ z ∂(volume : Measure (SpaceTime N)), DifferentiableAt ℝ g z := hg.ae_differentiableAt

end Lip

end GomesRicciardiChallenge
end
