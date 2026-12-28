/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.CollarReflectionDeriv
import AnalysisBase.Sobolev.DiffeoPullback

/-!
# The reflection of a `C²` domain is a `C¹` diffeomorphism of the collar

With `h : C2Collar Ω δ U` and `R = collarReflection Ω`:

* `C2Collar.c1DiffeoOn_strip`: `C1DiffeoOn R {|d| < ε} {|d| < ε}` for `ε ≤ δ`;
* `C2Collar.c1DiffeoOn_outer_inner`: `C1DiffeoOn R {-ε < d < 0} {0 < d < ε}`: the outer strip
  (outside `closure Ω`) onto the inner strip (inside `Ω`);
* `C2Collar.c1DiffeoOn_inner_outer`: the reverse.

The constants needed to pull back Sobolev functions are explicit in `CollarReflectionDeriv`:
with `‖D(∇d)‖ ≤ M` on the collar, `‖DR(x)‖ ≤ 1 + 2 ε M` and
`(1 + 2 ε M)⁻¹ ^ dim E ≤ |det DR(x)|` on `{|d| < ε}`
(`C2Collar.norm_fderiv_collarReflection_le`, `C2Collar.le_abs_det_fderiv_collarReflection`), and `R`
is `(1 + 2 ε M)`-Lipschitz on convex subsets of the strip
(`C2Collar.norm_collarReflection_sub_le`).
-/

namespace AnalysisBase.Domains

open Set Metric AnalysisBase.Sobolev.OpenWeak

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {δ : ℝ} {U : Set E}

/-- Any open subset `P` of the open strip is mapped by `R` diffeomorphically onto `R '' P`. -/
theorem C2Collar.c1DiffeoOn_of_subset (h : C2Collar Ω δ U) {P : Set E} (hP : IsOpen P)
    (hPδ : ∀ x ∈ P, |signedDist Ω x| < δ) :
    C1DiffeoOn (collarReflection Ω) P (collarReflection Ω '' P) where
  isOpen_source := hP
  contDiffOn := h.contDiffOn_collarReflection.mono fun x hx => h.collar_subset (hPδ x hx).le
  injOn := by
    intro x hx y hy hxy
    have := congrArg (collarReflection Ω) hxy
    rwa [h.collarReflection_collarReflection (hPδ x hx).le,
      h.collarReflection_collarReflection (hPδ y hy).le] at this
  image_eq := rfl
  det_ne_zero := fun x hx => h.det_fderiv_collarReflection_ne_zero (hPδ x hx)

/-- **`R` is a `C¹` diffeomorphism of the open strip `{|d| < ε}` onto itself.** -/
theorem C2Collar.c1DiffeoOn_strip (h : C2Collar Ω δ U) {ε : ℝ} (hε : ε ≤ δ) :
    C1DiffeoOn (collarReflection Ω) {x | |signedDist Ω x| < ε} {x | |signedDist Ω x| < ε} := by
  have hopen : IsOpen {x | |signedDist Ω x| < ε} :=
    isOpen_lt ((signedDist_lipschitz Ω).continuous.abs) continuous_const
  have := h.c1DiffeoOn_of_subset hopen (fun x hx => lt_of_lt_of_le hx hε)
  have himg : collarReflection Ω '' {x | |signedDist Ω x| < ε} = {x | |signedDist Ω x| < ε} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change |signedDist Ω (collarReflection Ω x)| < ε
      rw [h.signedDist_collarReflection (le_of_lt (lt_of_lt_of_le hx hε)), abs_neg]; exact hx
    · intro hy
      have hyδ : |signedDist Ω y| ≤ δ := le_of_lt (lt_of_lt_of_le hy hε)
      refine ⟨collarReflection Ω y, ?_, h.collarReflection_collarReflection hyδ⟩
      change |signedDist Ω (collarReflection Ω y)| < ε
      rw [h.signedDist_collarReflection hyδ, abs_neg]; exact hy
  rwa [himg] at this

/-- **Outer strip to inner strip.**  For `0 < ε ≤ δ`, `R` is a `C¹` diffeomorphism of
`{-ε < d < 0}` onto `{0 < d < ε}`. -/
theorem C2Collar.c1DiffeoOn_outer_inner (h : C2Collar Ω δ U) {ε : ℝ} (hε : ε ≤ δ) :
    C1DiffeoOn (collarReflection Ω) {x | -ε < signedDist Ω x ∧ signedDist Ω x < 0}
      {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε} := by
  have hc := (signedDist_lipschitz Ω).continuous
  have hopen : IsOpen {x | -ε < signedDist Ω x ∧ signedDist Ω x < 0} :=
    (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hδ := h.delta_pos
  have hlt : ∀ x : E, -ε < signedDist Ω x → signedDist Ω x < 0 → |signedDist Ω x| < δ := by
    intro x h1 h2
    rw [abs_lt]; constructor <;> linarith
  have := h.c1DiffeoOn_of_subset hopen (fun x hx => hlt x hx.1 hx.2)
  have himg : collarReflection Ω '' {x | -ε < signedDist Ω x ∧ signedDist Ω x < 0} =
      {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxδ : |signedDist Ω x| ≤ δ := (hlt x hx.1 hx.2).le
      change 0 < signedDist Ω (collarReflection Ω x) ∧ signedDist Ω (collarReflection Ω x) < ε
      rw [h.signedDist_collarReflection hxδ]
      constructor <;> linarith [hx.1, hx.2]
    · intro hy
      have hyδ : |signedDist Ω y| ≤ δ := by
        rw [abs_of_pos hy.1]; linarith [hy.2]
      refine ⟨collarReflection Ω y, ?_, h.collarReflection_collarReflection hyδ⟩
      change -ε < signedDist Ω (collarReflection Ω y) ∧ signedDist Ω (collarReflection Ω y) < 0
      rw [h.signedDist_collarReflection hyδ]
      constructor <;> linarith [hy.1, hy.2]
  rwa [himg] at this

/-- **Inner strip to outer strip.**  For `0 < ε ≤ δ`, `R` is a `C¹` diffeomorphism of
`{0 < d < ε}` onto `{-ε < d < 0}`. -/
theorem C2Collar.c1DiffeoOn_inner_outer (h : C2Collar Ω δ U) {ε : ℝ} (hε : ε ≤ δ) :
    C1DiffeoOn (collarReflection Ω) {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε}
      {x | -ε < signedDist Ω x ∧ signedDist Ω x < 0} := by
  have hc := (signedDist_lipschitz Ω).continuous
  have hopen : IsOpen {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε} :=
    (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hδ := h.delta_pos
  have hlt : ∀ x : E, 0 < signedDist Ω x → signedDist Ω x < ε → |signedDist Ω x| < δ := by
    intro x h1 h2
    rw [abs_lt]; constructor <;> linarith
  have := h.c1DiffeoOn_of_subset hopen (fun x hx => hlt x hx.1 hx.2)
  rwa [(h.bijOn_collarReflection hε).image_eq] at this

end AnalysisBase.Domains
