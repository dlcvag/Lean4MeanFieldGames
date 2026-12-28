/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.Spec.Definitions

/-!
# Instances shared by the paper's files

Two instances that were previously declared in several files, now declared once:

* `boxMeasure_isFinite`: the Lebesgue measure of the open box is finite;
* `spaceTime_volume_isAddHaar`: Lebesgue measure on `ℝ × ℝᴺ` is an additive Haar measure (the
  instance search does not see through `Measure.volume_eq_prod`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace GomesRicciardiChallenge

variable {N : ℕ}

instance boxMeasure_isFinite (a b : Point N) : IsFiniteMeasure (boxMeasure a b) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt
      (measure_mono (Set.pi_mono fun _ _ => Ioo_subset_Icc_self : boxOpen a b ⊆ boxClosed a b))
      (isCompact_univ_pi fun _ => isCompact_Icc : IsCompact (boxClosed a b)).measure_lt_top⟩

instance spaceTime_volume_isAddHaar : (volume : Measure (SpaceTime N)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

end GomesRicciardiChallenge
