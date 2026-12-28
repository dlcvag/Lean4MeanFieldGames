/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Sobolev.CylinderPeriodicExtension
import AnalysisBase.Domains.PeriodicConvolution

/-!
# The two lattice-vector definitions agree

`CylinderPeriodicExtension.lat` and `PeriodicYoung.shift` both send an integer multi-index `k` to
the vector `(k i)ᵢ` of `EuclideanSpace ℝ (Fin d)`. `shift` is a named target in the challenge
`PeriodicConvolution`, so neither is renamed; this file records that they are equal.

* `AnalysisBase.Sobolev.CylinderPeriodicExtension.lat_eq_shift`
-/

namespace AnalysisBase.Sobolev.CylinderPeriodicExtension

/-- `lat k` and `PeriodicYoung.shift k` are the same vector. -/
theorem lat_eq_shift {d : ℕ} (k : Fin d → ℤ) :
    lat k = AnalysisBase.Domains.PeriodicYoung.shift k := rfl

end AnalysisBase.Sobolev.CylinderPeriodicExtension
