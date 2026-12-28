/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Challenge: compactness of BV functions on boxes and open sets

Local L¹ compactness under a global BV bound on an arbitrary open set, and global
L¹ compactness on an open coordinate box, both with lower semicontinuity of variation.
The box result specializes Evans–Gariepy, revised edition, §5.2.3, Theorem 5.5, p. 203;
the variation bound corresponds to §5.2.1, Theorem 5.2, p. 199.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- A global uniform BV bound on an open set gives a subsequence converging in L¹ on
every compact subset to a BV limit, with lower semicontinuity of variation. -/
theorem bv_local_compactness {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : ℕ → E d → ℝ} (hu : ∀ k, MemBV Ω (u k))
    (hbound : (⨆ k, (eLpNorm (u k) 1 (volume.restrict Ω) + variation Ω (u k))) < ⊤) :
    ∃ (v : E d → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      MemBV Ω v ∧
      (∀ K ⊆ Ω, IsCompact K →
        Tendsto (fun k => eLpNorm (u (φ k) - v) 1 (volume.restrict K)) atTop (𝓝 0)) ∧
      variation Ω v ≤ Filter.liminf (fun k => variation Ω (u (φ k))) atTop := by
  sorry

/-- A uniform BV bound on an open coordinate box gives a subsequence converging in L¹
on the whole box to a BV limit, with lower semicontinuity of variation. -/
theorem bv_box_compactness {d : ℕ} {a b : E d}
    {u : ℕ → E d → ℝ}
    (hu : ∀ k, MemBV {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} (u k))
    (hbound : (⨆ k, (eLpNorm (u k) 1
      (volume.restrict {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)}) +
      variation {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} (u k))) < ⊤) :
    ∃ (v : E d → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      MemBV {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} v ∧
      Tendsto (fun k => eLpNorm (u (φ k) - v) 1
        (volume.restrict {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)})) atTop (𝓝 0) ∧
      variation {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} v ≤
        Filter.liminf (fun k =>
          variation {x : E d | ∀ i, x i ∈ Set.Ioo (a i) (b i)} (u (φ k))) atTop := by
  sorry

end AnalysisBase.BoundedVariation
