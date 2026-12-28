/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Conjugate
import AnalysisBase.Convex.Biconjugation
import AnalysisBase.Convex.Perspective

/-!
# The conjugate of the density–flux action

The pointwise formula behind the duality theorem of Gomes–Ricciardi (paper lines 1255–1260).
For `g(a, b) = F*(-a + H(b))`, the conjugate of `g` at `(-m, -w)` equals `F(m) + P_L(m, w)`,
where `P_L` is the perspective of `L(v) = H*(-v)`. The proof substitutes `s = -a + H(b)`,
splits the supremum into a density part (Fenchel–Moreau for `F`) and a flux part, and evaluates
the flux part by cases on the sign of `m`.

## Main results

* `AnalysisBase.Convex.iSup_prod_coe_add`: the supremum of a sum of functions of independent
  variables, as an extended-real sum.
* `AnalysisBase.Convex.conjugate_hamiltonian_composition`: the pointwise formula.
-/

open Set Filter Topology

namespace AnalysisBase.Convex

/-- Translating a real-valued family by a constant translates its extended supremum. -/
theorem iSup_coe_add_const {ι : Type*} [Nonempty ι] (f : ι → ℝ) (c : ℝ) :
    ⨆ i, ((f i + c : ℝ) : EReal) = (⨆ i, (f i : EReal)) + (c : EReal) := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [EReal.coe_add]
    exact add_le_add (le_iSup (fun i => (f i : EReal)) i) le_rfl
  · have : (⨆ i, (f i : EReal)) ≤ (⨆ i, ((f i + c : ℝ) : EReal)) - (c : EReal) := by
      refine iSup_le fun i => ?_
      rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c)),
        ← EReal.coe_add]
      exact le_iSup (fun i => ((f i + c : ℝ) : EReal)) i
    exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot c))
      (Or.inl (EReal.coe_ne_top c))).mp this

theorem iSup_coe_ne_bot {ι : Type*} [Nonempty ι] (f : ι → ℝ) : (⨆ i, (f i : EReal)) ≠ ⊥ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_iSup (fun i => (f i : EReal)) i)

/-- Adding an extended-real constant (not `⊥`) to each member of a real-valued family. -/
theorem iSup_coe_add_ereal {ι : Type*} [Nonempty ι] (A : ι → ℝ) (S : EReal) (hS : S ≠ ⊥) :
    ⨆ i, ((A i : EReal) + S) = (⨆ i, (A i : EReal)) + S := by
  induction S using EReal.rec with
  | bot => exact absurd rfl hS
  | top =>
    simp only [EReal.coe_add_top]
    rw [EReal.add_top_of_ne_bot (iSup_coe_ne_bot A), iSup_const]
  | coe c =>
    simp only [← EReal.coe_add]
    exact iSup_coe_add_const A c

/-- The extended supremum of a sum of real functions of independent variables. -/
theorem iSup_prod_coe_add {ι κ : Type*} [Nonempty ι] [Nonempty κ] (A : ι → ℝ) (B : κ → ℝ) :
    ⨆ x : ι × κ, ((A x.1 + B x.2 : ℝ) : EReal) =
      (⨆ i, (A i : EReal)) + ⨆ k, (B k : EReal) := by
  rw [iSup_prod]
  have h1 : ∀ i, ⨆ k, ((A i + B k : ℝ) : EReal) = (A i : EReal) + ⨆ k, (B k : EReal) := by
    intro i
    calc ⨆ k, ((A i + B k : ℝ) : EReal) = ⨆ k, ((B k + A i : ℝ) : EReal) := by
          simp only [add_comm]
      _ = (⨆ k, (B k : EReal)) + (A i : EReal) := iSup_coe_add_const B (A i)
      _ = _ := add_comm _ _
  simp only [h1]
  exact iSup_coe_add_ereal A _ (iSup_coe_ne_bot B)

/-- A real-valued family with real supremum `r` has extended supremum `r`. -/
theorem iSup_coe_eq_of_bounds {ι : Type*} (f : ι → ℝ) (r : ℝ) (h1 : ∀ i, f i ≤ r)
    (h2 : ∀ c < r, ∃ i, c < f i) : ⨆ i, (f i : EReal) = r := by
  refine le_antisymm (iSup_le fun i => EReal.coe_le_coe_iff.mpr (h1 i)) ?_
  refine le_of_forall_lt fun c hc => ?_
  induction c using EReal.rec with
  | bot =>
    obtain ⟨i, _⟩ := h2 (r - 1) (by linarith)
    exact lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup (fun i => (f i : EReal)) i)
  | top => exact absurd hc (not_lt_of_ge le_top)
  | coe c' =>
    obtain ⟨i, hi⟩ := h2 c' (EReal.coe_lt_coe_iff.mp hc)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hi) (le_iSup (fun i => (f i : EReal)) i)

/-- Fenchel–Moreau on the line, with the dual parametrized by its slope. -/
theorem iSup_slope_conjugate (F : ℝ → EReal) (hF : IsProper F)
    (hc : ConvexOn ℝ {m | F m < ⊤} (fun m => (F m).toReal)) (hl : LowerSemicontinuous F)
    (m : ℝ) :
    ⨆ s : ℝ, (((s * m : ℝ) : EReal) - conjugate F (s • ContinuousLinearMap.id ℝ ℝ)) = F m := by
  refine Eq.trans ?_ (fenchel_moreau F hF hc hl m)
  have hsurj : Function.Surjective (fun s : ℝ => s • ContinuousLinearMap.id ℝ ℝ) := by
    intro p
    refine ⟨p 1, ?_⟩
    refine ContinuousLinearMap.ext_ring ?_
    simp
  rw [conjugate, ← hsurj.iSup_comp]
  congr 1 with s

theorem isProper_coe_real {E : Type*} (H : E → ℝ) [Zero E] : IsProper (fun z => (H z : EReal)) :=
  ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

section Flux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The flux part of the conjugate at positive density. -/
theorem iSup_flux_of_pos [CompleteSpace E] (H : E → ℝ)
    (hHstar : ∀ p : StrongDual ℝ E, conjugate (fun z => (H z : EReal)) p < ⊤)
    {m : ℝ} (hm : 0 < m) (w : E) :
    ⨆ b, ((-m * H b - inner ℝ w b : ℝ) : EReal) =
      perspective (fun q => (conjugate (fun z => (H z : EReal))
        (InnerProductSpace.toDual ℝ E (-q))).toReal) (m, w) := by
  set p : StrongDual ℝ E := InnerProductSpace.toDual ℝ E (-(m⁻¹ • w)) with hp
  set r₀ : ℝ := (conjugate (fun z => (H z : EReal)) p).toReal with hr₀
  have hr : conjugate (fun z => (H z : EReal)) p = (r₀ : EReal) :=
    (EReal.coe_toReal (hHstar p).ne (conjugate_ne_bot _ (isProper_coe_real H) p)).symm
  have hB : ∀ b, -m * H b - inner ℝ w b = m * (p b - H b) := by
    intro b
    simp only [hp, InnerProductSpace.toDual_apply_apply, inner_neg_left, real_inner_smul_left]
    field_simp
    ring
  rw [perspective_of_pos _ hm]
  have : ⨆ b, ((-m * H b - inner ℝ w b : ℝ) : EReal) = ((m * r₀ : ℝ) : EReal) := by
    refine iSup_coe_eq_of_bounds _ _ (fun b => ?_) (fun c hc => ?_)
    · rw [hB]
      refine mul_le_mul_of_nonneg_left ?_ hm.le
      have := le_iSup (fun x => (p x : EReal) - (H x : EReal)) b
      rw [← EReal.coe_sub, ← conjugate, hr, EReal.coe_le_coe_iff] at this
      exact this
    · have hc' : c / m < r₀ := by rwa [div_lt_iff₀ hm, mul_comm]
      have := lt_iSup_iff.mp (show ((c / m : ℝ) : EReal) < conjugate (fun z => (H z : EReal)) p
        from by rw [hr]; exact EReal.coe_lt_coe_iff.mpr hc')
      obtain ⟨b, hb⟩ := this
      refine ⟨b, ?_⟩
      rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, div_lt_iff₀ hm] at hb
      rw [hB]
      linarith
  rw [this]

/-- The flux part of the conjugate at zero density: `0` for zero flux and `⊤` otherwise. -/
theorem iSup_flux_of_zero (H : E → ℝ) (L : E → ℝ) (w : E) :
    ⨆ b, ((-0 * H b - inner ℝ w b : ℝ) : EReal) = perspective L (0, w) := by
  by_cases hw : w = 0
  · subst hw
    have : (0, (0 : E)) = (0 : ℝ × E) := rfl
    simp [this, perspective_zero]
  · rw [perspective_of_not_pos L (by simp) (fun h => hw (by simpa using congrArg Prod.snd h))]
    refine eq_top_iff.mpr (le_of_forall_lt fun c hc => ?_)
    induction c using EReal.rec with
    | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup
        (fun b => ((-0 * H b - inner ℝ w b : ℝ) : EReal)) 0)
    | top => exact absurd hc (lt_irrefl _)
    | coe c' =>
      have hn : 0 < ‖w‖ ^ 2 := by positivity
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) (le_iSup
        (fun b => ((-0 * H b - inner ℝ w b : ℝ) : EReal)) (-((|c'| + 1) / ‖w‖ ^ 2) • w))
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      have : -0 * H (-((|c'| + 1) / ‖w‖ ^ 2) • w) -
          -((|c'| + 1) / ‖w‖ ^ 2) * ‖w‖ ^ 2 = |c'| + 1 := by
        field_simp
        ring
      rw [this]
      linarith [le_abs_self c']

/-- The flux part of the conjugate is never `⊥`. -/
theorem iSup_flux_ne_bot (H : E → ℝ) (m : ℝ) (w : E) :
    (⨆ b, ((-m * H b - inner ℝ w b : ℝ) : EReal)) ≠ ⊥ :=
  iSup_coe_ne_bot (fun b => -m * H b - inner ℝ w b)

end Flux

section Composition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **The conjugate of the density–flux action** (paper lines 1255–1260). For a proper convex
lower semicontinuous `F` supported on `m ≥ 0` with finite conjugate `F*`, and any `H : E → ℝ`
with finite conjugate `H*`, the conjugate of `g(a, b) = F*(-a + H(b))` at `(-m, -w)` is
`F(m) + P_L(m, w)`, where `P_L` is the perspective (with the vacuum convention) of
`L(v) = H*(-v)`. It holds for every `(m, w)`: negative density and zero density with nonzero
flux give `⊤`. -/
theorem conjugate_hamiltonian_composition
    (F : ℝ → EReal) (hproper : IsProper F)
    (hFconv : ConvexOn ℝ {m | F m < ⊤} (fun m => (F m).toReal))
    (hFlsc : LowerSemicontinuous F) (hFneg : ∀ m < 0, F m = ⊤)
    (hFstar : ∀ s : ℝ, conjugate F (s • ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (H : E → ℝ)
    (hHstar : ∀ p : StrongDual ℝ E, conjugate (fun z => (H z : EReal)) p < ⊤)
    (m : ℝ) (w : E) :
    conjugate (fun z : ℝ × E => conjugate F ((-z.1 + H z.2) • ContinuousLinearMap.id ℝ ℝ))
      (((-m) • ContinuousLinearMap.fst ℝ ℝ E) +
        (InnerProductSpace.toDual ℝ E (-w)).comp (ContinuousLinearMap.snd ℝ ℝ E)) =
      F m + perspective (fun q => (conjugate (fun z => (H z : EReal))
        (InnerProductSpace.toDual ℝ E (-q))).toReal) (m, w) := by
  set φ : ℝ → ℝ := fun s => (conjugate F (s • ContinuousLinearMap.id ℝ ℝ)).toReal with hφdef
  have hφ : ∀ s, conjugate F (s • ContinuousLinearMap.id ℝ ℝ) = (φ s : EReal) := fun s =>
    (EReal.coe_toReal (hFstar s).ne (conjugate_ne_bot F hproper _)).symm
  -- the change of variables `s = -a + H b`
  let e : ℝ × E ≃ ℝ × E :=
    { toFun := fun z => (-z.1 + H z.2, z.2)
      invFun := fun y => (H y.2 - y.1, y.2)
      left_inv := fun z => by ext <;> simp
      right_inv := fun y => by ext <;> simp }
  set p : StrongDual ℝ (ℝ × E) := ((-m) • ContinuousLinearMap.fst ℝ ℝ E) +
    (InnerProductSpace.toDual ℝ E (-w)).comp (ContinuousLinearMap.snd ℝ ℝ E) with hp
  have hpz : ∀ z : ℝ × E, p z = -m * z.1 - inner ℝ w z.2 := by
    intro z
    simp [hp, InnerProductSpace.toDual_apply_apply]
    ring
  have hconj : conjugate (fun z : ℝ × E => conjugate F ((-z.1 + H z.2) •
      ContinuousLinearMap.id ℝ ℝ)) p =
      ⨆ x : ℝ × E, (((m * x.1 - φ x.1) + (-m * H x.2 - inner ℝ w x.2) : ℝ) : EReal) := by
    rw [conjugate]
    simp only [hφ]
    rw [← e.iSup_comp (g := fun y : ℝ × E =>
      (((m * y.1 - φ y.1) + (-m * H y.2 - inner ℝ w y.2) : ℝ) : EReal))]
    congr 1 with z
    rw [← EReal.coe_sub, hpz]
    congr 1
    simp only [e, Equiv.coe_fn_mk]
    ring
  rw [hconj, iSup_prod_coe_add (fun s => m * s - φ s) (fun b => -m * H b - inner ℝ w b)]
  have hF : ⨆ s : ℝ, ((m * s - φ s : ℝ) : EReal) = F m := by
    rw [← iSup_slope_conjugate F hproper hFconv hFlsc m]
    congr 1 with s
    rw [hφ, ← EReal.coe_sub, mul_comm]
  rw [hF]
  rcases lt_trichotomy m 0 with hm | hm | hm
  · rw [hFneg m hm, EReal.top_add_of_ne_bot (iSup_flux_ne_bot H m w),
      EReal.top_add_of_ne_bot (perspective_ne_bot _ _)]
  · subst hm
    rw [iSup_flux_of_zero H (fun q => (conjugate (fun z => (H z : EReal))
      (InnerProductSpace.toDual ℝ E (-q))).toReal) w]
  · rw [iSup_flux_of_pos H hHstar hm w]

end Composition

end AnalysisBase.Convex
