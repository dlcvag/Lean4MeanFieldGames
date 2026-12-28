/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.Stampacchia

/-!
# Stampacchia's Theorem on a Complex Hilbert Space

Following Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(2011), Section 11.4, Proposition 11.28 (p. 365), for a complex Hilbert space `H` and a continuous
coercive sesquilinear form `a : H →L[ℂ] H →L⋆[ℂ] ℂ`:

* `AnalysisBase.FunctionalAnalysis.existsUnique_complex_stampacchia`: for a nonempty closed convex
  subset `K ⊆ H` and `φ ∈ StrongDual ℂ H`, there exists a unique `u ∈ K` such that
  `Re⟨φ, v - u⟩ ≤ Re a(u, v - u)` for all `v ∈ K`.
* `AnalysisBase.FunctionalAnalysis.complex_stampacchia_iff_eq_iInf`: when `a` is Hermitian
  (`a(v, w) = conj(a(w, v))`), the unique solution is characterized as the unique minimizer on `K`
  of `(1 / 2) Re a(v, v) - Re⟨φ, v⟩`.

Brezis's hypotheses (13) (`u ↦ a(u, v)` is `ℂ`-linear and `v ↦ conj(a(u, v))` is `ℂ`-linear) and
(14) (`|a(u, v)| ≤ C ‖u‖ ‖v‖`) are bundled by Mathlib's continuous sesquilinear map type
`H →L[ℂ] H →L⋆[ℂ] ℂ`. Following the book, existence and uniqueness reduce to the real Stampacchia
theorem (`AnalysisBase.Monotone.existsUnique_stampacchia`) on `H` viewed as a real Hilbert space
through `InnerProductSpace.rclikeToReal ℂ H` and the real part `(u, v) ↦ Re a(u, v)`.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- The real part `(u, v) ↦ (a u v).re` of a continuous sesquilinear form
`a : H →L[ℂ] H →L⋆[ℂ] ℂ` as a continuous `ℝ`-bilinear form `H →L[ℝ] H →L[ℝ] ℝ`. -/
private noncomputable def realPartForm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (a : H →L[ℂ] H →L⋆[ℂ] ℂ) : H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => (a u v).re
          map_add' := fun v₁ v₂ => by simp [map_add]
          map_smul' := fun r v => by
            have hr : r • v = (r : ℂ) • v := RCLike.real_smul_eq_coe_smul (K := ℂ) r v
            rw [hr, map_smulₛₗ]
            simp [Complex.mul_re] }
      map_add' := fun u₁ u₂ => by
        ext v
        simp [map_add]
      map_smul' := fun r u => by
        ext v
        have hr : r • u = (r : ℂ) • u := RCLike.real_smul_eq_coe_smul (K := ℂ) r u
        rw [hr, map_smul]
        simp [Complex.mul_re] }
    ‖a‖
    (fun u v => by
      calc
        ‖(a u v).re‖ = |(a u v).re| := Real.norm_eq_abs _
        _ ≤ ‖a u v‖ := Complex.abs_re_le_norm _
        _ ≤ ‖a‖ * ‖u‖ * ‖v‖ := a.le_opNorm₂ u v)

@[simp]
private theorem realPartForm_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (a : H →L[ℂ] H →L⋆[ℂ] ℂ) (u v : H) :
    realPartForm a u v = (a u v).re :=
  rfl

/-- Lower bound showing the quadratic energy `(1 / 2) Re a(v, v) - Re⟨φ, v⟩` is bounded below. -/
private theorem quadratic_bddBelow {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {a : H →L[ℂ] H →L⋆[ℂ] ℂ} {α : ℝ} (hα : 0 < α)
    (ha : ∀ u : H, α * ‖u‖ ^ 2 ≤ (a u u).re) (K : Set H) (φ : StrongDual ℂ H) :
    BddBelow (Set.range fun v : K => (1 / 2 : ℝ) * (a (v : H) (v : H)).re - (φ (v : H)).re) := by
  refine ⟨-(‖φ‖ ^ 2 / (2 * α)), ?_⟩
  rintro _ ⟨v, rfl⟩
  have hcoer : α * ‖(v : H)‖ ^ 2 ≤ (a (v : H) (v : H)).re := ha (v : H)
  have hphi : (φ (v : H)).re ≤ ‖φ‖ * ‖(v : H)‖ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (φ.le_opNorm (v : H)))
  have hsq : 0 ≤ (α * ‖(v : H)‖ - ‖φ‖) ^ 2 / (2 * α) := by positivity
  have hid :
      (1 / 2 : ℝ) * (α * ‖(v : H)‖ ^ 2) - ‖φ‖ * ‖(v : H)‖ - (-(‖φ‖ ^ 2 / (2 * α))) =
        (α * ‖(v : H)‖ - ‖φ‖) ^ 2 / (2 * α) := by
    have h2α : (2 * α : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  linarith

/-- **Stampacchia's theorem on a complex Hilbert space** (Brezis, Proposition 11.28 (16), p. 365):
let `H` be a complex Hilbert space, `a : H →L[ℂ] H →L⋆[ℂ] ℂ` a continuous sesquilinear form
satisfying `Re a(u, u) ≥ α ‖u‖²` for all `u ∈ H` with `α > 0`, and `K ⊆ H` a nonempty closed
convex subset. For every `φ ∈ H*`, there exists a unique `u ∈ K` such that
`Re⟨φ, v - u⟩ ≤ Re a(u, v - u)` for all `v ∈ K`.

Brezis's conditions (13) (`u ↦ a(u, v)` is `ℂ`-linear and `v ↦ conj(a(u, v))` is `ℂ`-linear, i.e.,
`v ↦ a(u, v)` is conjugate-linear) and (14) (`|a(u, v)| ≤ C ‖u‖ ‖v‖`) are equivalent to giving a
bundled continuous sesquilinear map `a : H →L[ℂ] H →L⋆[ℂ] ℂ`. Convexity of `K` is real convexity,
as in Section 11.4. -/
theorem existsUnique_complex_stampacchia
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a : H →L[ℂ] H →L⋆[ℂ] ℂ} {α : ℝ} (hα : 0 < α)
    (ha : ∀ u : H, α * ‖u‖ ^ 2 ≤ (a u u).re)
    {K : Set H} (hne : K.Nonempty) (hK : IsClosed K) (hconv : Convex ℝ K)
    (φ : StrongDual ℂ H) :
    ∃! u : H, u ∈ K ∧ ∀ v ∈ K, (φ (v - u)).re ≤ (a u (v - u)).re := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let φ_re : StrongDual ℝ H := Complex.reCLM.comp (φ.restrictScalars ℝ)
  have hcoer : IsCoercive (realPartForm a) :=
    ⟨α, hα, fun u => by simpa [realPartForm_apply, sq, mul_assoc] using ha u⟩
  simpa [realPartForm_apply, φ_re] using
    AnalysisBase.Monotone.existsUnique_stampacchia hcoer hconv hK hne φ_re

/-- **Hermitian minimization characterization in complex Stampacchia** (Brezis, Proposition 11.28,
"Moreover" clause, p. 365): if in addition `a(v, w) = conj(a(w, v))` for all `v, w ∈ H`, then
`(1 / 2) Re a(v, v) - Re⟨φ, v⟩` attains its infimum over `K` at a unique `u ∈ K`, and an element
`u ∈ H` solves the variational inequality `u ∈ K ∧ ∀ v ∈ K, Re⟨φ, v - u⟩ ≤ Re a(u, v - u)` if and
only if `u ∈ K` minimizes `(1 / 2) Re a(v, v) - Re⟨φ, v⟩` on `K`.

Under `a(v, w) = conj(a(w, v))`, `a(v, v)` equals its own conjugate and is therefore real
(`((a v v).re : ℂ) = a v v`), so `(a v v).re` in Lean is the real number that Brezis writes
directly as `a(v, v)` inside the minimum over `K`. As in `ComplexHilbert.lean` (Proposition 11.26),
the minimum over `K` is written with `⨅ v : K, ...`, and the first conjunct confirms that this
infimum is attained at a unique point of `K`. -/
theorem complex_stampacchia_iff_eq_iInf
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a : H →L[ℂ] H →L⋆[ℂ] ℂ} {α : ℝ} (hα : 0 < α)
    (ha : ∀ u : H, α * ‖u‖ ^ 2 ≤ (a u u).re)
    (hsym : ∀ v w : H, a v w = starRingEnd ℂ (a w v))
    {K : Set H} (hne : K.Nonempty) (hK : IsClosed K) (hconv : Convex ℝ K)
    (φ : StrongDual ℂ H) :
    (∃! u : H, u ∈ K ∧
        (1 / 2 : ℝ) * (a u u).re - (φ u).re =
          ⨅ v : K, ((1 / 2 : ℝ) * (a (v : H) (v : H)).re - (φ (v : H)).re)) ∧
      ∀ u : H, (u ∈ K ∧ ∀ v ∈ K, (φ (v - u)).re ≤ (a u (v - u)).re) ↔
        (u ∈ K ∧ (1 / 2 : ℝ) * (a u u).re - (φ u).re =
          ⨅ v : K, ((1 / 2 : ℝ) * (a (v : H) (v : H)).re - (φ (v : H)).re)) := by
  set b : H →L[ℝ] H →L[ℝ] ℝ := realPartForm a
  set J : H → ℝ := fun v => (1 / 2 : ℝ) * (a v v).re - (φ v).re
  have hbsym : ∀ v w : H, b v w = b w v := fun v w => by
    simp only [b, realPartForm_apply]
    rw [hsym v w, Complex.conj_re]
  have hbdd : BddBelow (Set.range fun v : K => J (v : H)) := quadratic_bddBelow hα ha K φ
  have hexpand : ∀ u d : H,
      J (u + d) - J u = (b u d - (φ d).re) + (1 / 2 : ℝ) * b d d := fun u d => by
    have hb_add : b (u + d) (u + d) = b u u + 2 * b u d + b d d := by
      simp only [map_add, add_apply, hbsym d u]
      ring
    have hphi_add : (φ (u + d)).re = (φ u).re + (φ d).re := by simp [map_add]
    simp only [J]
    have hbuu : (a u u).re = b u u := rfl
    have hbud : (a (u + d) (u + d)).re = b (u + d) (u + d) := rfl
    rw [hbuu, hbud, hb_add, hphi_add]
    ring
  have hchar : ∀ u : H, (u ∈ K ∧ ∀ v ∈ K, (φ (v - u)).re ≤ (a u (v - u)).re) ↔
      (u ∈ K ∧ J u = ⨅ v : K, J (v : H)) := by
    intro u
    refine and_congr_right fun hu => ?_
    have _ : Nonempty K := ⟨⟨u, hu⟩⟩
    constructor
    · intro hvi
      refine le_antisymm ?_ (ciInf_le hbdd ⟨u, hu⟩)
      refine le_ciInf fun v => ?_
      have hexp := hexpand u ((v : H) - u)
      rw [add_sub_cancel] at hexp
      have h1 : 0 ≤ b u ((v : H) - u) - (φ ((v : H) - u)).re :=
        sub_nonneg.mpr (hvi (v : H) v.2)
      have h2 : 0 ≤ b ((v : H) - u) ((v : H) - u) :=
        (mul_nonneg hα.le (sq_nonneg _)).trans (ha ((v : H) - u))
      linarith
    · intro hmin v hv
      by_contra hlt
      push Not at hlt
      set d : H := v - u
      set δ : ℝ := (φ d).re - b u d
      have hδ_pos : 0 < δ := sub_pos.mpr hlt
      have hd_ne : d ≠ 0 := by
        intro hd0
        simp [hd0, δ] at hδ_pos
      have hq_pos : 0 < b d d :=
        (mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))).trans_le (ha d)
      set t : ℝ := min 1 (δ / b d d)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ_pos hq_pos)
      have ht_le_one : t ≤ 1 := min_le_left _ _
      have ht_le_div : t ≤ δ / b d d := min_le_right _ _
      have hwt_mem : u + t • d ∈ K := by
        have hcomb : (1 - t) • u + t • v = u + t • d := by
          simp only [d]
          module
        rw [← hcomb]
        exact hconv hu hv (by linarith) ht_pos.le (by ring)
      have hle : J u ≤ J (u + t • d) := by
        rw [hmin]
        exact ciInf_le hbdd ⟨u + t • d, hwt_mem⟩
      have hexp := hexpand u (t • d)
      have hbu_smul : b u (t • d) = t * b u d := by simp
      have hbdd_smul : b (t • d) (t • d) = t ^ 2 * b d d := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      have hphi_smul : (φ (t • d)).re = t * (φ d).re := by
        have hr : t • d = (t : ℂ) • d := RCLike.real_smul_eq_coe_smul (K := ℂ) t d
        rw [hr, map_smul]
        simp [Complex.mul_re]
      rw [hbu_smul, hbdd_smul, hphi_smul] at hexp
      have htq_le : t * b d d ≤ δ := (le_div_iff₀ hq_pos).mp ht_le_div
      have hdiff_eq : J (u + t • d) - J u = t * ((1 / 2 : ℝ) * (t * b d d) - δ) := by
        rw [hexp]
        simp only [δ]
        ring
      have hinner_neg : (1 / 2 : ℝ) * (t * b d d) - δ < 0 := by linarith
      have hneg : J (u + t • d) - J u < 0 := by
        rw [hdiff_eq]
        exact mul_neg_of_pos_of_neg ht_pos hinner_neg
      linarith
  refine ⟨?_, hchar⟩
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_complex_stampacchia hα ha hne hK hconv φ
  exact ⟨u, (hchar u).mp hu, fun w hw => hu_uniq w ((hchar w).mpr hw)⟩

end AnalysisBase.FunctionalAnalysis
