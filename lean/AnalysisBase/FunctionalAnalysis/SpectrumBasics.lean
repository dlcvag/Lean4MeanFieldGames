/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Spectra over `ℂ`: polynomials of an operator, isometries and unitaries

Following Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(2011), Section 11.4, for a complex Banach space `E` and `T ∈ L(E)`:

* `eigenvalues_aeval_eq`, `spectrum_aeval_eq`: Proposition 11.32 (p. 367), the spectral
  mapping statements `Q(EV(T)) = EV(Q(T))` and `Q(σ(T)) = σ(Q(T))`.
* `norm_eq_one_of_isometry_eigenvalue`, `norm_eq_one_of_unitary_spectrum`,
  `spectrum_eq_closedBall_of_isometry`: Proposition 11.37 (p. 370), the eigenvalues of an
  isometry and the spectrum of a unitary operator lie on the unit circle, and the spectrum of
  an isometry that is not surjective is the closed unit disc.

As in the book, `EV(T)` is the set of eigenvalues `{μ | ∃ x ≠ 0, T x = μ x}` and
`σ(T) = {μ | T - μ I is not bijective}`; the statements below spell these sets out. For a
Banach space this `σ(T)` is Mathlib's `spectrum ℂ T` (lemma `mem_spectrum_iff_not_bijective`).
-/

open Polynomial

namespace AnalysisBase.FunctionalAnalysis

section Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Brezis's spectrum `{μ | T - μ I is not bijective}` of `T ∈ L(E)` is Mathlib's
`spectrum ℂ T`, by the bijectivity criterion for units of `L(E)` on a Banach space. -/
theorem mem_spectrum_iff_not_bijective [CompleteSpace E] (T : E →L[ℂ] E) (μ : ℂ) :
    μ ∈ spectrum ℂ T ↔ ¬ Function.Bijective (T - μ • (1 : E →L[ℂ] E)) := by
  rw [spectrum.mem_iff, ← ContinuousLinearMap.isUnit_iff_bijective]
  have : algebraMap ℂ (E →L[ℂ] E) μ - T = -(T - μ • (1 : E →L[ℂ] E)) := by
    rw [Algebra.algebraMap_eq_smul_one]; abel
  rw [this, IsUnit.neg_iff]

/-- A polynomial of `T` acts on an eigenvector `x` (`T x = t x`) by the scalar `Q(t)`. -/
private theorem aeval_apply_of_eigenvector (T : E →L[ℂ] E) (Q : ℂ[X]) {t : ℂ} {x : E}
    (hx : T x = t • x) : aeval T Q x = Q.eval t • x := by
  refine Q.induction_on ?_ ?_ ?_
  · intro a; simp [Algebra.algebraMap_eq_smul_one]
  · intro p q hp hq; simp [hp, hq, add_smul]
  · intro n a h
    have e : C a * X ^ (n + 1) = (C a * X ^ n) * X := by ring
    rw [e, map_mul, aeval_X]
    change (aeval T (C a * X ^ n)) (T x) = _
    rw [hx, map_smul, h, smul_smul]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    congr 1
    ring

/-- A product of injective operators is injective: `∏ (T - r I)` over a multiset of scalars,
written as `aeval T` of the product of the linear factors `X - r`. -/
private theorem injective_aeval_prod (T : E →L[ℂ] E) (s : Multiset ℂ)
    (h : ∀ r ∈ s, Function.Injective (T - r • (1 : E →L[ℂ] E))) :
    Function.Injective (aeval T (s.map fun r => X - C r).prod) := by
  induction s using Multiset.induction_on with
  | empty => simpa using Function.injective_id
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
    change Function.Injective (⇑(aeval T (X - C a)) ∘ ⇑(aeval T _))
    refine (?_ : Function.Injective (aeval T (X - C a))).comp
      (ih fun r hr => h r (Multiset.mem_cons_of_mem hr))
    simpa [Algebra.algebraMap_eq_smul_one] using h a (Multiset.mem_cons_self _ _)

/-- Brezis, Proposition 11.32, equation (21) (p. 367): for a complex Banach space `E`,
`T ∈ L(E)` and a polynomial `Q` with complex coefficients, `Q(EV(T)) = EV(Q(T))`.

Difference from the book: `Q` must be non-constant (`0 < Q.natDegree`). For a constant `Q = c`
the equality fails when `T` has no eigenvalue but `E ≠ 0` (e.g. the right shift on `ℓ²`):
`Q(EV(T)) = ∅` while `EV(Q(T)) = {c}`. The book's proof writes `Q - μ` as a product of
linear factors with `α ≠ 0`, which assumes `deg Q ≥ 1`. -/
theorem eigenvalues_aeval_eq (T : E →L[ℂ] E) (Q : ℂ[X]) (hQ : 0 < Q.natDegree) :
    {μ : ℂ | ∃ x : E, x ≠ 0 ∧ aeval T Q x = μ • x} =
      (fun t => Q.eval t) '' {t : ℂ | ∃ x : E, x ≠ 0 ∧ T x = t • x} := by
  ext μ
  constructor
  · rintro ⟨x, hx0, hx⟩
    by_contra hμ
    set P : ℂ[X] := Q - C μ with hP
    have hPdeg : P.natDegree = Q.natDegree := natDegree_sub_C
    have hP0 : P ≠ 0 := by
      intro h; rw [h] at hPdeg; simp at hPdeg; omega
    have hsplit := (C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := P))).symm
    have hinj : ∀ r ∈ P.roots, Function.Injective (T - r • (1 : E →L[ℂ] E)) := by
      intro r hr
      rw [injective_iff_map_eq_zero]
      intro y hy
      by_contra hy0
      apply hμ
      refine ⟨r, ⟨y, hy0, ?_⟩, ?_⟩
      · have : T y - r • y = 0 := by simpa using hy
        exact sub_eq_zero.1 this
      · have := (mem_roots hP0).1 hr
        simp [hP, sub_eq_zero] at this
        exact this
    have hprod := injective_aeval_prod T P.roots hinj
    have hz : aeval T P x = 0 := by
      rw [hP, map_sub, sub_apply, hx]
      simp [Algebra.algebraMap_eq_smul_one]
    have hlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
    have hP' : aeval T P = P.leadingCoeff • aeval T (P.roots.map fun r => X - C r).prod := by
      conv_lhs => rw [hsplit]
      rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hP'] at hz
    simp only [smul_apply, smul_eq_zero, hlead, false_or] at hz
    exact hx0 (hprod (by simpa using hz))
  · rintro ⟨t, ⟨x, hx0, hx⟩, rfl⟩
    exact ⟨x, hx0, aeval_apply_of_eigenvector T Q hx⟩

/-- Brezis, Proposition 11.32, equation (22) (p. 367): for a complex Banach space `E`,
`T ∈ L(E)` and a polynomial `Q` with complex coefficients, `Q(σ(T)) = σ(Q(T))`, where
`σ(T) = {μ | T - μ I is not bijective}`. No assumption on `Q`. Rests on Mathlib's
`spectrum.map_polynomial_aeval` (the case `E = 0`, where both sides are empty, is treated
separately). -/
theorem spectrum_aeval_eq [CompleteSpace E] (T : E →L[ℂ] E) (Q : ℂ[X]) :
    {μ : ℂ | ¬ Function.Bijective (aeval T Q - μ • (1 : E →L[ℂ] E))} =
      (fun t => Q.eval t) '' {t : ℂ | ¬ Function.Bijective (T - t • (1 : E →L[ℂ] E))} := by
  have h1 : {μ : ℂ | ¬ Function.Bijective (aeval T Q - μ • (1 : E →L[ℂ] E))} =
      spectrum ℂ (aeval T Q) := by
    ext μ; exact (mem_spectrum_iff_not_bijective _ μ).symm
  have h2 : {t : ℂ | ¬ Function.Bijective (T - t • (1 : E →L[ℂ] E))} = spectrum ℂ T := by
    ext μ; exact (mem_spectrum_iff_not_bijective _ μ).symm
  rw [h1, h2]
  by_cases hE : Nontrivial E
  · exact spectrum.map_polynomial_aeval T Q
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.1 hE
    have e1 : spectrum ℂ (aeval T Q) = ∅ := by
      ext μ; simp
    have e2 : spectrum ℂ T = ∅ := by
      ext μ; simp
    rw [e1, e2]; simp

/-- An isometry is injective. -/
private theorem injective_of_isometry {T : E →L[ℂ] E} (hT : ∀ u, ‖T u‖ = ‖u‖) :
    Function.Injective T := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have := hT x
  rw [hx, norm_zero] at this
  exact norm_eq_zero.1 this.symm

/-- Lower bound for `T - μ I` when `T` is an isometry: `‖(T - μ I) x‖ ≥ (1 - |μ|) ‖x‖`. -/
private theorem lower_bound_sub_smul {T : E →L[ℂ] E} (hT : ∀ u, ‖T u‖ = ‖u‖) (μ : ℂ) (x : E) :
    (1 - ‖μ‖) * ‖x‖ ≤ ‖(T - μ • (1 : E →L[ℂ] E)) x‖ := by
  have h : ‖T x‖ - ‖μ • x‖ ≤ ‖T x - μ • x‖ := norm_sub_norm_le _ _
  simp only [sub_apply, smul_apply, one_apply_eq_self]
  rw [norm_smul, hT] at h
  linarith

/-- If `T` is an isometry, `λ` has `|λ| < 1` and `T - λ I` is invertible in `L(E)` (equivalently
bijective), then `T - μ I` is invertible whenever `|μ - λ| < 1 - |λ|`. -/
private theorem isUnit_sub_smul_of_near {T : E →L[ℂ] E} [CompleteSpace E]
    (hT : ∀ u, ‖T u‖ = ‖u‖) [Nontrivial E]
    {l μ : ℂ} (hl : ‖l‖ < 1) (hu : IsUnit (T - l • (1 : E →L[ℂ] E)))
    (hμ : ‖μ - l‖ < 1 - ‖l‖) : IsUnit (T - μ • (1 : E →L[ℂ] E)) := by
  obtain ⟨u, hu'⟩ := hu
  have hpos : 0 < 1 - ‖l‖ := by linarith
  have hinv : ‖(↑u⁻¹ : E →L[ℂ] E)‖ ≤ (1 - ‖l‖)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hpos.le) fun y => ?_
    have h1 := lower_bound_sub_smul hT l ((↑u⁻¹ : E →L[ℂ] E) y)
    have h2 : (T - l • (1 : E →L[ℂ] E)) ((↑u⁻¹ : E →L[ℂ] E) y) = y := by
      rw [← hu']
      change (↑(u * u⁻¹) : E →L[ℂ] E) y = y
      simp
    rw [h2] at h1
    rw [inv_mul_eq_div, le_div_iff₀ hpos]
    linarith
  have hnorm : ‖(l - μ) • (1 : E →L[ℂ] E)‖ < ‖(↑u⁻¹ : E →L[ℂ] E)‖⁻¹ := by
    calc ‖(l - μ) • (1 : E →L[ℂ] E)‖ ≤ ‖l - μ‖ * ‖(1 : E →L[ℂ] E)‖ :=
        ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ ‖l - μ‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ < 1 - ‖l‖ := by rw [norm_sub_rev]; linarith
      _ = ((1 - ‖l‖)⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ ‖(↑u⁻¹ : E →L[ℂ] E)‖⁻¹ := by
        apply inv_anti₀ (Units.norm_pos u⁻¹) hinv
  refine ⟨u.add _ hnorm, ?_⟩
  rw [Units.val_add, hu']
  rw [sub_smul]
  abel

/-- Brezis, Proposition 11.37 (p. 370), first assertion: if `T` is an isometry
(`|T u| = |u|` for all `u`) then `EV(T) ⊂ S¹ = {λ ∈ ℂ | |λ| = 1}`.
Stated on any complex normed space (the book uses a Hilbert space); no completeness is needed. -/
theorem eigenvalues_subset_sphere_of_isometry {T : E →L[ℂ] E} (hT : ∀ u, ‖T u‖ = ‖u‖) :
    {μ : ℂ | ∃ x : E, x ≠ 0 ∧ T x = μ • x} ⊆ Metric.sphere (0 : ℂ) 1 := by
  rintro μ ⟨x, hx0, hx⟩
  have h := hT x
  rw [hx, norm_smul] at h
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rw [mem_sphere_zero_iff_norm]
  exact (mul_left_eq_self₀.1 h).resolve_right hn.ne'

/-- Brezis, Proposition 11.37 (p. 370), second assertion: if `T` is a unitary operator (a
surjective isometry), then `σ(T) ⊂ S¹`, where `σ(T) = {μ | T - μ I is not bijective}`.
Stated on any complex Banach space; the book's Hilbert space is a special case. -/
theorem spectrum_subset_sphere_of_unitary [CompleteSpace E] {T : E →L[ℂ] E}
    (hT : ∀ u, ‖T u‖ = ‖u‖) (hs : Function.Surjective T) :
    {μ : ℂ | ¬ Function.Bijective (T - μ • (1 : E →L[ℂ] E))} ⊆ Metric.sphere (0 : ℂ) 1 := by
  intro μ hμ
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact absurd ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩ hμ
  have hmem : μ ∈ spectrum ℂ T := (mem_spectrum_iff_not_bijective T μ).2 hμ
  have hTn : ‖T‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [hT x]
  have hle : ‖μ‖ ≤ 1 := (spectrum.norm_le_norm_of_mem hmem).trans hTn
  have hT0 : IsUnit (T - (0 : ℂ) • (1 : E →L[ℂ] E)) := by
    rw [zero_smul, sub_zero, ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨injective_of_isometry hT, hs⟩
  rcases hle.lt_or_eq with hlt | heq
  · exfalso
    apply hμ
    rw [← ContinuousLinearMap.isUnit_iff_bijective]
    exact isUnit_sub_smul_of_near hT (by simp) hT0 (by simpa using hlt)
  · exact mem_sphere_zero_iff_norm.2 heq

/-- Brezis, Proposition 11.37 (p. 370), third assertion: if `T` is an isometry which is not
surjective (not unitary), then `σ(T) = {λ ∈ ℂ | |λ| ≤ 1}`, where
`σ(T) = {μ | T - μ I is not bijective}`.
Stated on any complex Banach space; the book's Hilbert space is a special case. The proof
shows `0 ∈ σ(T)`, that `ρ(T)` meets the open unit disc in a relatively open and closed set, and
uses that the disc is connected. -/
theorem spectrum_eq_closedBall_of_isometry [CompleteSpace E] {T : E →L[ℂ] E}
    (hT : ∀ u, ‖T u‖ = ‖u‖) (hns : ¬ Function.Surjective T) :
    {μ : ℂ | ¬ Function.Bijective (T - μ • (1 : E →L[ℂ] E))} = Metric.closedBall (0 : ℂ) 1 := by
  have hnt : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hns fun b => ⟨b, Subsingleton.elim _ _⟩
  have hS : {μ : ℂ | ¬ Function.Bijective (T - μ • (1 : E →L[ℂ] E))} = spectrum ℂ T := by
    ext μ; exact (mem_spectrum_iff_not_bijective T μ).symm
  rw [hS]
  have hTn : ‖T‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [hT x]
  apply Set.Subset.antisymm
  · intro μ hμ
    exact mem_closedBall_zero_iff.2 ((spectrum.norm_le_norm_of_mem hμ).trans hTn)
  · have hball : Metric.ball (0 : ℂ) 1 ⊆ spectrum ℂ T := by
      intro μ0 hμ0
      by_contra hnot
      have h0 : (0 : ℂ) ∈ spectrum ℂ T := by
        rw [mem_spectrum_iff_not_bijective, zero_smul, sub_zero]
        exact fun hb => hns hb.2
      have hpre := (convex_ball (0 : ℂ) 1).isPreconnected
      rw [isPreconnected_closed_iff] at hpre
      obtain ⟨ν, hνD, hνS, hνcl⟩ := hpre (spectrum ℂ T)
        (closure (Metric.ball (0 : ℂ) 1 \ spectrum ℂ T)) (spectrum.isClosed T) isClosed_closure
        (fun z hz => by
          by_cases hzS : z ∈ spectrum ℂ T
          · exact Or.inl hzS
          · exact Or.inr (subset_closure ⟨hz, hzS⟩))
        ⟨0, by simp, h0⟩ ⟨μ0, hμ0, subset_closure ⟨hμ0, hnot⟩⟩
      have hνn : ‖ν‖ < 1 := by simpa using hνD
      obtain ⟨l, ⟨hlD, hlS⟩, hdist⟩ :=
        Metric.mem_closure_iff.1 hνcl ((1 - ‖ν‖) / 2) (by linarith)
      have hln : ‖l‖ < 1 := by simpa using hlD
      have hd : ‖ν - l‖ < (1 - ‖ν‖) / 2 := by rwa [← dist_eq_norm]
      have hu : IsUnit (T - l • (1 : E →L[ℂ] E)) := by
        rw [ContinuousLinearMap.isUnit_iff_bijective]
        by_contra hb
        exact hlS ((mem_spectrum_iff_not_bijective T l).2 hb)
      have hl' : ‖l‖ ≤ ‖ν‖ + ‖ν - l‖ := by
        have := norm_sub_le ν (ν - l)
        simpa using this
      have hν := isUnit_sub_smul_of_near hT hln hu (μ := ν) (by linarith)
      rw [ContinuousLinearMap.isUnit_iff_bijective] at hν
      exact ((mem_spectrum_iff_not_bijective T ν).1 hνS) hν
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact closure_minimal hball (spectrum.isClosed T)

end Spectrum

end AnalysisBase.FunctionalAnalysis
