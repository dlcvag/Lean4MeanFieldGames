/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.Regularized

/-!
# The strong form of the regularized problem (`lem:strong-epsi`)

From the variational inequality `Regularized D ε m u` we derive, as in `main.tex` lines 1553–1597:

* `hj_complementarity`: `u_t - H(z, Du, m) ≥ 0` a.e., with equality a.e. on `{m > 0}`; the
  variations are `(m + η, u)` for `η ≥ 0` and `(m ± m 1_A, u)`;
* `regularized_transport`: the transport equation for every `φ ∈ W^{1,γ}_T`, from the
  variations `(m, u ± φ)`.

Integrability of the individual integrals is part of `Regularized`; the proofs below use it for
the Hamilton–Jacobi residual only through the choice `η = 1` and `η = m`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section Coordinates

variable {d : ℕ} {T : ℝ} {g : ℝ≥0∞} [Fact (1 ≤ g)]

theorem coord_neg (φ : SobolevGraph d T g) (i : Option (Option (Fin d))) :
    ((-φ).1 i : Q d → ℝ) =ᵐ[cylinderMeasure d T] fun z => -(φ.1 i z) :=
  Lp.coeFn_neg (φ.1 i)

theorem coord_zero (i : Option (Option (Fin d))) :
    (((0 : SobolevGraph d T g)).1 i : Q d → ℝ) =ᵐ[cylinderMeasure d T] fun _ => 0 :=
  Lp.coeFn_zero ℝ g _

theorem dt_neg (φ : SobolevGraph d T g) :
    ∀ᵐ z ∂cylinderMeasure d T, dt (-φ) z = -dt φ z :=
  coord_neg φ (some none)

theorem dt_zero : ∀ᵐ z ∂cylinderMeasure d T, dt (0 : SobolevGraph d T g) z = 0 :=
  coord_zero (some none)

theorem dx_neg (φ : SobolevGraph d T g) :
    ∀ᵐ z ∂cylinderMeasure d T, dx (-φ) z = -dx φ z := by
  filter_upwards [ae_all_iff.2 fun i : Fin d => coord_neg φ (some (some i))] with z hz
  ext i
  exact hz i

theorem dx_zero : ∀ᵐ z ∂cylinderMeasure d T, dx (0 : SobolevGraph d T g) z = 0 := by
  filter_upwards [ae_all_iff.2 fun i : Fin d => coord_zero (d := d) (T := T) (g := g)
    (some (some i))] with z hz
  ext i
  exact hz i

end Coordinates

section Linearity

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) (m : CylinderLp d T b) (u φ : SobolevGraph d T g)

theorem transport_neg :
    ∀ᵐ z ∂cylinderMeasure d T, transport D m u (-φ) z = -transport D m u φ z := by
  filter_upwards [dt_neg φ, dx_neg φ] with z h1 h2
  simp only [transport, h1, h2, inner_neg_right]
  ring

theorem transport_zero :
    ∀ᵐ z ∂cylinderMeasure d T, transport D m u (0 : SobolevGraph d T g) z = 0 := by
  filter_upwards [dt_zero (d := d) (T := T) (g := g), dx_zero (d := d) (T := T) (g := g)]
    with z h1 h2
  simp [transport, h1, h2]

theorem regularizer_neg (γ : ℝ) :
    ∀ᵐ z ∂cylinderMeasure d T, regularizer γ u (-φ) z = -regularizer γ u φ z := by
  filter_upwards [dt_neg φ, dx_neg φ] with z h1 h2
  simp only [regularizer, h1, h2, inner_neg_right]
  ring

theorem regularizer_zero (γ : ℝ) :
    ∀ᵐ z ∂cylinderMeasure d T, regularizer γ u (0 : SobolevGraph d T g) z = 0 := by
  filter_upwards [dt_zero (d := d) (T := T) (g := g), dx_zero (d := d) (T := T) (g := g)]
    with z h1 h2
  simp [regularizer, h1, h2]

theorem boundary_neg : boundary D (-φ) = -boundary D φ := by
  have h : (initialTrace D.hT g (-φ) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun x => -(initialTrace D.hT g φ x) := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  unfold boundary
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]
  ring

theorem boundary_zero : boundary D (0 : SobolevGraph d T g) = 0 := by
  unfold boundary
  have h : (initialTrace D.hT g (0 : SobolevGraph d T g) : UnitAddTorus (Fin d) → ℝ)
      =ᵐ[torusMeasure d] fun _ => 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ g _
  rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
  · simp
  · filter_upwards [h] with x hx
    rw [hx]
    ring

/-- With `η = 0` the Hamilton–Jacobi term of the form drops out. -/
theorem form_zero_left (ε : ℝ) :
    form D ε m u 0 φ = (∫ z, transport D m u φ z ∂cylinderMeasure d T) - boundary D φ +
      ε * ∫ z, regularizer (gamma α β) u φ z ∂cylinderMeasure d T := by
  unfold form
  have h : (∫ z, hj D m u z * (0 : CylinderLp d T b) z ∂cylinderMeasure d T) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [Lp.coeFn_zero ℝ b (cylinderMeasure d T)] with z hz
      rw [hz]
      simp
  rw [h, zero_add]

/-- With `φ = 0` the transport, boundary and regularizer terms drop out. -/
theorem form_zero_right (ε : ℝ) (η : CylinderLp d T b) :
    form D ε m u η 0 = ∫ z, hj D m u z * η z ∂cylinderMeasure d T := by
  unfold form
  rw [integral_congr_ae (transport_zero D m u), integral_congr_ae (regularizer_zero u _),
    boundary_zero]
  simp

/-- The affine part of the form is odd in `φ`. -/
theorem form_neg_right (ε : ℝ) :
    form D ε m u 0 (-φ) = -form D ε m u 0 φ := by
  rw [form_zero_left, form_zero_left, boundary_neg, integral_congr_ae (transport_neg D m u φ),
    integral_congr_ae (regularizer_neg u φ _), integral_neg, integral_neg]
  ring

end Linearity

variable {d : ℕ} {T α β ε : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]

/-- S1: the Hamilton–Jacobi inequality and contact equality, including vacuum.

`main.tex` 1566–1583: the variations `(m + φ, u)` and `(m (1 ± φ), u)`. -/
theorem hj_complementarity (D : Data d T α β b g)
    {m : CylinderLp d T b} {u : SobolevGraph d T g} (h : Regularized D ε m u) :
    ∀ᵐ z ∂cylinderMeasure d T,
      0 ≤ hj D m u z ∧ m z * hj D m u z = 0 ∧ (0 < m z → hj D m u z = 0) := by
  obtain ⟨hm0, hterm, hint, hvi⟩ := h
  have hfin : ∀ A : Set (Q d), cylinderMeasure d T A ≠ ∞ := fun A => measure_ne_top _ A
  -- the variation `(m + η, u)`, `η ≥ 0`
  have hvar : ∀ η : CylinderLp d T b, 0 ≤ η →
      0 ≤ ∫ z, hj D m u z * η z ∂cylinderMeasure d T := by
    intro η hη
    have h1 := hvi (m + η) u (add_nonneg hm0 hη) hterm
    rw [add_sub_cancel_left, sub_self, form_zero_right] at h1
    exact h1
  -- Step 1: `hj` is integrable (take `η = 1`)
  have hone : (indicatorConstLp b (MeasurableSet.univ : MeasurableSet (univ : Set (Q d)))
      (hfin univ) (1 : ℝ) : CylinderLp d T b) =ᵐ[cylinderMeasure d T] fun _ => 1 := by
    filter_upwards [indicatorConstLp_coeFn (p := b) (μ := cylinderMeasure d T)
      (s := (univ : Set (Q d))) (hs := MeasurableSet.univ) (hμs := hfin univ) (c := (1 : ℝ))]
      with z hz
    rw [hz]
    simp
  have hjint : Integrable (hj D m u) (cylinderMeasure d T) := by
    refine ((hint (indicatorConstLp b MeasurableSet.univ (hfin univ) (1 : ℝ)) 0).1).congr ?_
    filter_upwards [hone] with z hz
    rw [hz, mul_one]
  -- Step 2: `hj ≥ 0`
  have hnonneg : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ hj D m u z := by
    have : 0 ≤ᵐ[cylinderMeasure d T] hj D m u := by
      refine ae_nonneg_of_forall_setIntegral_nonneg hjint fun A hA _ => ?_
      have hη : (0 : CylinderLp d T b) ≤ indicatorConstLp b hA (hfin A) (1 : ℝ) := by
        refine (Lp.coeFn_nonneg _).1 ?_
        filter_upwards [indicatorConstLp_coeFn (p := b) (μ := cylinderMeasure d T)
          (s := A) (hs := hA) (hμs := hfin A) (c := (1 : ℝ))] with z hz
        rw [hz]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) z
      have h2 := hvar _ hη
      rw [integral_congr_ae (g := A.indicator (hj D m u))] at h2
      · rwa [integral_indicator hA] at h2
      · filter_upwards [indicatorConstLp_coeFn (p := b) (μ := cylinderMeasure d T)
          (s := A) (hs := hA) (hμs := hfin A) (c := (1 : ℝ))] with z hz
        rw [hz]
        by_cases hzA : z ∈ A <;> simp [hzA]
    exact this
  -- Step 3: `m * hj = 0`
  have hmint : Integrable (fun z => hj D m u z * m z) (cylinderMeasure d T) :=
    (hint m 0).1
  have hcontact : (fun z => hj D m u z * m z) =ᵐ[cylinderMeasure d T] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun A _ _ => hmint.integrableOn) fun A hA _ => ?_
    set η : CylinderLp d T b :=
      ((Lp.memLp m).indicator hA.nullMeasurableSet).toLp (A.indicator m) with hηdef
    have hηc : (η : Q d → ℝ) =ᵐ[cylinderMeasure d T] A.indicator m :=
      MemLp.coeFn_toLp _
    have hm0' : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := (Lp.coeFn_nonneg m).2 hm0
    have hint_eq : (∫ z, hj D m u z * η z ∂cylinderMeasure d T) =
        ∫ z in A, hj D m u z * m z ∂cylinderMeasure d T := by
      rw [← integral_indicator hA]
      refine integral_congr_ae ?_
      filter_upwards [hηc] with z hz
      rw [hz]
      by_cases hzA : z ∈ A <;> simp [hzA]
    have hplus : 0 ≤ ∫ z, hj D m u z * η z ∂cylinderMeasure d T := by
      refine hvar η ((Lp.coeFn_nonneg _).1 ?_)
      filter_upwards [hηc, hm0'] with z hz hz0
      rw [hz]
      exact Set.indicator_nonneg (fun _ _ => hz0) z
    have hminus : 0 ≤ ∫ z, hj D m u z * (-η) z ∂cylinderMeasure d T := by
      have h1 := hvi (m + -η) u ?_ hterm
      · rw [add_sub_cancel_left, sub_self, form_zero_right] at h1
        exact h1
      · refine (Lp.coeFn_nonneg _).1 ?_
        filter_upwards [hηc, hm0', Lp.coeFn_add m (-η), Lp.coeFn_neg η] with z hz hz0 hz1 hz2
        rw [hz1]
        simp only [Pi.add_apply, hz2, Pi.neg_apply, hz]
        by_cases hzA : z ∈ A <;> simp [hzA, hz0]
    have hneg : (∫ z, hj D m u z * (-η) z ∂cylinderMeasure d T) =
        -∫ z, hj D m u z * η z ∂cylinderMeasure d T := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg η] with z hz
      rw [hz, Pi.neg_apply]
      ring
    rw [hneg] at hminus
    rw [← hint_eq]
    linarith
  filter_upwards [hnonneg, hcontact] with z h1 h2
  have h2' : hj D m u z * m z = 0 := h2
  refine ⟨h1, by rw [mul_comm]; exact h2', fun hm => ?_⟩
  rcases mul_eq_zero.1 h2' with h | h
  · exact h
  · exact absurd h hm.ne'

/-- Admissible variations `(m, u ± φ)` for a terminal-zero test `φ`. -/
theorem form_pm_nonneg (D : Data d T α β b g)
    {m : CylinderLp d T b} {u : SobolevGraph d T g} (h : Regularized D ε m u)
    (φ : SobolevGraph d T g) (hφ : terminalTrace D.hT g φ = 0) :
    0 ≤ form D ε m u 0 φ ∧ 0 ≤ form D ε m u 0 (-φ) := by
  obtain ⟨hm0, hterm, -, hvi⟩ := h
  refine ⟨?_, ?_⟩
  · have h1 := hvi m (u + φ) hm0 ?_
    · rwa [sub_self, add_sub_cancel_left] at h1
    · rw [map_add, hφ, add_zero]
      exact hterm
  · have h1 := hvi m (u - φ) hm0 ?_
    · rwa [sub_self, sub_sub_cancel_left] at h1
    · rw [map_sub, hφ, sub_zero]
      exact hterm

/-- S2: all terminal-zero Sobolev tests, not just smooth tests.

`main.tex` 1586–1596: the variations `(m, u ± φ)`. -/
theorem regularized_transport (D : Data d T α β b g)
    {m : CylinderLp d T b} {u : SobolevGraph d T g} (h : Regularized D ε m u)
    (φ : SobolevGraph d T g) (hφ : terminalTrace D.hT g φ = 0) :
    (∫ z, transport D m u φ z ∂cylinderMeasure d T) +
      ε * (∫ z, regularizer (gamma α β) u φ z ∂cylinderMeasure d T) = boundary D φ := by
  obtain ⟨h1, h2⟩ := form_pm_nonneg D h φ hφ
  rw [form_neg_right] at h2
  rw [form_zero_left] at h1 h2
  linarith

end

end Papers.GomesUcer2026
