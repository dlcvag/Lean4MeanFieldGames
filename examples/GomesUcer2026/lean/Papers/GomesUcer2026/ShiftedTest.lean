/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.BasicLift
import Papers.GomesUcer2026.StrongRegularized
import AnalysisBase.Sobolev.CylinderGluing

/-!
# The shifted test function of `cross-estimate`

In the proof of `cross-estimate` (`main.tex` 1913–1925) the function
`φ = u_ε^{[s,y]} - u_T^{[y]}` is used as a test function in the transport equation of
`(m_ε', u_ε')`, where

* `u_ε^{[s,y]}(t,x) = u_ε(t+s, x+y)` for `t < T - s` and `u_T(x+y)` for `t > T - s`;
* `u_T^{[y]}(x) = u_T(x+y)`.

`shifted_terminal_test` constructs `φ` as an element of the Sobolev graph of the cylinder of
height `T` and computes its value, derivatives and traces: the value is `0` for `t > T - s`
(the terminal trace of `u_ε` is `u_T`, so there is no jump at the seam), the derivatives for
`t < T - s` are the shifted ones, and the initial trace is the shifted time-`s` slice minus
`u_T^{[y]}`.

The construction is the library's gluing theorem `exists_shiftExtend` applied to `u - u_T`,
whose terminal trace is `0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderTranslation
open AnalysisBase.Sobolev.CylinderGluing AnalysisBase.Sobolev.CylinderGreen

namespace Papers.GomesUcer2026

noncomputable section

section Shifted

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- `u_T` does not depend on time. -/
theorem uT_toCylinder_eq (t : ℝ) (x : UnitAddTorus (Fin d)) :
    D.uT.toCylinder (t, x) = terminalValue D x := by
  change D.uT (t, torusSection d x) = D.uT (T, torusSection d x)
  rw [D.uT_timeIndependent t, D.uT_timeIndependent T]

/-- The spatial gradient of `u_T` does not depend on time. -/
theorem uT_spaceDeriv_eq (t t' : ℝ) (x : UnitAddTorus (Fin d)) (i : Fin d) :
    D.uT.spaceDeriv i (t, x) = D.uT.spaceDeriv i (t', x) := by
  have h1 := D.uT.partialDeriv_slice t (torusSection d x) i
  have h2 := D.uT.partialDeriv_slice t' (torusSection d x) i
  have hf : (fun y => D.uT (t, y)) = fun y => D.uT (t', y) := by
    funext y; rw [D.uT_timeIndependent t, D.uT_timeIndependent t']
  change fderiv ℝ D.uT (t, torusSection d x) _ = fderiv ℝ D.uT (t', torusSection d x) _
  rw [← h1, ← h2, hf]

theorem sliceTrace_liftT {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∀ᵐ x ∂torusMeasure d, sliceTrace D.hT g hs (liftT D) x = terminalValue D x := by
  have h := sliceTrace_c1 D.hT g hs D.uT
  change (sliceTrace D.hT g hs (c1SobolevGraph D.hT.le g D.uT) : _ → ℝ) =ᵐ[_] _
  rw [show sliceTrace D.hT g hs (c1SobolevGraph D.hT.le g D.uT) = _ from h]
  filter_upwards [MemLp.coeFn_toLp ((D.uT.slice_memLp_top s).mono_exponent le_top)] with x hx
  rw [hx]; exact uT_toCylinder_eq D s x

/-- An a.e. statement on the cylinder holds at the points `(t + s, x + y)` almost everywhere on
the cylinder of height `T - s`. -/
theorem ae_shifted {s : ℝ} (hs : 0 ≤ s) (y : UnitAddTorus (Fin d)) {P : Q d → Prop}
    (h : ∀ᵐ z ∂cylinderMeasure d T, P z) :
    ∀ᵐ z ∂cylinderMeasure d (T - s), P (z.1 + s, z.2 + y) :=
  (measurePreserving_spaceShift (T - s) y).quasiMeasurePreserving.ae (ae_timeShift hs h)

/-- **`shifted_terminal_test`** (`main.tex` 1916–1925). If the terminal trace of `u` is `u_T`,
then `φ = u^{[s,y]} - u_T^{[y]}` is an element of the Sobolev graph with zero terminal trace;
it is `u(t+s, x+y) - u_T(x+y)` for `t < T - s` and `0` after, its derivatives on `(0,T-s)` are
the shifted derivatives of `u` (minus `Du_T^{[y]}` for the gradient, `u_T` being time
independent), they vanish on `(T-s,T)` (the fourth conclusion, an addition to the plan's
statement: the paper uses it to restrict the time integrals to `(0,T-s)`), and its initial
trace is the shifted time-`s` slice minus `u_T^{[y]}`. -/
theorem shifted_terminal_test (u : SobolevGraph d T g)
    (hu : ∀ᵐ x ∂torusMeasure d, terminalTrace D.hT g u x = terminalValue D x)
    (s : ℝ) (hs : s ∈ Icc 0 T) (y : UnitAddTorus (Fin d)) :
    ∃ w : SobolevGraph d T g, terminalTrace D.hT g w = 0 ∧
      (∀ᵐ z ∂cylinderMeasure d T,
        val w z = if z.1 < T - s then val u (z.1 + s, z.2 + y) - terminalValue D (z.2 + y)
          else 0) ∧
      (∀ᵐ z ∂cylinderMeasure d (T - s),
        dt w z = dt u (z.1 + s, z.2 + y) ∧
        dx w z = dx u (z.1 + s, z.2 + y) -
          WithLp.toLp 2 (fun i => D.uT.spaceDeriv i (z.1, z.2 + y))) ∧
      (∀ᵐ z ∂cylinderMeasure d T, T - s ≤ z.1 → dt w z = 0 ∧ dx w z = 0) ∧
      ∀ᵐ x ∂torusMeasure d,
        initialTrace D.hT g w x = sliceTrace D.hT g hs u (x + y) - terminalValue D (x + y) := by
  obtain ⟨W, hW, hWT, hWI⟩ := exists_shiftExtend D.hT (u - liftT D) (terminalTrace_sub_liftT D hu)
    hs y
  have hU (j : Option (Option (Fin d))) :
      ((u - liftT D).1 j : Q d → ℝ) =ᵐ[cylinderMeasure d T]
        fun z => u.1 j z - (liftT D).1 j z := Lp.coeFn_sub (u.1 j) ((liftT D).1 j)
  refine ⟨W, hWT, ?_, ?_, ?_, ?_⟩
  · -- the value
    have h1 := hU none
    have h2 : ∀ᵐ z ∂cylinderMeasure d T, (u - liftT D).1 none (z.1, z.2 + y) =
        u.1 none (z.1, z.2 + y) - D.uT.toCylinder (z.1, z.2 + y) := by
      filter_upwards [(measurePreserving_spaceShift T y).quasiMeasurePreserving.ae h1,
        (measurePreserving_spaceShift T y).quasiMeasurePreserving.ae (liftT_val D)] with z hz hz'
      exact hz.trans (by rw [show (liftT D).1 none (z.1, z.2 + y) = _ from hz'])
    filter_upwards [hW none, shiftExtend_congr_ae hs.1 h2] with z hz hz'
    rw [val, hz, hz']
    by_cases hlt : z.1 < T - s
    · simp [shiftExtend, hlt, val, uT_toCylinder_eq D]
    · simp [shiftExtend, hlt]
  · -- the derivatives
    have hdt := ae_shiftExtend_cylinderMeasure_sub hs.1 (hW (some none))
    have hdx := fun i : Fin d => ae_shiftExtend_cylinderMeasure_sub hs.1 (hW (some (some i)))
    have hdxall := ae_all_iff.2 hdx
    have e1 := ae_shifted D hs.1 y (hU (some none))
    have e2 := ae_shifted D hs.1 y (ae_all_iff.2 fun i : Fin d => hU (some (some i)))
    have e3 := ae_shifted D hs.1 y (liftT_dt_zero D)
    have e4 := ae_shifted D hs.1 y (liftT_dx D)
    filter_upwards [hdt, hdxall, e1, e2, e3, e4] with z a1 a2 b1 b2 c3 c4
    refine ⟨?_, ?_⟩
    · have k1 : W.1 (some none) z = u.1 (some none) (z.1 + s, z.2 + y) -
          (liftT D).1 (some none) (z.1 + s, z.2 + y) := a1.trans b1
      have k2 : (liftT D).1 (some none) (z.1 + s, z.2 + y) = 0 := c3
      change W.1 (some none) z = u.1 (some none) (z.1 + s, z.2 + y)
      rw [k1, k2, sub_zero]
    · ext i
      have k1 : W.1 (some (some i)) z = u.1 (some (some i)) (z.1 + s, z.2 + y) -
          (liftT D).1 (some (some i)) (z.1 + s, z.2 + y) := (a2 i).trans (b2 i)
      have k2 : (liftT D).1 (some (some i)) (z.1 + s, z.2 + y) =
          D.uT.spaceDeriv i (z.1 + s, z.2 + y) := congrArg (fun v : E d => v i) c4
      rw [PiLp.sub_apply]
      change W.1 (some (some i)) z = u.1 (some (some i)) (z.1 + s, z.2 + y) -
        D.uT.spaceDeriv i (z.1, z.2 + y)
      rw [k1, k2, uT_spaceDeriv_eq D (z.1 + s) z.1]
  · -- the vanishing after the seam
    have hall := ae_all_iff.2 fun i : Fin d => hW (some (some i))
    filter_upwards [hW (some none), hall] with z a1 a2 hz
    have hlt : ¬ z.1 < T - s := not_lt.2 hz
    refine ⟨?_, ?_⟩
    · change W.1 (some none) z = 0
      rw [a1]; simp [shiftExtend, hlt]
    · ext i
      change W.1 (some (some i)) z = 0
      rw [a2 i]; simp [shiftExtend, hlt]
  · -- the initial trace
    have h1 := (measurePreserving_add_right (torusMeasure d) y).quasiMeasurePreserving.ae
      (show ∀ᵐ x ∂torusMeasure d, sliceTrace D.hT g hs (u - liftT D) x =
          sliceTrace D.hT g hs u x - terminalValue D x by
        filter_upwards [Lp.coeFn_sub (sliceTrace D.hT g hs u) (sliceTrace D.hT g hs (liftT D)),
          sliceTrace_liftT D hs] with x hx hx'
        rw [map_sub, hx, Pi.sub_apply, hx'])
    filter_upwards [hWI, h1] with x hx hx1
    rw [hx, hx1]

end Shifted

end

end Papers.GomesUcer2026
