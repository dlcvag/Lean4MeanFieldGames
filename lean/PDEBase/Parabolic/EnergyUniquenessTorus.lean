/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.EnergyUniqueness

/-!
# Energy uniqueness on the one-dimensional torus

The unit torus is represented by real-valued, one-periodic lifts. The classical solution
and its derivative witnesses are checked on the representative cell `[0, 1]`. Periodicity
of both the value and its first spatial derivative cancels the boundary terms in the
energy and reflected-pairing identities. The conclusion holds for every real representative.

These are torus analogues of Evans's interval-domain uniqueness statements, not additional
statements printed in the source. The `C²₁` hypotheses include the requested smooth solutions.
-/

open Set
open PDEBase.Parabolic.EnergyUniqueness

namespace PDEBase.Parabolic.EnergyUniquenessTorus

/-- The one-dimensional unit-torus analogue of Evans, §2.3.4, Theorem 10 (printed p. 63).
Two periodic classical solutions with the same forcing and initial values coincide at every
time and spatial representative. The book treats bounded domains with Dirichlet data;
here periodic values and first derivatives cancel the boundary contribution. Real periodic
lifts represent functions on `ℝ / ℤ`, and equality on a period cell determines their equality
on the torus. Only Evans's `C²₁` regularity is needed, so the result applies in particular to smooth
periodic solutions. No existence assertion is made. -/
theorem uniqueness {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ → ℝ}
    (u v : ClassicalSolution 0 1 T f)
    (hu : ∀ t ∈ Icc 0 T,
      Function.Periodic (u.value t) 1 ∧ Function.Periodic (u.dx t) 1)
    (hv : ∀ t ∈ Icc 0 T,
      Function.Periodic (v.value t) 1 ∧ Function.Periodic (v.dx t) 1)
    (hinitial : ∀ x ∈ Icc 0 1, u.value 0 x = v.value 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, u.value t x = v.value t x := by
  have hz := (u.sub v).zero_of_initial (by norm_num) hT (fun t ht => by
    dsimp [ClassicalSolution.sub]
    rw [(hu t ht).1.eq, (hv t ht).1.eq, (hu t ht).2.eq, (hv t ht).2.eq])
    (fun x hx => sub_eq_zero.mpr (hinitial x hx))
  intro t ht x
  obtain ⟨y, hy, hxy⟩ :=
    ((hu t ht).1.sub (hv t ht).1).exists_mem_Ico₀ (by norm_num) x
  apply sub_eq_zero.mp
  calc
    u.value t x - v.value t x = u.value t y - v.value t y := hxy
    _ = 0 := hz t ht y ⟨hy.1, hy.2.le⟩

/-- The one-dimensional unit-torus analogue of Evans, §2.3.4, Theorem 11 (printed p. 64).
Two homogeneous heat solutions with equal terminal values and periodic values and first
spatial derivatives coincide at all earlier times. The book's bounded Dirichlet domain is
replaced by the unit torus, expressed through real periodic lifts. Their common period
cancels the bilinear boundary term in the conserved reflected-time pairing. This proves
the same backwards-determination assertion in this explicit periodic setting, for `C²₁`
solutions and hence for smooth solutions, without assuming an energy identity. -/
theorem backwards_uniqueness {T : ℝ} (hT : 0 < T)
    (u v : ClassicalSolution 0 1 T (fun _ _ => 0))
    (hu : ∀ t ∈ Icc 0 T,
      Function.Periodic (u.value t) 1 ∧ Function.Periodic (u.dx t) 1)
    (hv : ∀ t ∈ Icc 0 T,
      Function.Periodic (v.value t) 1 ∧ Function.Periodic (v.dx t) 1)
    (hterminal : ∀ x ∈ Icc 0 1, u.value T x = v.value T x) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, u.value t x = v.value t x := by
  have hz := (u.sub v).zero_of_terminal (by norm_num) hT (fun s hs r hr => by
    dsimp [ClassicalSolution.sub]
    rw [(hu s hs).1.eq, (hv s hs).1.eq, (hu r hr).2.eq, (hv r hr).2.eq])
    (fun x hx => sub_eq_zero.mpr (hterminal x hx))
  intro t ht x
  obtain ⟨y, hy, hxy⟩ :=
    ((hu t ht).1.sub (hv t ht).1).exists_mem_Ico₀ (by norm_num) x
  apply sub_eq_zero.mp
  calc
    u.value t x - v.value t x = u.value t y - v.value t y := hxy
    _ = 0 := hz t ht y ⟨hy.1, hy.2.le⟩

end PDEBase.Parabolic.EnergyUniquenessTorus
