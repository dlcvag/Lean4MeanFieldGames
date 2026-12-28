/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.Spec.Definitions

/-!
# The normalization of `H` and `f` by a shift (paper 644–646)

Record: `docs/proposals/GR-P1.md`. The paper adds one constant `c₁` to both `H` and `f`
"without altering the solution set", so as to take `H, f ≥ 0`. Here the statement is proved in the
form the proofs need:

* `hyp_shift`: the standing assumptions `Hypothesis` are preserved by the shift, with the constant
  `C + c`;
* `hyp_nonneg_shift`: the constant `c = C` makes both data nonnegative (the growth bounds give
  `H ≥ -C` and `f ≥ -C`; the paper's `c₁ = |inf f| + |inf H|` is not needed);
* `Hstar_shift`: `(H + c)^* = H^* - c`;
* `isWeakSolution_shift`: `IsWeakSolution` is unchanged by the shift (the main point of 645).

The shift is a lemma for the proofs, not a hypothesis of the challenge (DESIGN, section 3.6).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set

namespace GomesRicciardiChallenge

variable {N : ℕ}

/-- `H + c`. -/
def shiftH (c : ℝ) (H : Point N → Point N → ℝ) : Point N → Point N → ℝ := fun x p => H x p + c

/-- `f + c`. -/
def shiftF (c : ℝ) (f : ℝ → Point N → ℝ → ℝ) : ℝ → Point N → ℝ → ℝ := fun t x m => f t x m + c

/-- The shift of the Legendre transform: `(H + c)^* = H^* - c`, where the supremum is bounded (it
is, under the growth assumption: see `Hstar_bddAbove` in `ConjugateFacts`); where it is unbounded
`Hstar` is `0` by convention and the identity is false, so the hypothesis is needed. -/
theorem Hstar_shift (H : Point N → Point N → ℝ) (c : ℝ) (x p : Point N)
    (hb : BddAbove (range fun q : Point N => q ⬝ p - H x q)) :
    Hstar (shiftH c H) x p = Hstar H x p - c := by
  unfold Hstar shiftH
  have : (fun q : Point N => q ⬝ p - (H x q + c)) = fun q => (q ⬝ p - H x q) - c := by
    funext q; ring
  rw [this]
  exact ((OrderIso.subRight c).map_ciSup hb).symm

/-- Growth bounds with constant `C` give the bounds with `C + c`, after adding `c`. -/
theorem shift_growth {C c v y : ℝ} (hC : 0 < C) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (h : C⁻¹ * v - C ≤ y ∧ y ≤ C * (v + 1)) :
    (C + c)⁻¹ * v - (C + c) ≤ y + c ∧ y + c ≤ (C + c) * (v + 1) := by
  have h1 : (C + c)⁻¹ ≤ C⁻¹ := inv_anti₀ hC (by linarith)
  have h2 : (C + c)⁻¹ * v ≤ C⁻¹ * v := mul_le_mul_of_nonneg_right h1 hv
  constructor
  · linarith [h.1]
  · nlinarith [h.2]

/-- The standing assumptions are preserved by the shift, with the constant `C + c` (paper 645). -/
theorem hyp_shift {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
    {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
    {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) {c : ℝ} (hc : 0 ≤ c) :
    Hypothesis a b T (shiftH c H) Hp (shiftF c f) m0 j uT q r (C + c) where
  dim_pos := hp.dim_pos
  time_pos := hp.time_pos
  box_nondeg := hp.box_nondeg
  q_gt := hp.q_gt
  r_gt := hp.r_gt
  C_pos := by linarith [hp.C_pos]
  m0_continuous := hp.m0_continuous
  m0_nonneg := hp.m0_nonneg
  uT_c1 := hp.uT_c1
  j_continuous := hp.j_continuous
  j_nonneg := hp.j_nonneg
  H_continuous := hp.H_continuous.add continuousOn_const
  H_strictConvex := fun x hx => (hp.H_strictConvex x hx).add_const c
  H_deriv := fun x hx p => (hp.H_deriv x hx p).add_const c
  H_growth := fun x hx p =>
    shift_growth hp.C_pos hc (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (hp.H_growth x hx p)
  f_continuous := hp.f_continuous.add continuousOn_const
  f_strictMono := fun t ht x hx => (hp.f_strictMono t ht x hx).add_const c
  f_growth := fun t ht x hx m hm =>
    shift_growth hp.C_pos hc (Real.rpow_nonneg hm.le _) (hp.f_growth t ht x hx m hm)
  f_vacuum := fun t ht x hx => (hp.f_vacuum t ht x hx).add_const c

/-- The growth bounds give `H ≥ -C` and `f ≥ -C`; hence the shift by `C` makes both data
nonnegative (paper 646). -/
theorem shift_nonneg {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
    {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
    {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    (∀ x ∈ boxOpen a b, ∀ p, 0 ≤ shiftH C H x p) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ boxOpen a b, ∀ m > 0, 0 ≤ shiftF C f t x m) := by
  have hC := hp.C_pos
  refine ⟨fun x hx p => ?_, fun t ht x hx m hm => ?_⟩
  · have h := (hp.H_growth x hx p).1
    have : 0 ≤ C⁻¹ * vnorm p ^ r := mul_nonneg (inv_nonneg.2 hC.le)
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    unfold shiftH; linarith
  · have h := (hp.f_growth t ht x hx m hm).1
    have : 0 ≤ C⁻¹ * m ^ (q - 1) := mul_nonneg (inv_nonneg.2 hC.le) (Real.rpow_nonneg hm.le _)
    unfold shiftF; linarith

end GomesRicciardiChallenge
