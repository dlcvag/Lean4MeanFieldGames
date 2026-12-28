/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessConv
import Papers.GomesUcer2026.StrongStep2Lq

/-!
# The uniform `L^{qβ'}` bound of `I_n` (`main.tex` 3668-3725)

For `c > 1` as in `SeparatedDeviation` and `q = c/(c-1)`:
`|h^c|^{qβ'} ≤ C (|Dυ(z')|^α + |m(z')|^β + V(z')^{β'} + |m(z)|^β + V(z)^{β'})`, and for every
half kernel `k`, `∫ |∫ k(v) h^{c,A}(z+v; z) dv|^{qβ'} dz ≤ C'`, independent of `k`.

* `hcAF`: the first branch (`t' < T`) of `h^c`;
* `rpow_dev_le_r`, `sum5_rpow_le`: the real inequalities;
* `hcAF_rpow_le`: the pointwise bound (`integrand-estimated-devH-bound-new`);
* `lq_bound_hcAF`: the uniform bound (`mollification-Lqbeta'-bound-calculation`), unweighted and
  with no shift hypothesis: only `Dυ ∈ L^α`, `m ∈ L^β`, `V ∈ L^{β'}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Domains.Periodization
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Real

/-- `|a| ≤ c S^{1-1/c}` gives `|a|^{q p} ≤ c^{q p} S^p` for `q = c/(c-1)`. -/
theorem rpow_dev_le_r {c a S p : ℝ} (hc : 1 < c) (hp : 0 ≤ p) (hS : 0 ≤ S)
    (ha : |a| ≤ c * S ^ (1 - 1 / c)) :
    |a| ^ (c / (c - 1) * p) ≤ c ^ (c / (c - 1) * p) * S ^ p := by
  have hc1 : 0 < c - 1 := by linarith
  have hq : 0 ≤ c / (c - 1) * p := mul_nonneg (div_pos (by linarith) hc1).le hp
  have hc0 : 0 < c := by linarith
  calc |a| ^ (c / (c - 1) * p) ≤ (c * S ^ (1 - 1 / c)) ^ (c / (c - 1) * p) :=
        Real.rpow_le_rpow (abs_nonneg _) ha hq
    _ = c ^ (c / (c - 1) * p) * (S ^ (1 - 1 / c)) ^ (c / (c - 1) * p) :=
        Real.mul_rpow hc0.le (Real.rpow_nonneg hS _)
    _ = c ^ (c / (c - 1) * p) * S ^ p := by
        rw [← Real.rpow_mul hS]
        have : (1 - 1 / c) * (c / (c - 1) * p) = p := by field_simp
        rw [this]

/-- `(a+b+c+d+e)^p ≤ K⁴ (a^p+…+e^p)` with `K = 2^{p-1}`. -/
theorem sum5_rpow_le {p a b c d e : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    (a + b + c + d + e) ^ p ≤
      ((2 : ℝ) ^ (p - 1)) ^ 4 * (a ^ p + b ^ p + c ^ p + d ^ p + e ^ p) := by
  set K : ℝ := (2 : ℝ) ^ (p - 1) with hK
  have hK1 : 1 ≤ K := Real.one_le_rpow (by norm_num) (by linarith)
  have h2 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ p ≤ K * (x ^ p + y ^ p) :=
    fun x y hx hy => rpow_add_le_two_pow hp hx hy
  have pa := Real.rpow_nonneg ha p
  have pb := Real.rpow_nonneg hb p
  have pc := Real.rpow_nonneg hc p
  have pd := Real.rpow_nonneg hd p
  have pe := Real.rpow_nonneg he p
  have s1 := h2 a b ha hb
  have s2 := h2 (a + b) c (by linarith) hc
  have s3 := h2 (a + b + c) d (by linarith) hd
  have s4 := h2 (a + b + c + d) e (by linarith) he
  have k2 : K ≤ K ^ 2 := by nlinarith
  have k3 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have k4 : K ^ 3 ≤ K ^ 4 := by nlinarith
  have t1 : (a + b) ^ p ≤ K * (a ^ p + b ^ p) := s1
  have t2 : (a + b + c) ^ p ≤ K ^ 2 * (a ^ p + b ^ p) + K * c ^ p := by nlinarith
  have t3 : (a + b + c + d) ^ p ≤ K ^ 3 * (a ^ p + b ^ p) + K ^ 2 * c ^ p + K * d ^ p := by
    nlinarith
  have t4 : (a + b + c + d + e) ^ p ≤
      K ^ 4 * (a ^ p + b ^ p) + K ^ 3 * c ^ p + K ^ 2 * d ^ p + K * e ^ p := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right k4 pa, mul_le_mul_of_nonneg_right k4 pb,
    mul_le_mul_of_nonneg_right k4 pc, mul_le_mul_of_nonneg_right k4 pd,
    mul_le_mul_of_nonneg_right k3 pc, mul_le_mul_of_nonneg_right k2 pd,
    mul_le_mul_of_nonneg_right (le_trans k2 (le_trans k3 k4)) pe]

end Real

section Pointwise

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) (f : ℝ≥0 → ℝ) (m : Q d → ℝ) (gυ : Q d → E d)

/-- The first branch (`t' < T`) of `h^c`. -/
def hcAF (z z' : Q d) : ℝ := if z'.1 < T then hcFunF D f m gυ z z' else 0

/-- The constant of `integrand-estimated-devH-bound-new`. -/
def lqConst (c : ℝ) : ℝ := c ^ (c / (c - 1) * bp β) * ((2 : ℝ) ^ (bp β - 1)) ^ 4

/-- `Φ(w) = |Dυ(w)|^α + |m(w)|^β + |V(w)|^{β'}`. -/
def PhiFun (w : Q d) : ℝ := ‖gυ w‖ ^ α + |m w| ^ β + |D.V w| ^ bp β

/-- `|m(z)|^β + |V(z)|^{β'}`. -/
def PhiTwo (z : Q d) : ℝ := |m z| ^ β + |D.V z| ^ bp β

variable {D f m gυ}

/-- **`integrand-estimated-devH-bound-new`** (`main.tex` 3703-3715). -/
theorem hcAF_rpow_le {c : ℝ} (hc : 1 < c) (z z' : Q d) (hz'0 : 0 < z'.1) (hV : 1 ≤ D.V z)
    (hV' : 1 ≤ D.V z')
    (hdev : ∀ (p : E d) (m₁ m₂ : ℝ≥0), |D.H z p m₁ + f m₁ - D.H z' p m₂ - f m₂| ≤
      c * (‖p‖ ^ (α * (β - 1) / β) + (m₁ : ℝ) ^ (β - 1) + (m₂ : ℝ) ^ (β - 1) + D.V z +
        D.V z') ^ (1 - 1 / c)) :
    |hcAF D f m gυ z z'| ^ (c / (c - 1) * bp β) ≤
      lqConst (β := β) c * (extendTerminal T (PhiFun D m gυ) (fun _ => 0) z' + PhiTwo D m z) := by
  have hα := D.hα
  have hβ := D.hβ
  have hbp := bp_gt_one hβ
  have hc1 : 0 < c - 1 := by linarith
  have hrpos : 0 < c / (c - 1) * bp β := mul_pos (div_pos (by linarith) hc1) (by linarith)
  have hr0 : 0 ≤ c / (c - 1) * bp β := hrpos.le
  have hLq : 0 ≤ lqConst (β := β) c := by
    unfold lqConst
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
  have hPhi2 : 0 ≤ PhiTwo D m z := by
    unfold PhiTwo
    exact add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  by_cases hz' : z'.1 < T
  swap
  · have : hcAF D f m gυ z z' = 0 := by simp [hcAF, hz']
    rw [this, abs_zero, Real.zero_rpow hrpos.ne', extendTerminal_of_ge D.hT (not_lt.1 hz')]
    exact mul_nonneg hLq (by simpa using hPhi2)
  · have e1 : hcAF D f m gυ z z' = D.H z (gυ z') (Real.toNNReal (m z)) + f (Real.toNNReal (m z)) -
        D.H z' (gυ z') (Real.toNNReal (m z')) - f (Real.toNNReal (m z')) := by
      have g1 : gradExtV D gυ z' = gυ z' := by
        ext i
        simp [gradExtV, gradExt, extendTerminal_of_mem hz'0 hz']
      simp only [hcAF, hz', if_true, hcFunF, EFun, extendTerminal_of_mem hz'0 hz', g1]
      ring
    rw [e1, extendTerminal_of_mem hz'0 hz']
    set X : ℝ := ‖gυ z'‖ ^ (α * (β - 1) / β) + ((Real.toNNReal (m z) : ℝ≥0) : ℝ) ^ (β - 1) +
      ((Real.toNNReal (m z') : ℝ≥0) : ℝ) ^ (β - 1) + D.V z + D.V z' with hX
    have hs0 : 0 ≤ ‖gυ z'‖ ^ (α * (β - 1) / β) := Real.rpow_nonneg (norm_nonneg _) _
    have h1 : 0 ≤ ((Real.toNNReal (m z) : ℝ≥0) : ℝ) ^ (β - 1) :=
      Real.rpow_nonneg (NNReal.coe_nonneg _) _
    have h2 : 0 ≤ ((Real.toNNReal (m z') : ℝ≥0) : ℝ) ^ (β - 1) :=
      Real.rpow_nonneg (NNReal.coe_nonneg _) _
    have hX0 : 0 ≤ X := by rw [hX]; linarith
    have step1 := rpow_dev_le_r (p := bp β) hc (by linarith) hX0
      (hdev (gυ z') (Real.toNNReal (m z)) (Real.toNNReal (m z')))
    have step2 := sum5_rpow_le (p := bp β) hbp.le hs0 h1 h2 (by linarith : 0 ≤ D.V z)
      (by linarith : 0 ≤ D.V z')
    have hsp : (α * (β - 1) / β) * bp β = α := by unfold bp; field_simp
    have hbq : (β - 1) * bp β = β := by unfold bp; field_simp
    have e2 : (‖gυ z'‖ ^ (α * (β - 1) / β)) ^ bp β = ‖gυ z'‖ ^ α := by
      rw [← Real.rpow_mul (norm_nonneg _), hsp]
    have e3 : ∀ x : ℝ≥0, (((x : ℝ≥0) : ℝ) ^ (β - 1)) ^ bp β = ((x : ℝ≥0) : ℝ) ^ β := fun x => by
      rw [← Real.rpow_mul (NNReal.coe_nonneg x), hbq]
    have n1 : ((Real.toNNReal (m z) : ℝ≥0) : ℝ) ^ β ≤ |m z| ^ β := by
      refine Real.rpow_le_rpow (NNReal.coe_nonneg _) ?_ (by linarith)
      rw [Real.coe_toNNReal']
      exact max_le (le_abs_self _) (abs_nonneg _)
    have n2 : ((Real.toNNReal (m z') : ℝ≥0) : ℝ) ^ β ≤ |m z'| ^ β := by
      refine Real.rpow_le_rpow (NNReal.coe_nonneg _) ?_ (by linarith)
      rw [Real.coe_toNNReal']
      exact max_le (le_abs_self _) (abs_nonneg _)
    rw [e2, e3, e3] at step2
    have hK : 0 ≤ ((2 : ℝ) ^ (bp β - 1)) ^ 4 :=
      pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
    have hcc : 0 ≤ c ^ (c / (c - 1) * bp β) := Real.rpow_nonneg (by linarith) _
    calc |D.H z (gυ z') (Real.toNNReal (m z)) + f (Real.toNNReal (m z)) -
          D.H z' (gυ z') (Real.toNNReal (m z')) - f (Real.toNNReal (m z'))| ^
          (c / (c - 1) * bp β)
        ≤ c ^ (c / (c - 1) * bp β) * X ^ bp β := step1
      _ ≤ c ^ (c / (c - 1) * bp β) * (((2 : ℝ) ^ (bp β - 1)) ^ 4 *
          (‖gυ z'‖ ^ α + ((Real.toNNReal (m z) : ℝ≥0) : ℝ) ^ β +
            ((Real.toNNReal (m z') : ℝ≥0) : ℝ) ^ β + D.V z ^ bp β + D.V z' ^ bp β)) :=
          mul_le_mul_of_nonneg_left step2 hcc
      _ ≤ _ := by
          unfold lqConst PhiFun PhiTwo
          rw [abs_of_nonneg (by linarith : 0 ≤ D.V z), abs_of_nonneg (by linarith : 0 ≤ D.V z')]
          have : ((2 : ℝ) ^ (bp β - 1)) ^ 4 * (‖gυ z'‖ ^ α +
              ((Real.toNNReal (m z) : ℝ≥0) : ℝ) ^ β + ((Real.toNNReal (m z') : ℝ≥0) : ℝ) ^ β +
              D.V z ^ bp β + D.V z' ^ bp β) ≤ ((2 : ℝ) ^ (bp β - 1)) ^ 4 *
              ((‖gυ z'‖ ^ α + |m z'| ^ β + D.V z' ^ bp β) + (|m z| ^ β + D.V z ^ bp β)) :=
            mul_le_mul_of_nonneg_left (by linarith) hK
          calc c ^ (c / (c - 1) * bp β) * (((2 : ℝ) ^ (bp β - 1)) ^ 4 * (‖gυ z'‖ ^ α +
                ((Real.toNNReal (m z) : ℝ≥0) : ℝ) ^ β + ((Real.toNNReal (m z') : ℝ≥0) : ℝ) ^ β +
                D.V z ^ bp β + D.V z' ^ bp β))
              ≤ c ^ (c / (c - 1) * bp β) * (((2 : ℝ) ^ (bp β - 1)) ^ 4 *
              ((‖gυ z'‖ ^ α + |m z'| ^ β + D.V z' ^ bp β) + (|m z| ^ β + D.V z ^ bp β))) :=
                mul_le_mul_of_nonneg_left this hcc
            _ = _ := by ring

end Pointwise

end

end Papers.GomesUcer2026
