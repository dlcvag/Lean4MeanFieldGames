/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# A dyadic telescoping estimate

If the averages `A ρ` of a function over balls satisfy `|A ρ - A (ρ / 2)| ≤ c ε ρ` for all
`ρ ≤ r₀` and `A ρ → 0` as `ρ → 0⁺`, then `|A r| ≤ 2 c ε r` for `r ≤ r₀`. This is the step of the
proof of Evans–Gariepy Theorem 6.2 that turns a Poincaré estimate into the bound on the mean.
-/

open Filter Topology

namespace AnalysisBase.Sobolev

/-- Dyadic telescoping: a geometric bound on consecutive differences bounds the value. -/
theorem abs_le_of_dyadic {A : ℝ → ℝ} {r₀ c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hstep : ∀ ρ, 0 < ρ → ρ ≤ r₀ → |A ρ - A (ρ / 2)| ≤ c * ε * ρ)
    (hlim : Tendsto A (𝓝[>] 0) (𝓝 0)) {r : ℝ} (hr : 0 < r) (hr0 : r ≤ r₀) :
    |A r| ≤ 2 * c * ε * r := by
  have key : ∀ K : ℕ, |A r - A (r / 2 ^ K)| ≤ c * ε * r * (2 - 2 / 2 ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hρ : 0 < r / 2 ^ K := by positivity
      have hρ0 : r / 2 ^ K ≤ r₀ := le_trans (div_le_self hr.le (one_le_pow₀ (by norm_num))) hr0
      have h1 := hstep _ hρ hρ0
      have e : r / 2 ^ K / 2 = r / 2 ^ (K + 1) := by rw [pow_succ]; field_simp
      rw [e] at h1
      calc |A r - A (r / 2 ^ (K + 1))|
          ≤ |A r - A (r / 2 ^ K)| + |A (r / 2 ^ K) - A (r / 2 ^ (K + 1))| := abs_sub_le _ _ _
        _ ≤ c * ε * r * (2 - 2 / 2 ^ K) + c * ε * (r / 2 ^ K) := add_le_add ih h1
        _ = c * ε * r * (2 - 2 / 2 ^ (K + 1)) := by rw [pow_succ]; field_simp; ring
  have hT : Tendsto (fun K : ℕ => r / 2 ^ K) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun K => ?_⟩
    · have := tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num)
      simpa using (tendsto_const_nhds (x := r)).div_atTop this
    · show (0 : ℝ) < r / 2 ^ K
      positivity
  have h2 : Tendsto (fun K : ℕ => A (r / 2 ^ K)) atTop (𝓝 0) := hlim.comp hT
  have h3 : Tendsto (fun K : ℕ => c * ε * r * (2 - 2 / 2 ^ K)) atTop (𝓝 (c * ε * r * 2)) := by
    have : Tendsto (fun K : ℕ => (2 : ℝ) / 2 ^ K) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num))
    simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub this))
  have h4 : Tendsto (fun K : ℕ => |A r - A (r / 2 ^ K)|) atTop (𝓝 |A r - 0|) :=
    (tendsto_const_nhds.sub h2).abs
  have := le_of_tendsto_of_tendsto h4 h3 (Eventually.of_forall key)
  simpa [mul_comm, mul_assoc, mul_left_comm] using this

end AnalysisBase.Sobolev
