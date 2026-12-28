# Report: `POWER-MAP-MONOTONE`

## What Was Stated and Proved

We defined `AnalysisBase.Monotone.powerMap` (`j_p(v) = ‖v‖ ^ (p - 2) • v`) and stated and proved
all requested properties (Items 1–7) in `lean/AnalysisBase/Monotone/PowerMap.lean`, with matching
proposals in `docs/proposals/POWER-MAP-MONOTONE.md`:

1. **Definition and value at zero:**
   - `powerMap p v := ‖v‖ ^ (p - 2) • v`
   - `powerMap_zero`: `powerMap p (0 : E) = 0` for all `p : ℝ` (via `smul_zero`).
2. **Norm and self-pairing (Item 1):**
   - `norm_powerMap`: `‖powerMap p v‖ = ‖v‖ ^ (p - 1)` for `1 < p`.
   - `inner_powerMap_self`: `inner ℝ (powerMap p v) v = ‖v‖ ^ p` for `1 < p`.
3. **Quantitative radial lower bound and monotonicity (Items 2 & 3):**
   - `inner_powerMap_sub_ge`:
     `(‖v‖ ^ (p - 1) - ‖w‖ ^ (p - 1)) * (‖v‖ - ‖w‖) ≤ inner ℝ (powerMap p v - powerMap p w) (v - w)`.
   - `inner_powerMap_sub_nonneg`:
     `0 ≤ inner ℝ (powerMap p v - powerMap p w) (v - w)`.
4. **Strict monotonicity (Item 4):**
   - `inner_powerMap_sub_eq_zero_iff`:
     `inner ℝ (powerMap p v - powerMap p w) (v - w) = 0 ↔ v = w`.
   - `inner_powerMap_sub_pos`:
     `v ≠ w → 0 < inner ℝ (powerMap p v - powerMap p w) (v - w)`.
5. **Continuity (Item 5):**
   - `continuous_powerMap`: `Continuous (powerMap p : E → E)` for `1 < p` (including at `0` when
     `1 < p < 2`).
6. **Scalar case `E = ℝ` (Item 6):**
   - `powerMap_real`: `powerMap p t = |t| ^ (p - 2) * t`.
   - `abs_rpow_sub_two_mul`: `|(|t| ^ (p - 2) * t)| = |t| ^ (p - 1)`.
   - `rpow_sub_two_mul_mul_self`: `(|t| ^ (p - 2) * t) * t = |t| ^ p`.
   - `rpow_sub_two_mul_sub_ge`:
     `(|t| ^ (p - 1) - |s| ^ (p - 1)) * (|t| - |s|) ≤ (|t| ^ (p - 2) * t - |s| ^ (p - 2) * s) * (t - s)`.
   - `rpow_sub_two_mul_sub_nonneg`: `0 ≤ (|t| ^ (p - 2) * t - |s| ^ (p - 2) * s) * (t - s)`.
   - `rpow_sub_two_mul_sub_eq_zero_iff`:
     `(|t| ^ (p - 2) * t - |s| ^ (p - 2) * s) * (t - s) = 0 ↔ t = s`.
   - `rpow_sub_two_mul_strictMono`: `StrictMono (fun t : ℝ => |t| ^ (p - 2) * t)`.
   - `continuous_rpow_sub_two_mul`: `Continuous (fun t : ℝ => |t| ^ (p - 2) * t)`.
7. **Cauchy–Schwarz and Young bounds (Item 7):**
   - `abs_inner_powerMap_le`: `|inner ℝ (powerMap p v) w| ≤ ‖v‖ ^ (p - 1) * ‖w‖`.
   - `abs_inner_powerMap_le_young`: for `hpq : p.HolderConjugate q`,
     `|inner ℝ (powerMap p v) w| ≤ ‖v‖ ^ p / q + ‖w‖ ^ p / p`.
   - `inner_powerMap_le_young`: for `hpq : p.HolderConjugate q`,
     `inner ℝ (powerMap p v) w ≤ ‖v‖ ^ p / q + ‖w‖ ^ p / p`.

## What Mathlib or the Library Already Had

- **`lean/AnalysisBase/Convex/GammaPower.lean`:** Already contained `norm_norm_rpow_smul`,
  `continuous_norm_rpow_smul`, `inner_norm_rpow_smul_sub_nonneg`, and a private
  `inner_norm_rpow_smul_self` for the inline expression `fun x : E => ‖x‖ ^ (γ - 2) • x`. Defining
  `powerMap p v := ‖v‖ ^ (p - 2) • v` makes `norm_powerMap`, `continuous_powerMap`, and
  `inner_powerMap_sub_nonneg` thin restatements of those library lemmas.
- **`Mathlib.Analysis.MeanInequalities`:** `Real.young_inequality_of_nonneg` and
  `Real.HolderConjugate.sub_one_mul_conj` give `abs_inner_powerMap_le_young` and
  `inner_powerMap_le_young` directly from `abs_inner_powerMap_le`.

## What We Are Unsure Of

- Nothing; all statements and proofs compiled cleanly without `sorry` and passed `check_axioms`.
