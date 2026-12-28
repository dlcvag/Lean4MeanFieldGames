# Report: MOUNTAIN-PASS

## Summary

Both the Deformation Theorem (Evans, *Partial Differential Equations*, 2nd ed., Section 8.5, Theorem 1, printed pp. 503–505) and the Mountain Pass Theorem (Section 8.5, Theorem 2, printed pp. 505–506) on a real Hilbert space have been stated in `docs/proposals/MOUNTAIN-PASS.md` and proved completely in `lean/AnalysisBase/FixedPoints/Deformation.lean` and `lean/AnalysisBase/FixedPoints/MountainPass.lean` (namespace `AnalysisBase.FixedPoints`), with no `sorry`, no extra axioms, and no metaprogramming.

## What was stated and proved

1. In `lean/AnalysisBase/FixedPoints/Deformation.lean`:
   - `SatisfiesPalaisSmale`: the Palais–Smale compactness condition (Evans §8.5, p. 502).
   - `deformation_theorem`: Evans §8.5, Theorem 1 (pp. 503–505), proving that if `I : H → ℝ` has Fréchet derivative `InnerProductSpace.toDual ℝ H (I' u)` everywhere, `I'` is Lipschitz on bounded subsets of `H`, `(I, I')` satisfies `SatisfiesPalaisSmale`, and `c` is not a critical value (`∀ u, I u = c → I' u ≠ 0`), then for all sufficiently small `ε > 0` there exist `0 < δ < ε` and a continuous deformation `η : [0, 1] × H → H` satisfying Evans's properties (i)–(iv).
2. In `lean/AnalysisBase/FixedPoints/MountainPass.lean`:
   - `mountainPass_theorem`: Evans §8.5, Theorem 2 (pp. 505–506), proving that under the same regularity and Palais–Smale assumptions together with `I 0 = 0`, `∀ u, ‖u‖ = r → α ≤ I u` (`r, α > 0`), and `∃ v, r < ‖v‖ ∧ I v ≤ 0`, the minimax level `c := inf_{g ∈ Γ} sup_{t ∈ [0, 1]} I(g(t))` satisfies `α ≤ c` (hence is a genuine infimum and strictly positive) and is a critical value of `I` (`∃ u : H, I u = c ∧ I' u = 0`).

## New definitions needing owner approval

One new definition is introduced in `lean/AnalysisBase/FixedPoints/Deformation.lean` (none under `Spec/` or `Interface/`):

1. `AnalysisBase.FixedPoints.SatisfiesPalaisSmale`:
   `∀ u : ℕ → H, Bornology.IsBounded (Set.range (I ∘ u)) → Tendsto (I' ∘ u) atTop (𝓝 0) → ∃ (φ : ℕ → ℕ) (u₀ : H), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 u₀)`.

## What Mathlib and the library already had (and what was missing)

- `AnalysisBase.TimeSpaces.CauchyLipschitz` (`exists_unique_global_cauchy_lipschitz`, `lipschitz_flow_stability`) and `AnalysisBase.FunctionalAnalysis.GlobalCauchyLipschitz`: provide global existence, uniqueness, and stability on `[0, ∞)` for **globally** Lipschitz vector fields `F : E → E`.
- What was missing for Evans's Deformation Theorem: the downhill vector field `V(u) = -g(u) h(‖I'(u)‖) I'(u)` is bounded (`‖V u‖ ≤ 1`) and Lipschitz on bounded subsets of `H`, rather than globally Lipschitz. We bridged this in `Deformation.lean` via the `2`-Lipschitz radial projection `projBall R` onto `closedBall 0 R`, obtaining globally Lipschitz cut-off vector fields `V ∘ projBall R` whose flows stay inside `closedBall 0 (R - 1)` on `[0, 1]` for initial data in `closedBall 0 (R - 2)`.
- Mathlib: `dist_le_of_trajectories_ODE`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`, `antitoneOn_of_hasDerivWithinAt_nonpos`, `Metric.lipschitz_infDist_pt`, `Metric.infDist_lt_iff`, `intermediate_value_Icc`, `IsCompact.bddAbove`, `exists_lt_of_csInf_lt`.

## Notes on edge cases and formalization details

- In Evans's Step 2 (p. 504), the cutoff `g(u) = dist(u, A) / (dist(u, A) + dist(u, B))` requires both `A` and `B` to be nonempty (in Mathlib, `Metric.infDist u ∅ = 0`). We handle the two empty-set edge cases cleanly: if `B = ∅`, the identity deformation `η t u = u` trivially satisfies (i)–(iv); if `B.Nonempty` and `A = ∅`, the constant cutoff `g ≡ 1` satisfies all requirements (with (ii) vacuous).
- In `mountainPass_theorem`, we prove `α ≤ c` explicitly using the Intermediate Value Theorem on `t ↦ ‖g t‖` and the straight-line path `t ↦ t • v` for nonemptiness of `Γ`, ensuring `sInf` is a genuine infimum and `c > 0`.

## What is left / uncertainties

Nothing is left unproved for this packet.

## Verification

- `lake build AnalysisBase.FixedPoints.Deformation AnalysisBase.FixedPoints.MountainPass check_axioms`: succeeded with zero errors and zero style warnings.
- `lake exe check_axioms AnalysisBase.FixedPoints.Deformation`: `check_axioms: OK (63 declarations)`.
- `lake exe check_axioms AnalysisBase.FixedPoints.MountainPass`: `check_axioms: OK (68 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11253 declarations in 471 modules)`, `check_axioms: OK (10414 declarations)`, `coherence: 462 notes, 0 problems`; the pre-existing `status_edition` LaTeX Unicode warning in `Interval-Dirichlet-Comparison.tex` is unrelated to this packet).
