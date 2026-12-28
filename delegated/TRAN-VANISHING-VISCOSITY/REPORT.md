# Report: TRAN-VANISHING-VISCOSITY

## Summary

Formalized Theorem 1.13 (`Existence of viscosity solution via vanishing viscosity method.`,
`chapter1-HJ.tex`, lines 659–675; proof lines 677–700) of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, in `lean/PDEBase/HamiltonJacobi/VanishingViscosity.lean`.

## Results stated and proved

Matching the exact signatures in `docs/proposals/TRAN-VANISHING-VISCOSITY.md`:

1. `PDEBase.HamiltonJacobi.viscositySolution_of_vanishing_viscosity`:
   PDE passage — if `H` is continuous, `ε_k > 0` with `ε_k → 0`, and `u_k` are solutions of
   `∂_t u_k + H(D_x u_k) = ε_k Δ_x u_k` on `(0, ∞) × ℝ^d` (continuous on `(0, ∞) × ℝ^d`,
   differentiable in `t`, and `C²` in `x`) converging locally uniformly on `(0, ∞) × ℝ^d` to `u`,
   then `u` is a viscosity solution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝ^d`.
2. `PDEBase.HamiltonJacobi.exists_vanishing_viscosity_limit`:
   Full Theorem 1.13 — given in addition continuity up to `t = 0`, initial datum
   `u_k(0, x) = u₀(x)`, and the uniform derivative bound `|∂_t u_k| + ‖D_x u_k‖ ≤ C` on
   `(0, ∞) × ℝ^d`, there exist a strictly increasing subsequence `σ` and a continuous function
   `u` on `[0, ∞) × ℝ^d` such that `u_{σ j} → u` locally uniformly on `[0, ∞) × ℝ^d`,
   `u(0, x) = u₀(x)` for all `x`, and `u` is a viscosity solution on `(0, ∞) × ℝ^d`.

## Library and Mathlib search

- Verified `StrictExtremaStability.lean` is present in the clone (and proved the open-set
  space-time version of Lemma 1.12 privately in `VanishingViscosity.lean` for
  `TendstoLocallyUniformlyOn` on `Set.Ioi 0 ×ˢ Set.univ`).
- Reused `isViscositySubsolution_iff_contDiffOn_infty` from
  `PDEBase.HamiltonJacobi.ViscosityBasics`, Mathlib's `Laplacian.laplacian`
  (`InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`,
  `InnerProductSpace.laplacian_neg`), and Mathlib's `BoundedContinuousFunction.arzela_ascoli`.
- No vanishing-viscosity theorem existed in `lean/` or Mathlib.

## Proof fidelity

- **Part 1 (PDE passage)**: follows Tran's proof (lines 682–699) step by step:
  1. Switch to `C^∞` test functions via `isViscositySubsolution_iff_contDiffOn_infty`.
  2. Perturb `φ` by `(t - t₀)² + ‖x - x₀‖²` to obtain a strict local maximum with unchanged first
     derivative.
  3. Apply the space-time form of Lemma 1.12 to get local maxima `z m → (t₀, x₀)` of
     `u_{σ m} - ψ`.
  4. Match time and spatial first derivatives at `z m`, prove `Δ(u_{σ m} - ψ) ≤ 0` via the 1D
     second-derivative test along each orthonormal basis direction, substitute into the viscous
     equation, and pass to the limit `m → ∞` using continuity of `Δ_x ψ` and `ε_{σ m} → 0`.
  5. Deduce the supersolution property by negation duality (`u ↦ -u`, `H(p) ↦ -H(-p)`).
- **Part 2 (Compactness & existence)**: follows Tran's Arzelà–Ascoli argument (line 678):
  derives the uniform `2 C`-Lipschitz bound on `[0, ∞) × ℝ^d` from `|∂_t u_k| + ‖D_x u_k‖ ≤ C`,
  applies `BoundedContinuousFunction.arzela_ascoli` on each exhausting compact cylinder
  `K_m = [0, m + 1] × closedBall 0 (m + 1)`, extracts a diagonal subsequence `σ`, identifies the
  limit `u` via `limUnder`, verifies `u(0, x) = u₀(x)`, and invokes Part 1.

## New definitions

None.

## Source misprints

None observed in `chapter1-HJ.tex`, lines 659–700.

## Files written

- `lean/PDEBase/HamiltonJacobi/VanishingViscosity.lean`
- `docs/proposals/TRAN-VANISHING-VISCOSITY.md`
- `delegated/TRAN-VANISHING-VISCOSITY/REPORT.md`

## Verification

- `lake build PDEBase.HamiltonJacobi.VanishingViscosity check_axioms` (via `mfg.py with-slot`):
  succeeded with no `sorry`.
- `lake exe check_axioms PDEBase.HamiltonJacobi.VanishingViscosity`:
  `check_axioms: OK (55 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (17070 declarations in 726 modules)`,
  `check_axioms: OK (13469 declarations)`, `coherence: 986 notes, 0 problems`; pre-existing
  non-fatal `status_edition` LaTeX warning on an unrelated file).
