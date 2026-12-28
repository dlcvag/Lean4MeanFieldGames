# Report: `GPV-BOCHNER-HOPF-COLE-CONTRACT`

## Summary

Created the public contract (6 vault notes and 2 challenge modules with `.json` configurations) for the proved library modules `PDEBase.HamiltonJacobi.BochnerIdentity` and `PDEBase.HamiltonJacobi.HopfCole`. No files under `lean/` were modified.

## Files written

### Challenge modules and configurations
- `Challenges/PDEBase/HamiltonJacobi/BochnerIdentity.lean`
- `Challenges/PDEBase/HamiltonJacobi/BochnerIdentity.json`
  - Targets:
    - `PDEBase.HamiltonJacobi.hasFDerivAt_norm_gradient_sq`
    - `PDEBase.HamiltonJacobi.laplacian_norm_gradient_sq`
    - `PDEBase.HamiltonJacobi.bernstein_identity_stationary_hj`
- `Challenges/PDEBase/HamiltonJacobi/HopfCole.lean`
- `Challenges/PDEBase/HamiltonJacobi/HopfCole.json`
  - Targets:
    - `PDEBase.HamiltonJacobi.laplacian_neg_log`
    - `PDEBase.HamiltonJacobi.hopf_cole_iff`
    - `PDEBase.HamiltonJacobi.hopf_cole_fokker_planck_iff`

### Vault notes
All 6 notes are in `vault/PDEBase/HamiltonJacobi/` with canonical bibliography key `GPV` (Gomes, Pimentel, Voskanyan, *Regularity Theory for Mean-Field Game Systems*, 2016, verified in `bibliography/mfgv10_nn.bib`) and `authored_by: ["antigravity"]`:
- `vault/PDEBase/HamiltonJacobi/FDeriv-Norm-Gradient-Squared.md` → `PDEBase.HamiltonJacobi.hasFDerivAt_norm_gradient_sq`
- `vault/PDEBase/HamiltonJacobi/Bochner-Identity-Euclidean.md` → `PDEBase.HamiltonJacobi.laplacian_norm_gradient_sq`
- `vault/PDEBase/HamiltonJacobi/Bernstein-Identity-Stationary-HJ.md` → `PDEBase.HamiltonJacobi.bernstein_identity_stationary_hj`
- `vault/PDEBase/HamiltonJacobi/Laplacian-Neg-Log.md` → `PDEBase.HamiltonJacobi.laplacian_neg_log`
- `vault/PDEBase/HamiltonJacobi/Hopf-Cole-Pointwise-Equivalence.md` → `PDEBase.HamiltonJacobi.hopf_cole_iff`
- `vault/PDEBase/HamiltonJacobi/Hopf-Cole-Fokker-Planck-Equivalence.md` → `PDEBase.HamiltonJacobi.hopf_cole_fokker_planck_iff`

## Omissions, unmatched declarations, and blocking definitions

- **Results left out:** None. All 6 proposed notes match proved public theorems in the two modules one-to-one.
- **Headline results with no note name:** None. All remaining declarations in both modules are `private` helper lemmas.
- **Definitions blocking challenges:** None. All 6 theorem signatures use only Mathlib primitives (`ContDiffAt`, `HasFDerivAt`, `HasGradientAt`, `HasDerivAt`, `fderiv`, `gradient`, `Δ`, `Real.log`, `EuclideanSpace`, `EuclideanSpace.single`, `Fin`, `𝓝`, `∀ᶠ`); neither module introduces new public definitions.
- **Missing bibliography keys:** None (`GPV` is present in `bibliography/mfgv10_nn.bib`).

## Checks run

1. **Challenge builds (one at a time):**
   - `lake build Challenges.PDEBase.HamiltonJacobi.BochnerIdentity` — succeeded (exit code 0; only the expected `sorry` warnings and Mathlib module-system notice).
   - `lake build Challenges.PDEBase.HamiltonJacobi.HopfCole` — succeeded (exit code 0; only the expected `sorry` warnings and Mathlib module-system notice).
2. **Exact signature match:** Verified character-for-character equality between all 6 theorem signatures in `Challenges/PDEBase/HamiltonJacobi/{BochnerIdentity,HopfCole}.lean` and `lean/PDEBase/HamiltonJacobi/{BochnerIdentity,HopfCole}.lean`, with no file-level `variable` or `universe` lines and only `import Mathlib`.
3. **Read-only Python validation (`tools/project.py`, `tools/book.py`):**
   - `project.load_notes` loaded all 6 notes with valid JSON front matter, no `task` field, and only the four handwritten sections (`Statement`, `Why it matters`, `Proof idea`, `Fidelity`).
   - `project.load_challenges` loaded both challenge configs cleanly.
   - `project.bibliography_keys` confirmed `GPV` is a canonical key.
   - `book.check_statement` returned `[]` (no errors) for all 6 notes, and `book.fragment` rendered all 6 notes cleanly.

## Vacuity and fidelity findings

None of the 6 statements is vacuous, false, or subject to junk-value bugs:
- **`hasFDerivAt_norm_gradient_sq`:** `ContDiffAt ℝ 2 u x` ensures genuine `gradient u x` and `fderiv ℝ (fderiv ℝ u) x`; `HasFDerivAt` proves differentiability as well as the value. Satisfiable for all `d : ℕ` (at `d = 0` both sides are `0`).
- **`laplacian_norm_gradient_sq`:** `ContDiffAt ℝ 3 u x` ensures `y ↦ ‖gradient u y‖ ^ 2` is `C^2` at `x` and `Δ u` is `C^1` at `x`, so `Δ (‖gradient u ·‖ ^ 2) x`, `gradient (Δ u) x`, and the Hessian entries are all genuine.
- **`bernstein_identity_stationary_hj`:** `ContDiffAt ℝ 3 u x` ensures genuine derivatives in `hhj` on a neighborhood of `x` and at `x`; `HasGradientAt V dV x` ensures `dV` is the genuine gradient of `V` at `x`; division is only by `2`; satisfiable for any smooth `u` by choosing `V := Hbar + Δ u - ‖∇u‖^2 / 2`.
- **`laplacian_neg_log`:** `0 < w x` and `ContDiffAt ℝ 2 w x` ensure `w > 0` on a neighborhood of `x`, so `Real.log (w y)` is the genuine logarithm near `x`, `y ↦ -Real.log (w y)` is `C^2` at `x`, and division by `w x` is non-vacuous.
- **`hopf_cole_iff`:** `0 < w (x, t)` prevents division by zero and combines with `hw_x` and `hw_t` to keep `w > 0` on spatial and temporal neighborhoods of `(x, t)`, ensuring genuine spatial gradients/Laplacians and a genuine time derivative via `HasDerivAt`.
- **`hopf_cole_fokker_planck_iff`:** `0 < m (x, T - t)`, `hm_x`, `hm_t`, and `hb_x` ensure all logarithms, divisions, gradients, Laplacians, time derivatives, and both spatial divergences (including `fderiv ℝ (fun y => m (y, T - t) • b (y, T - t)) x`, since both factors are differentiable at `x`) are genuine.

**Differences from GPV (2016) (recorded in each note's `## Fidelity` section):**
- All 6 results are formalized locally/pointwise on `EuclideanSpace ℝ (Fin d)` for general `d : ℕ` under minimal local regularity (`ContDiffAt`, `HasDerivAt`, `HasGradientAt`, `HasFDerivAt`), whereas GPV (2016) works with smooth periodic functions on $\mathbb{T}^d$ (Section 3.3, pp. 25–26; Section 5.5, p. 58).
- `laplacian_norm_gradient_sq` and `bernstein_identity_stationary_hj` formalize the pointwise identities used in Lemma 3.10 and eq. (3.19) rather than the torus integral inequalities of Lemma 3.10 or the global gradient bound of Theorem 3.11.
- `laplacian_neg_log`, `hopf_cole_iff`, and `hopf_cole_fokker_planck_iff` formalize the pointwise Hopf–Cole identities and PDE equivalences used in Theorem 5.14 rather than the global a priori estimates of Theorem 5.14 on $\mathbb{T}^d \times [0, T]$.

## Uncertainties

None.
