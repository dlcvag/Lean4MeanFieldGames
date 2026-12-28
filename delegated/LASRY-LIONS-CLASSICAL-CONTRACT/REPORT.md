# Report: `LASRY-LIONS-CLASSICAL-CONTRACT`

## Summary

Created the public contract for the five proved modules of `LASRY-LIONS-CLASSICAL` without modifying any file under `lean/`:

- **27 vault notes** written under `vault/MFG/Uniqueness/` (3 definitions and 24 theorems), matching all 27 public declarations in the five proved modules.
- **3 challenge modules** (`.lean` + `.json`, 6 targets total) written under `Challenges/MFG/Uniqueness/` and built one at a time with `lake build`.
- **1 script-extracted note name omitted** (`Vacuous-Integral.md`), because it matches no Lean declaration.
- **18 proved theorems omitted from challenges** (and **2 empty challenge modules omitted**) because their signatures reference definitions outside `Spec/` and `Interface/`.

---

## Notes Written (27)

### Definitions (3, no `challenge` field)
1. `vault/MFG/Uniqueness/Lasry-Lions-Monotone-Condition.md` → `MFG.Uniqueness.IsLasryLionsMonotone`
2. `vault/MFG/Uniqueness/Euclidean-Spatial-Laplacian.md` → `MFG.Uniqueness.spatialLaplacian`
3. `vault/MFG/Uniqueness/Euclidean-Spatial-Gradient.md` → `MFG.Uniqueness.spatialGrad`

### Theorems with challenges (6)
4. `vault/MFG/Uniqueness/Bregman-Lasry-Lions-Identity.md` → `MFG.Uniqueness.bregman_lasryLions_identity` (`Challenges.MFG.Uniqueness.LasryLionsMonotone`)
5. `vault/MFG/Uniqueness/Bregman-Lasry-Lions-Nonnegativity.md` → `MFG.Uniqueness.bregman_lasryLions_nonneg` (`Challenges.MFG.Uniqueness.LasryLionsMonotone`)
6. `vault/MFG/Uniqueness/Cylinder-First-Order-HJB-Comparison.md` → `MFG.Uniqueness.cylinder_firstOrder_hjb_comparison` (`Challenges.MFG.Uniqueness.TimeDependentComparison`)
7. `vault/MFG/Uniqueness/Cylinder-First-Order-HJB-Unique.md` → `MFG.Uniqueness.cylinder_firstOrder_hjb_unique` (`Challenges.MFG.Uniqueness.TimeDependentComparison`)
8. `vault/MFG/Uniqueness/Cylinder-First-Order-Lasry-Lions-Pairing.md` → `MFG.Uniqueness.cylinder_firstOrder_lasryLions_pairing` (`Challenges.MFG.Uniqueness.TimeDependent`)
9. `vault/MFG/Uniqueness/Spacetime-Coupling-Pos-Of-StrictMono.md` → `MFG.Uniqueness.spacetime_coupling_pos_of_strictMono` (`Challenges.MFG.Uniqueness.TimeDependent`)

### Theorems without challenges (18, blocked by definitions outside `Spec/` and `Interface/`)
10. `vault/MFG/Uniqueness/Lasry-Lions-Antitone-In-Density.md` → `MFG.Uniqueness.lasryLions_antitone_in_m`
11. `vault/MFG/Uniqueness/Lasry-Lions-Momentum-Gradient-Monotone.md` → `MFG.Uniqueness.lasryLions_dpH_monotone_in_p`
12. `vault/MFG/Uniqueness/Periodic-Cell-Laplacian-IBP-C2.md` → `MFG.Uniqueness.periodic_cell_laplacian_ibp_c2`
13. `vault/MFG/Uniqueness/Stationary-Weak-Fokker-Planck-Of-Classical.md` → `MFG.Uniqueness.stationary_weakFP_of_classical`
14. `vault/MFG/Uniqueness/Stationary-Lasry-Lions-Pairing.md` → `MFG.Uniqueness.stationary_lasryLions_pairing`
15. `vault/MFG/Uniqueness/Stationary-MFG-Unique-Density.md` → `MFG.Uniqueness.stationary_mfg_unique_density`
16. `vault/MFG/Uniqueness/Stationary-Nonseparated-Lasry-Lions-Pairing.md` → `MFG.Uniqueness.stationary_nonseparated_lasryLions_pairing`
17. `vault/MFG/Uniqueness/Stationary-Nonseparated-MFG-Unique.md` → `MFG.Uniqueness.stationary_nonseparated_mfg_unique`
18. `vault/MFG/Uniqueness/Periodic-Max-Grad-Zero-Laplacian-Nonpos.md` → `MFG.Uniqueness.periodic_max_grad_zero_laplacian_nonpos`
19. `vault/MFG/Uniqueness/Stationary-Discounted-HJB-Comparison.md` → `MFG.Uniqueness.stationary_discounted_hjb_comparison`
20. `vault/MFG/Uniqueness/Stationary-Discounted-HJB-Unique.md` → `MFG.Uniqueness.stationary_discounted_hjb_unique`
21. `vault/MFG/Uniqueness/Stationary-Ergodic-HJB-Unique-Lambda.md` → `MFG.Uniqueness.stationary_ergodic_hjb_unique_lambda`
22. `vault/MFG/Uniqueness/Stationary-MFG-Unique-Grad-And-Value-Mod-Const.md` → `MFG.Uniqueness.stationary_mfg_unique_grad_and_u_mod_const`
23. `vault/MFG/Uniqueness/Periodic-Second-Order-HJB-Comparison.md` → `MFG.Uniqueness.periodic_secondOrder_hjb_comparison`
24. `vault/MFG/Uniqueness/Periodic-Second-Order-HJB-Unique.md` → `MFG.Uniqueness.periodic_secondOrder_hjb_unique`
25. `vault/MFG/Uniqueness/Periodic-Weak-Fokker-Planck-Of-Classical.md` → `MFG.Uniqueness.periodic_weakFP_of_classical`
26. `vault/MFG/Uniqueness/Periodic-Second-Order-Lasry-Lions-Pairing.md` → `MFG.Uniqueness.periodic_secondOrder_lasryLions_pairing`
27. `vault/MFG/Uniqueness/Periodic-MFG-Unique-Classical.md` → `MFG.Uniqueness.periodic_mfg_unique_classical`

---

## Omitted Note Names & Unmatched Headline Results

- **Omitted note name:** `vault/MFG/Uniqueness/Vacuous-Integral.md` was left out because it is a script-extracted false positive from `### F1. Vacuous-Integral Counterexample...` in `docs/proposals/LASRY-LIONS-CLASSICAL.md` and matches no Lean declaration in any of the five modules.
- **Unmatched headline results:** None. Every public declaration in all five proved modules corresponds to one of the 27 notes above.

---

## Challenges Written, Built, and Blocked

### Challenge modules created and built (3 modules, 6 targets)
1. `Challenges/MFG/Uniqueness/LasryLionsMonotone.lean` & `.json`
   - Targets: `MFG.Uniqueness.bregman_lasryLions_identity`, `MFG.Uniqueness.bregman_lasryLions_nonneg`
   - Imports: `Mathlib`
   - Built with `lake build Challenges.MFG.Uniqueness.LasryLionsMonotone` (succeeded).
2. `Challenges/MFG/Uniqueness/TimeDependentComparison.lean` & `.json`
   - Targets: `MFG.Uniqueness.cylinder_firstOrder_hjb_comparison`, `MFG.Uniqueness.cylinder_firstOrder_hjb_unique`
   - Imports: `Mathlib`, `AnalysisBase.Spec.Sobolev.Cylinder`
   - Built with `lake build Challenges.MFG.Uniqueness.TimeDependentComparison` (succeeded).
3. `Challenges/MFG/Uniqueness/TimeDependent.lean` & `.json`
   - Targets: `MFG.Uniqueness.cylinder_firstOrder_lasryLions_pairing`, `MFG.Uniqueness.spacetime_coupling_pos_of_strictMono`
   - Imports: `Mathlib`, `AnalysisBase.Spec.Domains.Torus`, `AnalysisBase.Spec.Sobolev.Cylinder`
   - Built with `lake build Challenges.MFG.Uniqueness.TimeDependent` (succeeded).

### Definitions blocking challenges (outside `Spec/` and `Interface/`)
Three helper definitions live in production modules rather than `Spec/` or `Interface/`:
- `MFG.Uniqueness.IsLasryLionsMonotone` (defined in `lean/MFG/Uniqueness/LasryLionsMonotone.lean`)
- `MFG.Uniqueness.spatialLaplacian` (defined in `lean/MFG/Uniqueness/LasryLionsMonotone.lean`)
- `MFG.Uniqueness.spatialGrad` (defined in `lean/MFG/Uniqueness/StationaryDensity.lean`)

Because challenges may import only `Mathlib`, `Spec/`, and `Interface/`, the following 18 theorems were left out of challenges (and their notes omit the `challenge` field):
- From `LasryLionsMonotone.lean`: `lasryLions_antitone_in_m`, `lasryLions_dpH_monotone_in_p` (blocked by `IsLasryLionsMonotone`), `periodic_cell_laplacian_ibp_c2` (blocked by `spatialLaplacian`).
- From `StationaryDensity.lean` (all 5 theorems blocked → no challenge `.lean`/`.json` created): `stationary_weakFP_of_classical`, `stationary_lasryLions_pairing`, `stationary_mfg_unique_density`, `stationary_nonseparated_lasryLions_pairing` (blocked by `spatialLaplacian`, `spatialGrad`), `stationary_nonseparated_mfg_unique` (blocked by `IsLasryLionsMonotone`, `spatialLaplacian`, `spatialGrad`).
- From `StationaryValue.lean` (all 5 theorems blocked → no challenge `.lean`/`.json` created): `periodic_max_grad_zero_laplacian_nonpos`, `stationary_discounted_hjb_comparison`, `stationary_discounted_hjb_unique`, `stationary_ergodic_hjb_unique_lambda`, `stationary_mfg_unique_grad_and_u_mod_const` (blocked by `spatialLaplacian`, `spatialGrad`).
- From `TimeDependentComparison.lean`: `periodic_secondOrder_hjb_comparison`, `periodic_secondOrder_hjb_unique` (blocked by `spatialLaplacian`, `spatialGrad`).
- From `TimeDependent.lean`: `periodic_weakFP_of_classical`, `periodic_secondOrder_lasryLions_pairing`, `periodic_mfg_unique_classical` (blocked by `spatialLaplacian`, `spatialGrad`).

Once those three definitions are promoted into `lean/MFG/Spec/` (or `AnalysisBase/Spec/`), all 18 remaining theorems can be added to challenges.

---

## Bibliography Note

- `Stationary-Nonseparated-Lasry-Lions-Pairing.md` and `Stationary-Nonseparated-MFG-Unique.md` cite the canonical key `ferreiraSolvingMeanFieldGames2025` in `sources`.

---

## Vacuity and Fidelity Audit

All 27 declarations were audited against their Lean signatures and proofs for vacuity (`fderiv` = 0, `∫` = 0, `/ 0` = 0, unsatisfiable hypotheses) and mathematical fidelity to sources:

- **No vacuous or false statements were found.** Every `C¹`/`C²` theorem supplies sufficient `ContDiff` regularity for all Fréchet derivatives to be genuine, and every integral theorem supplies continuity (on compact closures `[0, 1]^d` or `[0, T] × [0, 1]^d`) or explicit `Integrable` / `MemLp ... ⊤` hypotheses so all Bochner integrals are genuine.
- **Subtleties worth noting:**
  1. `cylinder_firstOrder_lasryLions_pairing` and `periodic_secondOrder_lasryLions_pairing` do not assume `0 < T` (or `0 ≤ T`); when `T ≤ 0`, `Ioo 0 T = ∅`, so the conclusion holds trivially as `0 = 0` (still mathematically true).
  2. In `cylinder_firstOrder_lasryLions_pairing`, `F` and `H₀` are not individually assumed integrable, yet the combined conclusion integrand IS genuinely integrable on `cylinderMeasure d T` because `hHJB₁` and `hHJB₂` equate it a.e. to the negated difference of the two integrable weak-FP integrands.
  3. In `stationary_lasryLions_pairing`, `_hm₁_per` and `_hm₂_per` are unused in the proof (weak FP is already given on `euclideanCell d`), and in `stationary_nonseparated_mfg_unique`, `hLL` is implied by `hLL_strict`. Both are harmless.
  4. `IsLasryLionsMonotone` takes `DpH` as an independent vector-field argument without requiring `HasGradientAt`, so `lasryLions_dpH_monotone_in_p` concludes monotonicity of `DpH` rather than convexity of `H`.
  5. `periodic_secondOrder_hjb_comparison` uses the smooth linear barrier `δ (T - t)` rather than `δ / t` from Gomes–Pimentel–Voskanyan (2016), Proposition 3.1 (p. 19), avoiding division by zero at `t = 0` while preserving the exact statement on `[0, T)`.

---

## Checks Run

- `lake build Challenges.MFG.Uniqueness.LasryLionsMonotone` — passed.
- `lake build Challenges.MFG.Uniqueness.TimeDependentComparison` — passed.
- `lake build Challenges.MFG.Uniqueness.TimeDependent` — passed.
- Read-only Python verification via `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`): all 27 notes passed front-matter, canonical citekey, wikilink, Statement-syntax, LaTeX-fragment, required project-definition link, and exact character-for-character challenge-signature checks with zero errors.
