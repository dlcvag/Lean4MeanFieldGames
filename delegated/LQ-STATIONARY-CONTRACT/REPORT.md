# Report: `LQ-STATIONARY-CONTRACT`

## Summary

Created the full public contract (10 vault notes, 2 challenge `.lean` files, and 2 challenge `.json` configurations) for the two proved modules `lean/MFG/LinearQuadratic/StationaryIsotropic.lean` and `lean/MFG/LinearQuadratic/TorusQuadratic.lean`, without modifying any file under `lean/`.

## Notes written

All 10 note names in `packet.toml` matched an actual proved theorem in the two modules and were written under `vault/MFG/LinearQuadratic/`:

1. `Gibbs-Boltzmann-Stationary-Fokker-Planck.md` → `MFG.LinearQuadratic.gaussian_boltzmann_stationary_fp`
2. `Stationary-Gaussian-Quadratic-MFG-Exists.md` → `MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_exists`
3. `Stationary-Gaussian-Quadratic-MFG-Iff.md` → `MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_iff`
4. `Ergodic-LQG-MFG-Isotropic-Exists.md` → `MFG.LinearQuadratic.ergodic_lqg_mfg_isotropic_exists`
5. `Mean-Quadratic-Coupling-Lasry-Lions-Identity.md` → `MFG.LinearQuadratic.mean_quadratic_coupling_lasry_lions_identity`
6. `Ergodic-LQG-MFG-Equilibrium-Iff.md` → `MFG.LinearQuadratic.ergodic_lqg_mfg_equilibrium_iff`
7. `Torus-First-Order-Quadratic-Gibbs-Exists.md` → `MFG.LinearQuadratic.torus_first_order_quadratic_gibbs_exists`
8. `Torus-Second-Order-Quadratic-Gibbs-Exists.md` → `MFG.LinearQuadratic.torus_second_order_quadratic_gibbs_exists`
9. `Torus-Quadratic-Hopf-Cole-FP-Reduction.md` → `MFG.LinearQuadratic.torus_quadratic_hopf_cole_fp_reduction`
10. `Torus-Quadratic-MFG-Uniqueness.md` → `MFG.LinearQuadratic.torus_quadratic_mfg_uniqueness`

All four `TorusQuadratic` notes link `[[Smooth-Periodic-Function]]` for `AnalysisBase.Domains.IsPeriodic`, and the three that integrate over `AnalysisBase.Domains.euclideanCell` also link `[[Torus-Measure]]`. Canonical bibliography keys `GPV`, `MR2928378`, and `BP` were verified against `bibliography/` via `tools/project.py`.

## Challenges written and built

Both challenge modules and their JSON configs were created, with all 10 theorem signatures verified to match the proved declarations character-for-character and no file-level `variable` or `universe` blocks:

- `Challenges/MFG/LinearQuadratic/StationaryIsotropic.lean` + `.json` (6 targets, imports `Mathlib` only) — built cleanly with `lake build Challenges.MFG.LinearQuadratic.StationaryIsotropic`.
- `Challenges/MFG/LinearQuadratic/TorusQuadratic.lean` + `.json` (4 targets, imports `Mathlib` and `AnalysisBase.Spec.Domains.Torus`) — built cleanly with `lake build Challenges.MFG.LinearQuadratic.TorusQuadratic`.

The two challenge builds were run sequentially, one at a time. A read-only Python validation pass using `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`) passed on all 10 notes and both challenges with zero errors.

## Omitted results, unmatched headline declarations, and blocking definitions

- **Results left out:** None. All 10 proposed theorems are proved in the two modules and all 10 are challengeable.
- **Unmatched headline declarations:** None. Every non-private declaration in both modules is covered by the 10 notes above; all other declarations in both files are `private lemma` helpers.
- **Blocking definitions outside `Spec/` and `Interface/`:** None. `AnalysisBase.Domains.IsPeriodic` and `AnalysisBase.Domains.euclideanCell` both live in `AnalysisBase.Spec.Domains.Torus`.

## Vacuity, fidelity, and source-alignment checks

No vacuous, false, or misformalized statements were found. Key points checked and recorded in each note's `## Fidelity` section:

- **Classical derivatives and genuine integrability:** Every theorem using `gradient` / `fderiv` either assumes or proves $C^2$ or $C^\infty$ regularity of the differentiated functions, so no derivative falls back to Mathlib's junk value `0`. Every whole-space integral (`StationaryIsotropic`) has an explicit `Integrable` hypothesis or conclusion alongside the integral value; every torus cell integral (`TorusQuadratic`) integrates continuous functions on `euclideanCell d` (and in `torus_quadratic_mfg_uniqueness`, subtracting the two HJB equations cancels `V` and makes `F m₁ - F m₂` smooth and integrable without separate regularity hypotheses on `V` or `F`).
- **Divisions, logarithms, and real powers:** All divisors ($\nu$, $4\nu$, $2\nu$, $\pi\nu$, $2\pi\nu$, $Z$) and logarithm/power arguments ($m(x)$, $\mu$, $Z$, $\alpha/(\pi\nu)$, $p/(2\pi\nu)$) are guaranteed strictly positive by hypotheses or proved conclusions.
- **Non-essential (physically motivated) hypotheses:** Four existence/uniqueness proofs do not use one hypothesis in the Lean proof body (`hd : 0 < d` in `stationary_gaussian_quadratic_mfg_exists` and `ergodic_lqg_mfg_isotropic_exists`, `hσ : 0 < σ` in `torus_second_order_quadratic_gibbs_exists`, and `hν : 0 ≤ ν` in `torus_quadratic_mfg_uniqueness`), while `hd : 0 < d` *is* genuinely required in both `iff` theorems (`stationary_gaussian_quadratic_mfg_iff` and `ergodic_lqg_mfg_equilibrium_iff`). None of these cause vacuity; they match the physical regimes of the sources and are documented in `## Fidelity`.
- **Source differences:** Documented per note (generalizing $\nu = \sigma = 1$ in `GPV` eq. (2.8), isotropic scalar specialization of `MR2928378`/`BP`, $d$-dimensional conservative drift $\nabla\psi$ in `GPV` eq. (2.1), unnormalized $m$ with $\overline{H}$ absorbed into $V$ in `GPV` eqs. (2.4)–(2.7), and stationary periodic quadratic specialization of `GPV` Theorem 1.3).

## Uncertainties

None.
