# Report: `INTERVAL-DIRICHLET-CONTRACT`

## Notes and challenges written

All four public theorems in `lean/PDEBase/Elliptic/IntervalDirichlet.lean` matched the four note names in `packet.toml` and `docs/proposals/INTERVAL-DIRICHLET.md`, and none depend on project definitions outside Mathlib.

### Vault notes (`vault/PDEBase/Elliptic/`)
- `vault/PDEBase/Elliptic/Interval-Dirichlet-Weak-Solution.md` — `PDEBase.Elliptic.interval_dirichlet_weak_solution`
- `vault/PDEBase/Elliptic/Interval-Dirichlet-Classical-Regularity.md` — `PDEBase.Elliptic.interval_dirichlet_classical_regularity`
- `vault/PDEBase/Elliptic/Interval-Dirichlet-Maximum-Principle.md` — `PDEBase.Elliptic.interval_dirichlet_maximum_principle`
- `vault/PDEBase/Elliptic/Interval-Dirichlet-Comparison.md` — `PDEBase.Elliptic.interval_dirichlet_comparison`

### Challenge files (`Challenges/PDEBase/Elliptic/`)
- `Challenges/PDEBase/Elliptic/IntervalDirichlet.lean` — exact character-for-character copies of all four theorem signatures with `sorry` proofs, importing only `Mathlib`, with no file-level `variable` or `universe` lines.
- `Challenges/PDEBase/Elliptic/IntervalDirichlet.json` — maps `Challenges.PDEBase.Elliptic.IntervalDirichlet` to `PDEBase.Elliptic.IntervalDirichlet` with all four `theorem_names` and standard `permitted_axioms`.

## Results left out / unmatched headline results / blocking definitions

- **Results left out:** None. All four proposed results are proved in `lean/PDEBase/Elliptic/IntervalDirichlet.lean` and included in both the vault notes and the challenge.
- **Unmatched headline results:** None. Every non-`private` declaration in `lean/PDEBase/Elliptic/IntervalDirichlet.lean` is one of the four theorems above.
- **Blocking definitions outside `Spec/` and `Interface/`:** None. All four signatures use only Mathlib definitions.
- **Missing bibliography keys:** None. `brezisFunctionalAnalysisSobolev2010` resolves in `bibliography/`.

## Checks run

- `lake build Challenges.PDEBase.Elliptic.IntervalDirichlet`: **passed** (exit code 0, only expected `sorry` warnings).
- Read-only Python validation (`tools/project.py` `load_notes`, `load_challenges`, `bibliography_keys`, and `tools/book.py` `check_statement`, `fragment`): **passed** for all four notes and the challenge JSON, with zero statement errors and all bibliography keys valid.
- Character-for-character signature diff against `lean/PDEBase/Elliptic/IntervalDirichlet.lean`: **exact match** for all four theorems.

## Vacuity and fidelity audit

No vacuous or false statements were found. Key observations recorded in each note's `## Fidelity` section:

1. **Derivatives (`deriv`):** Evaluated only on functions with `ContDiff ℝ 1` (test functions `φ`) or `ContDiff ℝ 2` (`u` and `w` in `interval_dirichlet_classical_regularity`), so `deriv` never falls back to its non-differentiable default value `0`.
2. **Integrals (`∫ x in (0 : ℝ)..1, ...`):** Every integrand is a product or sum of squares of `MemLp _ 2 (volume.restrict (Set.Ioo 0 1))` functions or continuous functions on `[0, 1]`, hence interval-integrable on `[0, 1]`, so no integral defaults to `0`.
3. **Division:** Only `(1 / 2 : ℝ)` appears (in the Dirichlet energy of `interval_dirichlet_weak_solution`).
4. **Differences from Brezis (2011), Sections 8.4–8.5:**
   - $H^1(0, 1)$ and $H_0^1(0, 1)$ are stated inline using continuous representatives on $[0, 1]$ with $L^2(0, 1)$ weak derivatives tested against $C_c^1(0, 1)$ functions (`ContDiff ℝ 1 φ`, `HasCompactSupport φ`, `tsupport φ ⊆ Set.Ioo 0 1`). The hypothesis `MemLp u 2 (volume.restrict (Set.Ioo 0 1))` is redundant given `ContinuousOn u (Set.Icc 0 1)` and does not restrict the class.
   - In `interval_dirichlet_classical_regularity` (Proposition 8.16, p. 222), regularity is stated globally on $\mathbb{R}$ (`ContDiff ℝ 2 u`), with nonhomogeneous boundary values $\alpha, \beta \in \mathbb{R}$, and uniqueness is stated among globally `ContDiff ℝ 2` solutions on $\mathbb{R}$ (concluding agreement on $[0, 1]$).
   - In `interval_dirichlet_maximum_principle` (Theorem 8.19, p. 229) and `interval_dirichlet_comparison` (Corollary 8.20, p. 230), essential bounds are stated via universal quantification over real constants $M, m \in \mathbb{R}$ rather than `essSup`/`essInf` (avoiding Mathlib's junk value `0` for unbounded functions). In part 2 of `interval_dirichlet_comparison`, $M < 0$ makes `∀ᵐ x, |f x| ≤ M` unsatisfiable (vacuously true), while $M \ge 0$ is non-vacuous and equivalent to $\Vert u\Vert_{L^\infty} \le \Vert f\Vert_{L^\infty}$ for $f \in L^\infty(0, 1)$.

## Uncertainties

None.
