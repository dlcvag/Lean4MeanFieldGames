# Report: `HARMONIC-MAXIMUM-CLASSICAL-CONTRACT`

## Notes and challenges written

- `Challenges/PDEBase/Elliptic/HarmonicMaximum.lean`
- `Challenges/PDEBase/Elliptic/HarmonicMaximum.json`
- `vault/PDEBase/Elliptic/Harmonic-Weak-Maximum-Principle.md` (`PDEBase.Elliptic.harmonic_weak_maximum_principle`)
- `vault/PDEBase/Elliptic/Harmonic-Dirichlet-Uniqueness.md` (`PDEBase.Elliptic.harmonic_dirichlet_uniqueness`)

## Results left out / unmapped headline results / blocking definitions

- **Results left out:** None. Both proposed notes match top-level proved theorems in `lean/PDEBase/Elliptic/HarmonicMaximum.lean`.
- **Headline results without a note name:** None. The only other declaration in `lean/PDEBase/Elliptic/HarmonicMaximum.lean` is the `private` helper lemma `laplacian_euclid_eq_sum_fderiv`.
- **Definitions blocking a challenge:** None. Both theorem signatures use only Mathlib definitions (notably `InnerProductSpace.HarmonicOnNhd`), so `Challenges/PDEBase/Elliptic/HarmonicMaximum.lean` imports only `Mathlib`.

## Missing canonical bibliography key

- The source cited by the proposal and Lean docstrings is A. Friedman, *Foundations of Modern Analysis* (Dover Publications, 1982), §4.9, Theorems 4.9.2 and 4.9.1 (printed p. 156; standing definitions on printed pp. 155–156).
- The key `friedmanFoundationsModernAnalysis1982` currently exists only in `bibliography/proposed.bib` and is not yet in the canonical bibliography (`project.bibliography_keys(root)` returns `False`). Accordingly, `sources` is left as `[]` in both notes, and the full citation is recorded in `## Fidelity`.

## Checks run

- `lake build Challenges.PDEBase.Elliptic.HarmonicMaximum` — succeeded (0 errors; only expected `sorry` warnings and the Mathlib `module` advisory).
- Read-only Python validation (`tools/project.py` `load_notes`, `load_challenges`, `bibliography_keys`; `tools/book.py` `check_statement`, `fragment`) — all passed with 0 problems for both notes and the challenge configuration.

## Vacuity, fidelity, and open questions

- **No vacuity or falsity found.** Both theorems have satisfiable hypotheses (e.g., $n = 1$, $U = (-1, 1)$, $u = u_1 = u_2 \equiv 0$).
  - `InnerProductSpace.HarmonicOnNhd u U` requires `ContDiffAt ℝ 2 u x` and `Δ u =ᶠ[𝓝 x] 0` for all $x \in U$. Since $U$ is open, this is equivalent to $u \in C^2(U)$ with $\Delta u = 0$ on $U$, and `ContDiffAt ℝ 2` guarantees the second Fréchet derivatives defining $\Delta u(x)$ exist rather than taking junk `0` values. Typing $u$ globally on $\mathbb{R}^n$ imposes no constraint outside $\overline{U}$.
  - `0 < n` and `U.Nonempty` together with `IsOpen U` and `Bornology.IsBounded U` ensure both $\overline{U}$ and $\partial U$ are nonempty and compact, ruling out the $n = 0$, $U = \mathrm{univ}$ counterexample ($\partial U = \emptyset$) and the $U = \emptyset$ degeneracy, and ensuring both `sSup` terms in `harmonic_weak_maximum_principle` are genuine maxima rather than `ℝ`'s default `0`.
- **Source differences recorded in `## Fidelity`:** Both theorems omit connectedness of $U$ (Friedman §4.9 works on a bounded domain $\Omega \subset \mathbb{R}^n$) and make `0 < n` and `U.Nonempty` explicit; `harmonic_weak_maximum_principle` states only the maximum principle (not the minimum principle); `harmonic_dirichlet_uniqueness` directly equates $u_1 = u_2$ on $\partial U$ without introducing a separate boundary datum $f$ (mathematically equivalent given continuity on $\overline{U}$).
- **Uncertainties:** None.
