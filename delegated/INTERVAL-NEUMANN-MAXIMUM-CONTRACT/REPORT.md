# Report: `INTERVAL-NEUMANN-MAXIMUM-CONTRACT`

## Summary of Files Written

### Challenge
- `Challenges/PDEBase/Elliptic/IntervalMaximumPrinciple.lean`
- `Challenges/PDEBase/Elliptic/IntervalMaximumPrinciple.json`

Declares all three public theorems in `namespace PDEBase.Elliptic` with character-for-character exact signatures copied from `lean/PDEBase/Elliptic/IntervalMaximumPrinciple.lean`, importing only `Mathlib` and using no file-level `variable` or `universe` declarations:
- `PDEBase.Elliptic.interval_neumann_maximum_principle`
- `PDEBase.Elliptic.interval_neumann_sign`
- `PDEBase.Elliptic.interval_neumann_linfty_bound`

### Vault Notes
- `vault/PDEBase/Elliptic/Interval-Neumann-Maximum-Principle.md` (`PDEBase.Elliptic.interval_neumann_maximum_principle`)
- `vault/PDEBase/Elliptic/Interval-Neumann-Sign.md` (`PDEBase.Elliptic.interval_neumann_sign`)
- `vault/PDEBase/Elliptic/Interval-Neumann-Linfty-Bound.md` (`PDEBase.Elliptic.interval_neumann_linfty_bound`)

## Results Left Out, Unnamed Headline Results, and Blocking Definitions

- **Results left out:** None. All three proposed results are proved in `lean/PDEBase/Elliptic/IntervalMaximumPrinciple.lean` and included in both the vault notes and the challenge.
- **Headline results without a note name:** None. All other declarations in `lean/PDEBase/Elliptic/IntervalMaximumPrinciple.lean` are `private` helper lemmas/definitions.
- **New public definitions:** None.
- **Definitions blocking challenges:** None. Every constant in all three theorem signatures comes from `Mathlib`.

## Checks Run

1. **Challenge build:** `lake build Challenges.PDEBase.Elliptic.IntervalMaximumPrinciple` — succeeded (only expected `sorry` warnings on the three target theorems and the standard Mathlib module-system notice).
2. **Signature verification:** Verified character-for-character equality of all three theorem signatures against `lean/PDEBase/Elliptic/IntervalMaximumPrinciple.lean`.
3. **Read-only Python validation:**
   - `tools/project.py`: `load_notes`, `load_challenges`, and `bibliography_keys` all succeeded; `brezisFunctionalAnalysisSobolev2010` is verified in `bibliography/mfgv10_nn.bib`; all front matter fields, `authored_by: ["antigravity"]`, `challenge`, and `lean` declarations match; all `[[...]]` wikilinks resolve.
   - `tools/book.py`: `check_statement` returned `[]` (zero errors) and `fragment` rendered cleanly for all three notes.

## Vacuity and Fidelity Audit

No vacuous, false, or misleading statements were found:
- **Satisfiability:** Hypotheses are satisfied by any constant $u \equiv c$, $u' \equiv 0$, $f \equiv c$ (and any $u \in C^2([0, 1])$ with $u'(0) = u'(1) = 0$ and $f = -u'' + u$).
- **No silent-zero integrals or derivatives:** In `hu_weak` and `hu_sol`, $u, u', f, v, v' \in L^2(0, 1)$ and $\varphi, \varphi' \in C_c(0, 1)$, so every product is in $L^1(0, 1)$ and every interval integral is genuine; `deriv φ` is evaluated only on `ContDiff ℝ 1` functions.
- **No real `essSup`/`essInf` or `⊤.toReal` junk values:** `interval_neumann_maximum_principle` quantifies over real bounds $M, m \in \mathbb{R}$ rather than using real `essSup`/`essInf` (which default to `0` for unbounded $L^2$ functions). In the second part of `interval_neumann_linfty_bound`, the explicit hypothesis `MemLp f ⊤ (volume.restrict (Set.Ioo 0 1))` guarantees `eLpNorm f ⊤ < ⊤`, so `(eLpNorm f ⊤ _).toReal` never evaluates on `⊤`.
- **Minor benign redundancy:** `hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1))` is implied by `hu_cont : ContinuousOn u (Set.Icc 0 1)`, matching the inline $H^1(0, 1)$ convention in `PDEBase.Elliptic.IntervalDirichlet` and `AnalysisBase.Sobolev.IntervalCalculus`.
- **Source comparison:** Matches Brezis (2011), Chapter 8, Section 8.5, Proposition 8.21 and the Neumann counterparts of Corollary 8.20(i)–(ii), printed pp. 229–230, with the inline continuous-representative $H^1(0, 1)$ formulation and real-constant essential-bound formulation documented in each note's `## Fidelity` section.

## Uncertainties

None.
