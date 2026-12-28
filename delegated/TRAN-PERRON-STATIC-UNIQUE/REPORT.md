# Report: TRAN-PERRON-STATIC-UNIQUE

## Stated and proved
In `lean/PDEBase/HamiltonJacobi/PerronStaticUnique.lean` (no `sorry`; builds):
- `perronStatic_unique_lipschitz`: Theorem 1.31. Existence (Theorem 1.30) plus uniqueness among
  bounded Lipschitz viscosity solutions.
- `perronStatic_unique_bounded_continuous`: with Lemma 1.32, uniqueness among bounded continuous
  (hence bounded uniformly continuous) solutions.

Proofs follow the book: existence from `exists_lipschitz_staticViscositySolution_perron`,
uniqueness from `staticViscosity_unique_of_lipschitz` (hypothesis `uc_ball` of the coercivity
structure supplies the uniform continuity; the Perron function is bounded by `[-C₀, C₀]`),
Lemma 1.32 from `staticViscosity_lipschitz_of_coercive`. Signatures are in
`docs/proposals/TRAN-PERRON-STATIC-UNIQUE.md`.

## Deviations / doubts
- The competitor in Theorem 1.31 is assumed bounded as well as Lipschitz. The comparison theorem
  needs both functions bounded, and the book does not say why an unbounded Lipschitz solution is
  excluded (it may be implicit in Remark 1.21 or false). The bounded-continuous statement covers
  everything the book's Lemma 1.32 treats.
- Uniform continuity is not needed in the second theorem (continuity suffices).

## Existing / new
Nothing new in Mathlib or elsewhere found for this; no new definitions. No misprints found.

## Checks
`lake build PDEBase.HamiltonJacobi.PerronStaticUnique check_axioms` passed. See the final reply
for `check_axioms` exe and `mfg.py check` status.
