# Report: INTERVAL-STURM-LIOUVILLE-CONTRACT

## Notes and challenges written

### Vault notes (`vault/PDEBase/Elliptic/`)
- `Interval-Sturm-Liouville-Dirichlet-Weak-Solution.md` (`PDEBase.Elliptic.interval_sturm_liouville_dirichlet_weak_solution`)
- `Interval-Sturm-Liouville-Dirichlet-H2-Regularity.md` (`PDEBase.Elliptic.interval_sturm_liouville_dirichlet_h2_regularity`)
- `Interval-Sturm-Liouville-Dirichlet-Classical-Regularity.md` (`PDEBase.Elliptic.interval_sturm_liouville_dirichlet_classical_regularity`)
- `Interval-Neumann-Homogeneous-Solution.md` (`PDEBase.Elliptic.interval_neumann_homogeneous_solution`)
- `Interval-Neumann-Inhomogeneous-Solution.md` (`PDEBase.Elliptic.interval_neumann_inhomogeneous_solution`)
- `Interval-Neumann-Classical-Regularity.md` (`PDEBase.Elliptic.interval_neumann_classical_regularity`)

### Challenge files (`Challenges/PDEBase/Elliptic/`)
- `Challenges/PDEBase/Elliptic/IntervalSturmLiouville.lean` (exact signatures of all six public theorems in `PDEBase.Elliptic`, with `sorry` proofs, importing only `Mathlib`)
- `Challenges/PDEBase/Elliptic/IntervalSturmLiouville.json` (listing all six targets under `theorem_names` and `PDEBase.Elliptic.IntervalSturmLiouville` as `solution_module`)

## Results left out / unlisted headline results / blocking definitions

- **Results left out:** None. All six proposed results are proved as public theorems in `lean/PDEBase/Elliptic/IntervalSturmLiouville.lean` and are included in both the vault notes and the challenge.
- **Unlisted headline results:** None. The module contains no other public theorems or definitions (all helper definitions and lemmas are `private`).
- **Definitions blocking a challenge:** None. All six theorem signatures use only Mathlib definitions; no project definitions outside `Spec/` and `Interface/` are referenced.

## Build verification

- Built `Challenges.PDEBase.Elliptic.IntervalSturmLiouville` via `lake build Challenges.PDEBase.Elliptic.IntervalSturmLiouville`: succeeded with only the expected `sorry` warnings on the six challenge targets (and the standard Mathlib module-system notice).
- Verified character-for-character equality between all six theorem signatures in `Challenges/PDEBase/Elliptic/IntervalSturmLiouville.lean` and `lean/PDEBase/Elliptic/IntervalSturmLiouville.lean`.
- Verified `brezisFunctionalAnalysisSobolev2010` exists in `bibliography/mfgv10_nn.bib`.
- Reverted an out-of-scope change to `docs/ledger.csv` and stripped generated sections from the six vault notes left by an earlier interrupted attempt.

## Vacuity, fidelity, and uncertainties

- **Vacuity:** None of the six statements are vacuous or weaken the intended mathematical claims:
  - All hypotheses are satisfiable (e.g., $p \equiv 1$, $\alpha = 1$, $q \equiv 0$, $f \equiv 0$, $\alpha = \beta = 0$).
  - Every `deriv` in the statements is applied to globally `ContDiff ℝ 1` or `ContDiff ℝ 2` functions (`p`, `φ`, `u`, `w`, and `fun y => p y * deriv u y`), so `deriv` is always a classical derivative on $\mathbb{R}$.
  - Boundary evaluations ($u(0), u(1), u'(0), u'(1), v(0), v(1)$) are taken on continuous representatives on $[0, 1]$ (or on globally $C^2$ functions in the classical regularity theorems).
  - Every integrand is a product or square of $L^2(0, 1)$ and/or continuous functions on $[0, 1]$, so no integral defaults to zero due to non-integrability.
  - No division appears in any theorem signature.
- **Fidelity differences from Brezis (2011), Section 8.4 (pp. 223–226):**
  - Brezis states $p \in C^1([0, 1])$ and classical solutions $u \in C^2([0, 1])$, while Lean uses global `ContDiff ℝ 1 p` and `ContDiff ℝ 2 u` (and uniqueness on $[0, 1]$ among globally `ContDiff ℝ 2` functions) so that Mathlib's global `deriv` is well-behaved at the endpoints $0$ and $1$.
  - $H^1(0, 1)$, $H_0^1(0, 1)$, and $H^2(0, 1)$ are formulated inline via $L^2(0, 1)$ functions, continuous representatives on $[0, 1]$, and weak-derivative identities against $C_c^1(0, 1)$ test functions.
  - Brezis Example 2 also discusses the non-symmetric Sturm–Liouville operator $-(pu')' + ru' + qu = f$ (equation (20), pp. 224–225); only the symmetric case $r = 0$ is formalized.
  - The classical regularity clauses of Propositions 8.17 and 8.18 are combined into `interval_neumann_classical_regularity`.
- **Uncertainties:** None.
