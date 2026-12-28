# TRAN-GAME-REPRESENTATION: report

## Stated and proved (no `sorry`), in `lean/PDEBase/HamiltonJacobi/GameRepresentation.lean`

- `terminalViscositySolution_eq_lowerGameValue`: Theorem 3.11, for `0 <= t <= T`.
- `exists_measurable_ball_control_iff`: Remark 3.12.
- `viscositySolution_eq_lowerGameValue`: Theorem 3.13, `u(t,x) = lowerGameValue ... u0 T (T - t) x`,
  by Theorem 3.11 for `v(t,x) = u(T-t,x)` and `K = -H` through
  `isTerminalViscositySolution_iff_timeReverse`.
- Helpers `norm_spaceGradient_le_of_isLocalMax` / `_of_isLocalMin` (public): a `C^1` test function
  touching an `R`-Lipschitz function has space gradient of norm at most `R`. The library did not
  have this for test functions; proved directly from the one-sided slope at the touching point.
- Private: `lowerIsaacs_eq_of_norm_le` (Lemma 3.10 in the game's form, from
  `lipschitz_hamiltonian_eq_max_min`) and `isGameData_lipschitz` (hypotheses of Section 3.1).

Proposals with exact signatures: `docs/proposals/TRAN-GAME-REPRESENTATION.md`.
Nothing is left out. Not run (as instructed): `mfg.py check`, `lake build`.

## Follow-the-book and deviations

- The gap in the book is filled as TASK.md says: `u` solves the lower Isaacs equation because test
  gradients have norm <= R, then `lowerGameValue_unique`.
- Game constant is `C (1 + 2R)`: `|h| <= |H(x,a)| + C|<a,b>| <= C + CR + CR`. (TASK.md said
  `C + CR` for `H` alone; `h` also has the `C a.b` term.)
- Coercivity dropped; `u` and `R` are hypotheses. The Lipschitz hypothesis is only for `t` in `(0,T)`.
- Formula proved for `0 <= t <= T` (book: `0 < t < T`).
- `g`, `u0` hypotheses: `|g| <= C` and `C`-Lipschitz (book: `|g|_inf + |Dg|_inf <= C`, which implies both).
- Remark 3.12: controls are measurable everywhere-bounded maps; the book's `L^inf` (a.e.) version
  is the same up to null sets (`gamePayoff_congr_ae`). Stated as an iff on one map, not on classes.
- Player I's control set `A` is the subtype `closedBall 0 R`, so "values of norm <= R" is a statement
  about subtype-valued maps.

## Library found / new definitions

Used: `lowerGameValue_unique`, `IsGameData`, `lipschitz_hamiltonian_eq_max_min`,
`isTerminalViscositySolution_iff_timeReverse`. No new definitions.

## Misprints / doubts

No new misprint. Doubt: the statements fix the identification of `E ->L R` with `E` via
`InnerProductSpace.toDual`, as in `lowerGameValue_unique`.
