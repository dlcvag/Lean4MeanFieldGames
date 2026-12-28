# Report: TRAN-GAME-ISAACS

## Summary

Formalized Theorem 3.4 of Hung V. Tran, *Hamilton-Jacobi Equations: Theory and Applications*
(`chapter3-HJ.tex`, statement lines 184-203, proof lines 433-506) for both values, the order of the
values `V ≤ U` (line 206) and Corollary 3.6 (lines 218-230). Everything is proved; nothing is left
out and the committed Lean has no `sorry`.

Files written:
- `lean/PDEBase/HamiltonJacobi/IsaacsEquation.lean` (988 lines)
- `docs/proposals/TRAN-GAME-ISAACS.md`
- `delegated/TRAN-GAME-ISAACS/REPORT.md`

## What was stated and proved

All in `PDEBase.HamiltonJacobi`, under the standing assumptions `IsGameData f h g C` with `A`, `B`
nonempty compact metric spaces with their Borel structures:

1. `upperGameValue_isTerminalViscositySubsolution`, `upperGameValue_isTerminalViscositySupersolution`:
   the two halves of Theorem 3.4 (ii), in the sense of Definition 3.1 as formalized in
   `TerminalViscosity.lean`, on `Set.Ioo 0 T`.
2. `lowerGameValue_isTerminalViscositySubsolution`, `lowerGameValue_isTerminalViscositySupersolution`:
   the two halves of Theorem 3.4 (i). The book proves only `U`; the second is the first with the
   players exchanged (see below).
3. `upperGameValue_isViscositySolution`, `lowerGameValue_isViscositySolution` (for `0 < T`): the
   value is a solution, equals `g` at `T`, is bounded and uniformly continuous on `[0, T] × ℝⁿ`
   (from `abs_*GameValue_le` and `*GameValue_lipschitz`).
4. `upperGameValue_unique`, `lowerGameValue_unique`: the only bounded uniformly continuous
   solution with terminal value `g` (from `terminalViscositySolution_unique` and
   `isaacsHamiltonians_dual_lipschitz`).
5. `lowerGameValue_le_upperGameValue`: `V ≤ U` on `[0, T] × ℝⁿ`.
6. `upperGameValue_eq_lowerGameValue_of_minimax`: Corollary 3.6, `U = V` on `[0, T] × ℝⁿ` under
   `IsaacsMinimaxCondition f h`, together with the fact that `U` solves the common equation.

Private helpers: `chain_rule_integral` (chain rule along `s ↦ (s, x₀ + ∫ w)`), `chain_rule_traj`,
`norm_traj_sub_le`, `intervalIntegrable_h_traj`, `abs_dpp_term_le`, `upperGameValue_le_of_dpp`,
`le_upperGameValue_of_dpp`, `gameIntegrand` (with its continuity and its value at the touching
point), `exists_measurable_selection`, the player-exchange lemmas (`isGameData_swap`,
`lowerGameValue_eq_neg_upper`, `lowerIsaacs_eq_neg_upperIsaacs_swap`), the negation lemmas for
Definition 3.1, and the monotonicity lemmas for it.

## What Mathlib or the library already had

- Definition 3.1, time reversal, comparison and uniqueness: `TerminalViscosity.lean`.
- `H⁻`, `H⁺`, attainment of the extrema, Lemma 3.3 and its dual form: `IsaacsHamiltonians.lean`.
- Values, trajectories, terminal values, bounds, spatial Lipschitz: `DifferentialGame.lean`;
  dynamic programming principle and time Lipschitz: `DifferentialGameDPP.lean`.
- Mathlib: Lebesgue differentiation (`IntervalIntegrable.ae_hasDerivAt_integral`), absolute
  continuity of Lipschitz functions and the fundamental theorem of calculus for absolutely
  continuous functions (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`),
  `IsCompact.eventually_forall_of_forall_eventually`.
- The player-exchange lemmas of `DifferentialGameDPP.lean` (`isGameData_swap`,
  `lowerGameValue_swap`, `neg_minimax`) are private there, so `isGameData_swap` and `neg_minimax`
  are restated here, and `lowerGameValue_eq_neg_upper` is the other direction of
  `lowerGameValue_swap` (`V = -U'`, with `U'` the upper value of the exchanged game). Making them
  public in a future cleanup would remove the duplication.

## The two steps the book asserts with "we can find"

- *Subsolution half.* `b ≡ b₀` is constant, where `b₀` attains the minimum over `B` in `H⁺(x₀, Dφ)`
  (`upperIsaacsHamiltonian_attained`). The integrand `h + Dφ · (1, f)` is continuous in
  `((t, x), a)`, `< -θ` on `{(t₀, x₀)} × A`, so by compactness of `A`
  (`IsCompact.eventually_forall_of_forall_eventually`) it is `< -θ` on a ball around `(t₀, x₀)`
  for all `a`. The trajectory stays within `Cσ` of `x₀` for time `σ`, so one `σ` serves every
  strategy `α` (every measurable control `α[b]`).
- *Supersolution half.* For each `b ∈ B` an `a_b` works at `(x₀, t₀)`; an open set of
  `((t, x), b')` around `((t₀, x₀), b)` keeps `a_b` working; finitely many `b'`-neighbourhoods
  cover `B`; the Borel map `sel : B → A` is `a_{b_i}` on the first `N_{b_i}` containing the point
  (`exists_measurable_selection`: induction on the finite set, `Measurable.ite` on open sets);
  `α[b] = sel ∘ b` is measurable and non-anticipating because `α[b](s)` depends on `b(s)` only.

## What was not done as in the book, and why it is the same mathematics

- **Non-strict extremum.** Definition 3.1 in the library uses a non-strict local extremum of
  `u - φ` against a globally `C¹` test function `φ`, not a strict one with `u = φ` at the point.
  The proof only compares `U` and `φ` at `(t₀+σ, y(t₀+σ))`, near `(t₀, x₀)`, so non-strictness is
  enough and no modification of `φ` is needed.
- **Chain rule.** The book writes `y' = f(y, α[b], b)`, which holds only almost everywhere; the
  identity `φ(t₀+σ, y(t₀+σ)) - φ(t₀, x₀) = ∫ Dφ · (1, y')` is proved via Lebesgue differentiation
  and absolute continuity (Mathlib), as asked.
- **Dynamic programming principle.** Used in the form of `upperGameValue_dpp`: the DPP gives
  `U(t₀, x₀) = sup_α inf_b {...}`. The book's displayed chain for the subsolution half writes
  `sup_α` of the expression with a fixed `b`; the argument needs, for each `α`, the particular
  `b ≡ b₀`, which is what `upperGameValue_le_of_dpp` encodes, and it is the same contradiction.
- **`V`.** Proved from the `U` results by `V(f, h, g) = -U(f', h', g')` where `f'(x, b, a) =
  f(x, a, b)`, `h' = -h`, `g' = -g`, and `H⁻(x, p) = -H⁺'(x, -p)`. A subsolution of the exchanged
  game's upper equation gives a supersolution for `V` and conversely. This is the "second is the
  first with the players exchanged" asked about in `TASK.md`: yes, with the payoff negated.
- **Which equation `V ≤ U` uses.** `H⁻ ≤ H⁺` makes `V` (a subsolution of the lower equation) a
  subsolution of the *upper* equation, which `U` solves; comparison for the upper equation gives
  `V ≤ U`. (`H⁻ ≤ H⁺` also makes `U`, a supersolution of the upper equation, a supersolution of
  the lower one, which gives the same inequality.)

## New definitions needing owner approval

None public. One private helper `def` in the file: `gameIntegrand f h φ z a b = h z.2 a b +
fderiv ℝ φ z (1, f z.2 a b)`, the integrand of the argument.

## Misprints and open questions

- No new misprint beyond those in `paper_registry/misprints/Tran2021.md` (row 8, the gradient in
  `H` inside Definition 3.1, is the reading used by `TerminalViscosity.lean` and here).
- Two imprecisions in the book's proof of Theorem 3.4 (not changing any statement): the displayed
  inequality of the subsolution half takes `sup_α` with `b` fixed and then cites the DPP with
  `inf_b` (the correct reading is the one above), and the strict maximum with `U = φ` at the point
  is not needed. Neither needs a row in the misprint list.
- Doubt: none about the statements. The hypotheses are the library's `IsGameData` and nonemptiness
  of `A` and `B` (needed by `abs_*GameValue_le` and the Hamiltonian lemmas); `0 < T` is assumed only
  where the book's statements need it (existence, uniqueness, comparison); the two halves hold for
  every `T`.

## Verification

Built through the machine's build slot with `lean` on the single file, against the oleans of the
main checkout (this clone has no build of its own): clean, no warnings. `check_axioms` on
`PDEBase.HamiltonJacobi.IsaacsEquation` (main's binary, with the module compiled to a private
library path): `check_axioms: OK (288 declarations)`. `mfg.py check` was not run, as instructed:
the landing runs every gate. No lines over 100 columns; the file has 988 lines.
