# Report: TRAN-GAME-DPP

## Summary

Formalized Theorem 3.8 (the dynamic programming principle for the lower value `V` and the upper
value `U` of a two-player zero-sum differential game) and the time-Lipschitz part of
Proposition 3.9 (Exercise 36) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter3-HJ.tex`, lines 252–351 and 357–374, 514–516). Everything in the task is
proved; nothing is left out.

Files written:
- `lean/PDEBase/Control/DifferentialGameDPP.lean` (774 lines, namespace `PDEBase.Control`)
- `docs/proposals/TRAN-GAME-DPP.md`
- `delegated/TRAN-GAME-DPP/REPORT.md`

## What was stated and proved

1. `lowerGameValue_dpp` (Theorem 3.8, formula for `V`): for `0 ≤ t`, `0 < σ`, `t + σ ≤ T`,
   `V(t, x) = inf_β sup_a { ∫_t^{t+σ} h(y, a, β[a]) + V(t + σ, y(t + σ)) }`.
2. `upperGameValue_dpp` (Theorem 3.8, formula for `U`), by exchanging the players (see below).
3. `lowerGameValue_lipschitz_time`, `upperGameValue_lipschitz_time` (Exercise 36): for
   `t₁, t₂ ∈ [0, T]`, `|V(t₁, x) - V(t₂, x)| ≤ C (1 + C (T + 1) e^{C T}) |t₁ - t₂|`, same for `U`.
4. `lowerGameValue_lipschitz`, `upperGameValue_lipschitz`: the joint estimate
   `|V(t₁, x₁) - V(t₂, x₂)| ≤ C (1 + L) |t₁ - t₂| + L ‖x₁ - x₂‖`, `L = C (T + 1) e^{C T}`. With the
   existing `abs_lowerGameValue_le`, `abs_upperGameValue_le` and the space bounds, `V` and `U` are
   bounded and Lipschitz on `[0, T] × ℝⁿ` with constants depending on `C` and `T` only.

## Checks run

The committed file has no `sorry`, no new axiom and no metaprogramming. It was compiled with `lean`
(through `mfg.py with-slot`) against the oleans of the main checkout, and `#print axioms` on all
six public theorems gives `[propext, Classical.choice, Quot.sound]`. `mfg.py preflight` passes.
**Not run:** `lake build PDEBase.Control.DifferentialGameDPP check_axioms`,
`lake exe check_axioms` and `mfg.py check` (the clone has no `.lake/build`, so a `lake build`
would rebuild the whole dependency chain; the landing runs every gate, as instructed).

## What Mathlib or the library already had

Reused from `DifferentialGame.lean`: `gameTrajectory_exists_unique`, `gameTrajectory_congr_ae`,
`gamePayoff_congr_ae`, `abs_gamePayoff_le`, `isNonAnticipating_const`,
`measurable_spliceControl`, `abs_lowerGameValue_le`, `lowerGameValue_lipschitz_space`,
`upperGameValue_lipschitz_space`. The private helpers there (`intervalIntegrable_gamePayoff`,
`gamePayoff_self`, inner-set bounds) are not visible, so the interval-integrability of the payoff
integrand and the bounds of the inner suprema were reproved here (`intervalIntegrable_h`,
`lower_inner_props`, `lowerGameValue_le_sSup`). `isNonAnticipating_splice` was not usable (the
second strategy depends on the control), so `isNonAnticipating_splice_dep` was proved. No result
of the DPP or of time regularity of game values exists in Mathlib or TauCeti.

## Faithfulness to the book's proof

- **First half** (`lowerGameValue_le_dpp`): as in the book. A near-optimal `δ` on `[t, T]` for the
  right-hand side, near-optimal `δ_z` for each `z`, and
  `β[a] = δ[a]` on `[t, s)`, `δ_{y(s)}[a]` on `[s, T]` with `y(s)` the point reached under
  `(a, δ[a])` (choice of `δ_z` for every `z` by the axiom of choice). Checks the book omits, all
  proved: `β` maps measurable to measurable controls and is non-anticipating (`y(s)` depends on
  `a` only through `a|[t, s)` and `δ[a]|[t, s)`, which are a.e. determined by `a|[t, s)`);
  the trajectory under `(a, β[a])` agrees with the one under `(a, δ[a])` on `[t, s]`; the payoff
  splits at `s` (`gamePayoff_split`, from the flow property `gameTrajectory_flow`, i.e. uniqueness
  for the controlled equation); the strategy `δ_z` on `[s, T]` is applied to the control `a`, which
  begins at `t` (controls are functions on `ℝ`, only values on `[s, T)` enter).
- **Second half** (`dpp_le_lowerGameValue`): as in the book, with `a₁` near-maximal for the
  right-hand side, `β̃[a] = β[splice s a₁ a]`, `a₂` near-maximal for `V(s, y(s))`, and
  `a = splice s a₁ a₂`. The extra steps: `β̃` is non-anticipating on `[s, T]`
  (`isNonAnticipating_comp_splice`), and `y_{(a, β[a])}(s) = y_{(a₁, β[a₁])}(s)` by non-anticipation
  of `β` and a.e. dependence.
- **Constants.** The book ends with `2ε` and `3ε`. I use `ε/2 + ε/2` in the first half and
  `ε/4` three times in the second, to prove `≤ + ε` directly. Same mathematics.
- **`U` from `V`** (the book says "similar"): proved by exchanging players and signs,
  `f'(x, b, a) = f(x, a, b)`, `h'(x, b, a) = -h(x, a, b)`, `g' = -g`. `isGameData_swap` shows the
  data are again game data with the same `C`; `gameTrajectory_swap` is `rfl`;
  `gamePayoff_swap`: payoff `= -` payoff; `lowerGameValue_swap`: `V' = -U` (using `neg_minimax`,
  `sInf (-sSup)` duality). The dynamic programming principle for `U` and its time-Lipschitz
  bound follow from those for `V'` at the swapped data.
- **Item 2 (exercise)** follows the suggested route: by item 1 with `σ = t₂ - t₁`, each
  `∫_{t₁}^{t₂} h` is at most `Cσ` in absolute value, `‖y(t₂) - x‖ ≤ Cσ`
  (`norm_gameTrajectory_sub_le`), and `V(·, t₂)` is `L`-Lipschitz in `x`; so every
  `Φ(β, a) = ∫ + V(t₂, y(t₂))` lies within `C (1 + L) σ` of `V(t₂, x)`, hence so do the
  supremum over `a` and the infimum over `β`.

## Deviations and notes

- The trajectory inside the principle is `gameTrajectory f t T x a (β a)`, on `[t, T]`, not
  on `[t, t + σ]` as the book's `y_x`. They agree on `[t, t + σ]` (`gameTrajectory_eq_of_le`) and
  only `y(s)`, `s ≤ t + σ`, occurs, so this is the same statement.
- The proof of the principle uses `0 ≤ t` only to bound `V` at time `t + σ` (via
  `abs_lowerGameValue_le`); it works for `σ = 0` too (the private lemma `lowerGameValue_eq_dpp` is
  stated for `t ≤ s`), but the public statements keep the book's `0 < σ`.
- The Lipschitz constant in time is `C (1 + C (T + 1) e^{C T})`, not the book's unspecified
  `C(T)`.
- No misprint found in Theorem 3.8 or its proof. (The book writes `V(x, t)` with space first;
  the library writes `V(t, x)`, as in `DifferentialGame.lean`.)
- `set_option linter.unusedSectionVars false` is set in the file, since helper lemmas share a
  `variable` block.

## New definitions (need the owner's approval)

Two private definitions only, both inside the proof: `dppLower` (the expression inside the
supremum) and `dppLowerSet` (the set whose infimum is the right-hand side for `V`). No public
definition.

## Not done / doubts

Nothing missing. One caveat for the reviewer: because strategies are maps on all measurable
controls `ℝ → A` and `IsNonAnticipating t T` only constrains behaviour on `[t, T]`, the infimum
over `β` includes strategies whose values outside `[t, T]` are arbitrary; this is harmless
(trajectory and payoff only see `[t, T)`) and is the convention of `TRAN-GAME-VALUES`.
