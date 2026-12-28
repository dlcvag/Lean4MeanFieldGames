# PHO-POLYNOMIAL-JETS report

Clean room: I did not consult na0b/phigherorder-lean in any form.

## Stated and proved (`lean/AnalysisBase/Holder/PolynomialJets.lean`, namespace `AnalysisBase.Holder`)

No `sorry`, no custom axioms, no metaprogramming. `922` lines (`0` lines over 100 columns), `check_axioms` is OK (`97` declarations). Build completed cleanly (`9054` jobs) and `mfg.py preflight` reported no problems. All results hold for arbitrary real normed spaces `E` and `F` without `[FiniteDimensional ℝ E]` or `[CompleteSpace F]`.

1. **Polarization:** `polarization_identity` (exact sign-sum identity `((n ! : ℝ) * 2 ^ n) • T v = ...`), `opNorm_le_of_diag_bound` (`‖T‖ ≤ (n^n / n!) * M`), `opNorm_le_ciSup_diag` (`‖T‖ ≤ (n^n / n!) * ⨆ w : closedBall 0 1, ‖T (fun _ => w)‖`), `eq_zero_iff_diag_eq_zero`, and `eq_of_diag_eq`. Private helpers: `polarSign`, `polar_sign_sum_eq`.
2. **Iterated derivative symmetry and diagonal bounds:** `iteratedFDeriv_comp_perm` (permutation invariance of `iteratedFDeriv ℝ n u x` for any `ContDiffAt ℝ n u x`), `norm_iteratedFDeriv_le_of_diag_bound`, `norm_iteratedFDeriv_le_ciSup_diag`, `iteratedFDeriv_eq_zero_iff_diag`, and `iteratedFDeriv_taylorPoly_eq` (upgrading `PHO-TAYLOR-REMAINDER`'s diagonal jet equality `iteratedFDeriv_taylorPoly_diag` to equality of the full multilinear maps `Dⁱ(taylorPoly k u x₀)(x₀) = Dⁱu(x₀)` for `i ≤ k` whenever `u` is `Cⁱ` at `x₀`).
3. **Polynomial rigidity:** `eq_taylorPoly_of_iteratedFDeriv_eq_zero_on` (on any convex open `U ∋ x₀`), `eq_taylorPoly_of_iteratedFDeriv_eq_zero` (global `S = taylorPoly k S x₀` for any basepoint `x₀`), `contDiff_of_iteratedFDeriv_eq_zero` (`ContDiff ℝ (k + 1) S` + `D^{k+1}S ≡ 0` implies `ContDiff ℝ n S` for all `n : WithTop ℕ∞`), `eq_zero_of_iteratedFDeriv_diag_eq_zero`, and `eq_zero_of_iteratedFDeriv_eq_zero`. Private helper: `eq_zero_of_iteratedDeriv_eq_zero_on`.
4. **Vanishing on an open set or ball:** `iteratedFDeriv_eq_zero_of_eventually_zero`, `iteratedFDeriv_eq_zero_of_eqOn_open`, `iteratedFDeriv_eq_zero_of_eqOn_ball`, and `eq_zero_of_eqOn_nonempty_open`.
5. **Markov-type inverse estimate:** `norm_iteratedFDeriv_le_of_norm_le_on_ball_local` (on `Metric.ball z d` with `ContDiffOn ℝ (k + 1) S` and `D^{k+1}S = 0` on the ball) and `norm_iteratedFDeriv_le_of_norm_le_on_ball` (global polynomial version), with explicit constant `(j : ℝ) ^ j * ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) ^ k`. Private helpers: `abs_coeff_prod_X_sub_C_le`, `evalNodes`, `evalNodes_injOn`, `lagrange_coeff_orthogonality`, `sum_abs_lagrange_basis_coeff_le`.

## Generality

- **No finite-dimensionality needed anywhere:** Even the Markov inverse estimate holds for arbitrary real normed spaces `E` and `F` (`[FiniteDimensional ℝ E]` is not assumed). Restricting `S` along a ray `r ↦ z + (r/(k+1)) d • w` (`‖w‖ ≤ 1`), expanding `S` via `eq_taylorPoly_of_iteratedFDeriv_eq_zero_on`, extracting the `j`-th coefficient via 1D `Lagrange.eq_interpolate` at nodes `0, 1/(k+1), ..., k/(k+1)`, and applying `norm_iteratedFDeriv_le_of_diag_bound` avoids finite-dimensional norm equivalence and yields an explicit `E`-independent constant `j^j * (k + 1) * (2 * (k + 1))^k`.
- **No completeness (`[CompleteSpace F]`) needed:** Rigidity is proved by 1D ODE uniqueness along segments (`IsOpen.is_const_of_deriv_eq_zero`) rather than Bochner integral Taylor remainders.
- **Minimal smoothness:** Polynomial results require `ContDiff ℝ (k + 1)` (or `ContDiffOn` on `Metric.ball z d` / convex open `U`) instead of `C^∞`; `iteratedFDeriv_comp_perm` requires `ContDiffAt ℝ n u x` instead of analyticity (`ω`); vanishing results (`iteratedFDeriv_eq_zero_of_*`) require no smoothness hypothesis on `S`.
- **No `j ≤ k` or `0 ≤ A` assumptions in the Markov estimate:** `0 ≤ A` follows from `z ∈ Metric.ball z d`, and for `j > k` the derivative at `z` vanishes while the RHS is nonnegative.

## What Mathlib, TauCeti and the library already had

- **Library:** `AnalysisBase.Holder.TaylorJets` (`PHO-TAYLOR-REMAINDER`) provided `taylorPoly`, `iteratedDeriv_comp_add_smul`, `iteratedFDeriv_taylorPoly_succ`, `iteratedFDeriv_taylorPoly_eq_zero`, `iteratedFDeriv_taylorPoly_diag`, and `taylorPoly_add_smul`.
- **Mathlib:** `ContDiffAt.isSymmSndFDerivAt` gave symmetry for `n = 2`; `ContDiffAt.domDomCongr_iteratedFDeriv` in Mathlib covered only analytic (`ω`) functions (`ContDiffAt ℝ n` for finite `n` was missing); `Filter.EventuallyEq.iteratedFDeriv` and `iteratedFDeriv_zero` gave local jet vanishing; `Lagrange.basis` and `Lagrange.eq_interpolate` gave 1D Lagrange interpolation; `Finset.prod_fiberwise'`, `Fintype.prod_sum`, `Equiv.Perm.swap_induction_on`, `ContinuousMultilinearMap.map_sum_finset`, `ContinuousMultilinearMap.map_smul_univ`, and `ContinuousMultilinearMap.opNorm_le_bound` supported the polarization proof.
- **Polynomial representation choice:** `ContDiff ℝ (k + 1) S` with `D^{k+1}S ≡ 0` (matching `taylorPoly`) was chosen over `MvPolynomial` (which assumes coordinates on `Fin d`) and `FormalMultilinearSeries` / `CPolynomial` (whose `FormalMultilinearSeries` terms are not automatically symmetric and do not directly expose `iteratedFDeriv`).

## Left out

None. All five requested results are proved cleanly.

## New definitions

None. (`polarSign` and `evalNodes` are `private` implementation helpers.)

## Other files

- `docs/proposals/PHO-POLYNOMIAL-JETS.md`: statements and character-for-character verified Lean signatures.
- `bibliography/proposed.bib`: added `krieglConvenientSettingGlobal1997` (Section 7.13) and `dineenComplexAnalysisInfinite1999` (Proposition 1.8); `evansPartialDifferentialEquations2010` is already in `bibliography/mfgv10_nn.bib`.

## Unsure

- `literature/` is not present in this clone, so Kriegl & Michor (Section 7.13) and Dineen (Proposition 1.8) bibliographic metadata and numbering were checked via web search against publisher/AMS/Springer records rather than local PDFs.
- Per `AGENTS.md` ("Don't run a full `mfg.py check` on a branch before landing it on this machine"), full `mfg.py check` was not run on the branch; instead `lake build AnalysisBase.Holder.PolynomialJets check_axioms`, `lake exe check_axioms AnalysisBase.Holder.PolynomialJets` (both through `with-slot --light`), and `python3 tools/mfg.py preflight` were run and passed.
- As elsewhere in `AnalysisBase`, `import Mathlib` emits the standard module-system linter note.
