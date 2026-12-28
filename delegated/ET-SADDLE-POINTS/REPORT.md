# Report: `ET-SADDLE-POINTS`

## 1. What Was Stated and Proved

All four target propositions from Ekeland and Témam, *Convex Analysis and Variational Problems*
(1999), Chapter VI, Section 1 (printed pp. 168–171, PDF pp. 183–186), were stated and proved in
`lean/AnalysisBase/Convex/SaddlePoints.lean` (`namespace AnalysisBase.Convex`), with proposed notes
and exact verbatim signatures documented in `docs/proposals/ET-SADDLE-POINTS.md`:

1. **Proposition VI.1.4 (p. 168) — `saddlePointSet_eq_prod` (`Saddle-Point-Set-Eq-Prod`):**
   For any `L : E → F → β` taking values in a preordered type `β` and any subsets `A ⊆ E` and
   `B ⊆ F`, the saddle-point set `{q : E × F | q.1 ∈ A ∧ q.2 ∈ B ∧ IsSaddlePointOn A B L q.1 q.2}`
   equals `A₀ ×ˢ B₀`, where `A₀ = {u ∈ A | ∃ p ∈ B, IsSaddlePointOn A B L u p} ⊆ A` and
   `B₀ = {p ∈ B | ∃ u ∈ A, IsSaddlePointOn A B L u p} ⊆ B`.
2. **Proposition VI.1.5 (p. 169):**
   - `convex_saddlePointComponents` (`Saddle-Point-Components-Convex`): for convex `A ⊆ V`, convex
     `B ⊆ Z`, and convex–concave `L : V → Z → ℝ` (`ConvexOn ℝ A (fun u => L u p)` for `p ∈ B` and
     `ConcaveOn ℝ B (fun p => L u p)` for `u ∈ A`), `A₀`, `B₀`, and `A₀ ×ˢ B₀` are convex.
   - `subsingleton_saddlePointFst_of_strictConvexOn` (`Saddle-Point-First-Unique-Of-Strict-Convex`):
     under `∀ p ∈ B, StrictConvexOn ℝ A (fun u => L u p)`, `A₀.Subsingleton` holds (correcting the
     printed misprint `𝒜` for `𝒜₀` on p. 169).
   - `subsingleton_saddlePointSnd_of_strictConcaveOn`
     (`Saddle-Point-Second-Unique-Of-Strict-Concave`): under
     `∀ u ∈ A, StrictConcaveOn ℝ B (fun p => L u p)`, `B₀.Subsingleton` holds.
3. **Proposition VI.1.6 (pp. 169–170) — `isSaddlePointOn_iff_variational_inequalities`
   (`Saddle-Point-Iff-Variational-Inequalities`):**
   For convex–concave `L : V → Z → ℝ` on convex subsets `A ⊆ V`, `B ⊆ Z` of real normed spaces with
   partial Gâteaux derivatives `Lu' : V → Z → StrongDual ℝ V` and `Lp' : V → Z → StrongDual ℝ Z`
   (written via `HasDerivAt` as in `EkelandTemamBasics.lean`), `(ubar, pbar) ∈ A × B` satisfies
   `IsSaddlePointOn A B L ubar pbar` iff `∀ u ∈ A, 0 ≤ Lu' ubar pbar (u - ubar)` and
   `∀ p ∈ B, Lp' ubar pbar (p - pbar) ≤ 0` (correcting `∂L/∂v` to `∂L/∂p` in printed (1.20)).
4. **Proposition VI.1.7 (pp. 170–171) — `isSaddlePointOn_add_iff_mixed_variational_inequalities`
   (`Saddle-Point-Add-Iff-Mixed-Variational-Inequalities`):**
   For `L = M + N` with `M` convex–concave and Gâteaux differentiable (`Mu'`, `Mp'`) and `N`
   convex–concave on `A` and `B`, `(ubar, pbar) ∈ A × B` satisfies
   `IsSaddlePointOn A B (fun u p => M u p + N u p) ubar pbar` iff
   `∀ u ∈ A, 0 ≤ Mu' ubar pbar (u - ubar) + N u pbar - N ubar pbar` and
   `∀ p ∈ B, Mp' ubar pbar (p - pbar) + N ubar p - N ubar pbar ≤ 0`.

## 2. Corrections to Printed Misprints (Including Counterexample)

- **Proposition VI.1.7, equation (1.23) (p. 170):** Prints `+ m(u, p̄) - m(u, p̄) ≥ 0` instead of
  `+ m(u, p̄) - m(ū, p̄) ≥ 0` (the proof 10 lines below uses the latter).
- **Proposition VI.1.7, equation (1.24) (p. 170):** Prints
  `-⟨(∂ℓ/∂p)(ū, p̄), p - p̄⟩ + m(u, p̄) - m(ū, p̄) ≥ 0`, which is false even after fixing `u → ū`
  and the first `p̄ → p`. **Counterexample:** On `V = Z = ℝ` with `A = B = ℝ`, `M = 0`, and
  `N(u, p) = -p²` (convex in `u`, concave in `p`), `(0, 0)` is a saddle point of `M + N`, yet
  `-0 + N(0, p) - N(0, 0) = -p² < 0` for all `p ≠ 0`. Applying Proposition II.2.2 to the convex
  sum `(-M(ū, ·)) + (-N(ū, ·))` gives `-⟨Mp'(ū, p̄), p - p̄⟩ - N(ū, p) + N(ū, p̄) ≥ 0`, i.e.,
  `Mp' ubar pbar (p - pbar) + N ubar p - N ubar pbar ≤ 0`.
- **Proposition VI.1.5 (p. 169):** Prints `𝒜` instead of `𝒜₀` in the primal uniqueness sentence;
  also "contains at most one point" is formalized as `Set.Subsingleton` rather than `∃!` because
  even under all standing hypotheses (1.13)–(1.16) plus strict convexity and concavity, `A₀ × B₀`
  can be empty (counterexample: `L(u, p) = exp u - exp (-p)` on `A = B = ℝ`).
- **Proposition VI.1.6, equation (1.20) (p. 170):** Prints `∂L/∂v` instead of `∂L/∂p`.

## 3. What Mathlib and the Library Already Had

- `Mathlib/Order/SaddlePoint.lean` provides `IsSaddlePointOn` and the two-point exchange lemmas
  `IsSaddlePointOn.swap_left` and `IsSaddlePointOn.swap_right`, which are used directly in
  `saddlePointSet_eq_prod`, `convex_saddlePointComponents`,
  `subsingleton_saddlePointFst_of_strictConvexOn`, and
  `subsingleton_saddlePointSnd_of_strictConcaveOn`. None of the four propositions themselves was in
  Mathlib or `lean/AnalysisBase/Convex/`.
- `lean/AnalysisBase/Convex/Minimax.lean` covers Proposition VI.1.2
  (`isSaddlePointOn_iff_primal_dual_optimal`), Proposition VI.2.1 (`von_neumann_minimax`), and
  Proposition VI.2.3 (`sion_minimax`).
- `lean/AnalysisBase/Convex/EkelandTemamBasics.lean` provides `isMinOn_iff_variational_inequality`
  (Proposition II.2.1) and `isMinOn_add_iff_mixed_variational_inequality` (Proposition II.2.2), to
  which `isSaddlePointOn_iff_variational_inequalities` and
  `isSaddlePointOn_add_iff_mixed_variational_inequalities` reduce directly.

## 4. What Is Left Out

Nothing from the task was left out; all four requested propositions are proved with zero `sorry`s.

## 5. New Definitions Needing Owner Approval

None. Two `private` helper lemmas (`isSaddlePointOn_iff_min_max` and
`isMinOn_add_real_iff_mixed_variational_inequality`) are internal to `SaddlePoints.lean`.

## 6. Uncertainties / Design Choices

- Following `EkelandTemamBasics.lean` (`isMinOn_iff_variational_inequality` and
  `isMinOn_add_iff_mixed_variational_inequality`), the topological/Banach/reflexivity assumptions in
  (1.13)–(1.16) (introduced on p. 168 for Section 2's existence theorem) are omitted where unused,
  so every theorem carries the exact hypotheses used in the proof without triggering Mathlib's
  `unusedVariables` linter.
