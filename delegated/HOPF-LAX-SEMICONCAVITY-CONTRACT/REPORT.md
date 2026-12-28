# Report: `HOPF-LAX-SEMICONCAVITY-CONTRACT`

## Notes written

- `vault/PDEBase/HamiltonJacobi/Hopf-Lax-Semiconcavity-Initial-Data.md`
  - Lean declaration: `PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_initial` (in `lean/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.lean`)
  - Source: `evansPartialDifferentialEquations2010`, §3.3.3, Lemma 3 (p. 129)
  - `challenge` field omitted (blocked; see below)
- `vault/PDEBase/HamiltonJacobi/Hopf-Lax-Semiconcavity-Uniformly-Convex.md`
  - Lean declaration: `PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_uniformConvex` (in `lean/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.lean`)
  - Source: `evansPartialDifferentialEquations2010`, §3.3.3, Lemma 4 (p. 130)
  - `challenge` field omitted (blocked; see below)

## Challenges written and built

- **None.** Neither `Challenges/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.lean` nor `Challenges/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.json` was created, and no `lake build` was run, because every public theorem in `lean/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.lean` is blocked from a challenge by project definitions outside `Spec/` and `Interface/`.

## Definitions blocking challenges

Both public theorems in `lean/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.lean` depend on definitions declared in `lean/PDEBase/HamiltonJacobi/HopfLax.lean`, which is outside `Spec/` and `Interface/`:

- `PDEBase.HamiltonJacobi.hopfLax` (defined in `lean/PDEBase/HamiltonJacobi/HopfLax.lean`, unfolding to `PDEBase.HamiltonJacobi.hopfLaxInf` in the same file) — blocks both `hopfLax_semiconcave_of_initial` and `hopfLax_semiconcave_of_uniformConvex`.
- `PDEBase.HamiltonJacobi.Superlinear` (defined in `lean/PDEBase/HamiltonJacobi/HopfLax.lean`) — blocks `hopfLax_semiconcave_of_initial`.

Per task instructions, these definitions were not moved or copied, both theorems were omitted from challenges, no empty challenge files were created, and `challenge` was omitted from both vault notes. Once `hopfLax` (with `hopfLaxInf`) and `Superlinear` are placed in `Spec/` (or `Interface/`) and given definition notes, the challenge module `Challenges.PDEBase.HamiltonJacobi.HopfLaxSemiconcavity` can be created and `[[...]]` definition-note links added to both statements.

## Results left out / unnamed headline results

- **Results left out of notes:** None. Both public declarations in `lean/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.lean` now have notes.
- **Unnamed headline results:** None. All other declarations in `lean/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.lean` are `private` helper lemmas (`term_lower_bound`, `bddBelow_hopfLax_term`, `hopfLaxInf_le_term`, `exists_hopfLax_term_lt`, `convexOn_line_sub_quad`, `quad_lower_bound_of_hessian`, `midpoint_le_of_hessian`, `bddAbove_legendre_term`, `legendre_exists_linear_lower_bound`, `legendre_midpoint_smooth`).
- **Missing bibliography keys:** None (`evansPartialDifferentialEquations2010` is present in `bibliography/mfgv10_nn.bib`).
- **Missing definition notes:** Neither `PDEBase.HamiltonJacobi.hopfLax` nor `PDEBase.HamiltonJacobi.Superlinear` currently has a vault note, so no `[[...]]` definition links were added to either Statement.

## Vacuity and fidelity checks

Neither theorem is vacuous or false; both are faithful to Evans (2010), §3.3.3, Lemmas 3 and 4 (pp. 129–130), with the following points verified and documented in each note's `## Fidelity` section:

1. **`hopfLax_semiconcave_of_initial`**:
   - Hypotheses are satisfiable for all `n : ℕ` (e.g., $L(q) = |q|^2$, $g \equiv 0$, $K = 0$, $C = 0$, $t = 1$).
   - `ht : 0 < t` avoids division by zero in `t⁻¹`; `comap norm atTop` in `Superlinear L` avoids `‖q‖ = 0`.
   - `hL`, `hLs`, and `hg` guarantee `BddBelow` for the Hopf–Lax family on the nonempty space `EuclideanSpace ℝ (Fin n)`, so `hopfLax` is a genuine real infimum and never Mathlib's junk `sInf` value `0`.
   - Minor differences from Evans: standing §3.3.2 hypotheses are made explicit (required to avoid junk `sInf` values), `⨅ y` replaces $\min_y$, and Lean allows `n = 0` and any `C : ℝ` (for $n \ge 1$, `hg` and `hg_sc` jointly imply $C \ge 0$).
2. **`hopfLax_semiconcave_of_uniformConvex`**:
   - Hypotheses are satisfiable for all `n : ℕ` (e.g., $H(p) = \frac{1}{2}|p|^2$, $\theta = 1$, $L(q) = \frac{1}{2}|q|^2$, $g \equiv 0$, $K = 0$, $t = 1$).
   - `hH_smooth : ContDiff ℝ 2 H` ensures `fderiv ℝ H` and `fderiv ℝ (fderiv ℝ H) p` are genuine Fréchet derivatives everywhere.
   - `hH_smooth`, `hθ : 0 < θ`, and `hH_uconv` guarantee `BddAbove` for `p ↦ ⟪p, q⟫ - H p` (so `L q` is a genuine real supremum, never junk `sSup` value `0`) and linear lower growth of `L` of every slope (so together with `hg`, `hopfLax` is a genuine real infimum, never junk `0`).
   - `hθ : 0 < θ` and `ht : 0 < t` guarantee `θ * t > 0`, so neither `t⁻¹` nor `1 / (θ * t)` divides by zero.
   - Minor differences from Evans: coordinate-free Hessian `fderiv ℝ (fderiv ℝ H) p ξ ξ` in place of coordinate sums in (35), convexity and superlinearity of $H$ and $L$ deduced rather than assumed separately, explicit Lipschitz hypothesis on $g$, `⨅ y` in place of $\min_y$, explicit constant $1 / (\theta t)$, and `n = 0` allowed.

## Validation performed

- Ran read-only Python validation using `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`): both notes parsed cleanly with `check_statement` returning `[]`, valid bibliography key `evansPartialDifferentialEquations2010`, and valid LaTeX fragments.

## Uncertainties

- None.
