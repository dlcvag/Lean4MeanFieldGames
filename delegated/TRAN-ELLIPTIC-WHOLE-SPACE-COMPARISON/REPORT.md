# TRAN-ELLIPTIC-WHOLE-SPACE-COMPARISON: report

## Stated and proved (all in `lean/PDEBase/Elliptic/WholeSpaceComparison.lean`, namespace `PDEBase.Elliptic`)

Signatures and proposed note names are in `docs/proposals/TRAN-ELLIPTIC-WHOLE-SPACE-COMPARISON.md`.

1. `whole_space_maximum_principle`, `whole_space_maximum_principle_iSup`,
   `whole_space_maximum_principle_solution`: `w` is `C²` and bounded above, `b` bounded (no
   continuity), `λ w + b·Dw - εΔw ≤ f ≤ M` gives `λ w ≤ M`; `λ sup w ≤ sup f`; two-sided
   `|w| ≤ M/λ` for a bounded solution with `|f| ≤ M`.
2. `static_viscous_comparison`, `static_viscous_unique`: `H` Lipschitz in `p` on `ℝⁿ × B̄(0,R)`
   uniformly in `x`, for every `R`; `u`, `v` `C²`, bounded, bounded gradient, sub- and
   supersolution of `w + H(x,Dw) = εΔw`; then `u ≤ v`, and uniqueness.
3. `static_viscous_sup_bound` (`|H(x,0)| ≤ C` gives `|u| ≤ C`) and `static_viscous_sup_bound_iSup`
   (`|u x| ≤ ⨆ y, |H y 0|`).

Nothing is left out. No `sorry`, no new definitions (only private lemmas).

## Proof

Direct route (permitted by the task): `w - δ(1+|x|²)` is bounded above and tends to `-∞`, so it
attains its maximum at `r`, where `Dw = 2δ r` and `D²w(e,e) ≤ 2δ|e|²`
(`hessian_apply_self_nonpos_of_isLocalMax`). The inequality at `r` and `2|r||B| - λ|r|² ≤ B²/λ`
give `λ(w - δ(1+|x|²)) ≤ M + δ(B²/λ + 2εn)` everywhere; `δ → 0`. No restriction to `{w > m}` is
needed since the zeroth-order term is handled by `λ > 0`. For item 2: `w = u - v`, `λ = 1`, `M = 0`,
with the drift `b(x)` built pointwise (zero where `Du = Dv`) so that `b·(Du-Dv) = H(x,Du)-H(x,Dv)`,
`|b| ≤ L`. Item 3 compares `u` with the constants `±C` (constants are solutions when `|H(x,0)|≤C`).

## Deviations and remarks

* Did not use the library's bounded-domain principles (the task allowed any correct proof); the
  sign convention of `ClassicalMaximumPrinciple.lean` is not involved.
* Continuity of `H` is not assumed (not needed). The book's `H ∈ C²`, `H, D_pH ∈ BUC` gives the
  Lipschitz bound in `p`; I did not add the `D_pH`-bounds variant.
* `C²` is `ContDiff ℝ 2` on all of `ℝⁿ`; the Laplacian is `∑ i, D²w(eᵢ,eᵢ)`.
* No misprints found. The book states none of these results (it only names "the unique bounded,
  smooth solution", lines 1431 to 1435 and 2252 to 2254).
* Nothing new needed from TauCeti. No new definitions.

## Verification

`lake build PDEBase.Elliptic.WholeSpaceComparison check_axioms` and `lake exe check_axioms` on the
module (see final message for the result). `mfg.py check` not run, as instructed (the landing
runs every gate).
