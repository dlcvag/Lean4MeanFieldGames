# Report: TRAN-VISCOUS-HJ-LOCAL-EXISTENCE

## Done (all five modules build; `check_axioms` OK on each; preflight clean; no `sorry`)

Files (`lean/PDEBase/Parabolic/`, namespace `PDEBase.Parabolic`): `ViscousHJLocalForcing.lean` (367),
`ViscousHJLocalSpace.lean` (617), `ViscousHJLocal.lean` (597), `ViscousHJLocalLambda.lean` (850),
`ViscousHJLocalLambdaUnique.lean` (~270). The packet allowed one file; the owner allowed splitting
into siblings `ViscousHJLocal*.lean` because the inherited draft was 1,515 lines.

Results with `λ = 0` (the book's equation): item 1 `LocalHyp.exists_fixed` (fixed point of the contraction `LocalHyp.phiMap_contracting`, factor 1/2, on the closed set `InSpace` of the complete space `TripleSpace n` of bounded continuous triples `(u, Du, D²u)`); item 2 `viscous_hj_local_existence`; item 3 `viscous_hj_local_unique`; item 4 `viscous_hj_local_existence_from`, `viscous_hj_local_unique_from`, `viscous_hj_local_wellPosed`.

With `λ ≥ 0` (`u_t + λu + H(x,Du) = εΔu`): `LamHyp.exists_fixed`, `viscous_hj_local_existence_lam`, `viscous_hj_local_uniqueL`, `viscous_hj_local_existence_fromL`, `viscous_hj_local_unique_fromL`, `viscous_hj_local_wellPosedL`, `viscous_hj_comparison_lam`. The time is `lamTime n ε lam A0 A1 A2 C0 C1 C2 = timeOf n ε (lamConst …)` and `lamTime_zero` shows it equals `localTime` at `λ = 0`; `IsViscousHJSolutionL.toZero` / `IsViscousHJSolution.toL` convert solutions at `λ = 0`.
The `λ = 0` theorems keep their names and signatures but are NOT literal corollaries of the `λ` ones: they were proved first, directly (the `λ` files repeat the argument with the extra term). Rewriting them as corollaries would change their proofs; say if you want that.

Uniqueness for `λ ≥ 0` follows from `whole_space_maximum_principle_zeroth_order` (no edit of `WholeSpaceComparison.lean`); its private helper lemmas are repeated in `ViscousHJLocalLambdaUnique.lean` as `lam_*`.

## Argument
Book-free route of TASK.md: contraction for Duhamel's formula on the complete space of triples, bounds from `HeatBoundedDuhamel`/`HeatDuhamelForcing` (`total_bound*`, `duhamel_diff*`), differences through linearity of the Duhamel integral (`heatDuhamelBounded_sub`), item 2 from `heatSemigroupDuhamel_classical` plus continuity of the equation up to `t = τ` (`viscous_eq_on_Ioc`), item 3 from the comparison principle.

## New definitions (need the owner's approval)
`Eucl`, `hamF`, `IsBoundedHamiltonian`, `HamBounds`, `rieszSymm`, `viscousForcing`, `jacHam`, `forcingDeriv`, `TripleSpace` (+ instance `completeSpace_tripleSpace`), `InSpace`, `InitialDatum`, `dx1`, `dx2`, `localConst`, `localTime`, `LocalHyp`, `phiFun`, `newU/newP/newQ`, `newTriple`, `phiMap`, `IsViscousHJSolution`, `IsViscousHJSolutionFrom`; and for `λ`: `lamForcing`, `lamDeriv`, `InSpaceL`, `lamConst`, `timeOf`, `lamTime`, `LamHyp`, `phiFunL`, `newUL/newPL/newQL`, `newTripleL`, `phiMapL`, `IsViscousHJSolutionL`, `IsViscousHJSolutionFromL`.
The hypothesis on `H` is the single predicate `IsBoundedHamiltonian k` (here `k = 2`, the book's `C²`; `C³` is not used).

## Draft state
The inherited draft did not compile as it stood. Fixes: the scoped notation `→ᵇ` needed `open scoped BoundedContinuousFunction`; a `map_sub` missing in one `ext` identity; argument order of `sext_fderiv_second`; a missing `(m := 1)`; a membership proof needing `show`; `hs.boundP` needs `fun p => hs.boundP p.1 p.2`; `⟨A1, hA1⟩ : NNReal` replaced by `Real.toNNReal A1`; `linarith` failed on `phiFun` versus `heatSemigroupDuhamel` terms (needed a `show`); and `CompleteSpace (TripleSpace n)` timed out in instance search, so it is assembled by hand (`completeSpace_tripleSpace`).

## Not done / caveats
- `mfg.py check` and the full `lake build` were not run (owner's override); the final `check_axioms` and preflight were.
- No notes or challenges were written (as asked). The proposal file is `docs/proposals/TRAN-VISCOUS-HJ-LOCAL-EXISTENCE.md`.
- The clone's compiled Lean was seeded by hand (`cp -c -R` of main's `.lake/build`, as `seed_build` does): `mfg.py seed-build` printed "Nothing copied" in this clone.
- Misprints: none found. Waiting times for the slot were long (first build about 14 minutes after a long queue; later builds used `with-slot --light`, which was accepted for one to three modules).
