# Fidelity audit: Norm-Potential-Corrector-Uniqueness

Auditor: codex. Only the requested comparison is edited.

## Source premises (recorded before opening Lean or challenges)

Source: Tran (2021), `literature/books/Tran2021/chapter-periodic.tex`, 2875–2918, except where another chapter is explicitly named. The source files were read from the main checkout’s literature directory, which is absent in this worktree.

Standing conventions: Euclidean finite dimension, real scalar Hamiltonians, continuous viscosity solutions tested with C¹ functions, and torus functions represented by ℤⁿ-periodic lifts. Chapter 4 basic assumptions at lines 71–79 are periodicity and coercivity uniform in the spatial variable; continuity is stated at line 32.

For continuous 1-periodic V with min V=0 and every |p|≥∫₀¹V, viscosity correctors for H=|q|−V are unique modulo additive constants. In the proof p≥∫V is assumed without loss of generality: integrating |p+v′|=p−∫V+V forces p+v′≥0 almost everywhere, then v′=V−∫V and v is C¹. For negative p the sign reverses. The boundary |p|=∫V is included; a normalized primitive gives a corrector.

## Source against note; note against Lean

The note states the explicit level abs(p)−mean V, which permits dropping min V=0 as disclosed. This strengthening is valid: only V≥0 and abs(p)≥mean V are needed for the sign argument and primitive construction. The Statement matches all three Lean declarations. The source’s uniqueness for all continuous torus correctors reduces to this Lipschitz class by coercivity, so there is no unannounced regularity restriction.

Checked note: `vault/PDEBase/HamiltonJacobi/Norm-Potential-Corrector-Uniqueness.md`. Challenge: `Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.lean`. Production declarations:

- `PDEBase.HamiltonJacobi.cell_1d_deriv_eq_of_ge_mean` — `lean/PDEBase/HamiltonJacobi/CorrectorExamples/OneDimUniqueness.lean:230`.
- `PDEBase.HamiltonJacobi.cell_1d_unique_up_to_const_of_ge_mean` — `lean/PDEBase/HamiltonJacobi/CorrectorExamples/OneDimUniqueness.lean:339`.
- `PDEBase.HamiltonJacobi.cell_1d_primitive_isSolution_of_ge_mean` — `lean/PDEBase/HamiltonJacobi/CorrectorExamples/OneDimUniqueness.lean:370`.

The challenge imports specification modules rather than its solution. Signatures were compared as text (ignoring whitespace) and the direct-term/structure proof forms were inspected separately; there is no target weakening between the production declaration and challenge. This is a fidelity audit, not a fresh build or kernel replay.

## Binder and hypothesis table

Rows with a repeated role apply to each declaration of this note in which that role occurs. Existential/output binders and expanded project predicates are included as well as input hypotheses.

| Binder or hypothesis | Classification | Meaning and quantification |
|---|---|---|
| V | source | Continuous real potential, quantified in each theorem. |
| hV_cont | source | Continuity. |
| hV_per | source | 1-periodicity. |
| hV_nn | source | Nonnegativity at every y. |
| y in hV_nn | source | Every real point. |
| p | source | Arbitrary real momentum. |
| hp | source | mean V≤abs(p), including equality. |
| K (derivative theorem) | source | Nonnegative Lipschitz constant of v. |
| v | source | Candidate real corrector. |
| hv_lip | source | LipschitzWith K v. |
| hv_per | source | Period one. |
| hv_sol | source | Both viscosity inequalities at level abs(p)−mean V. |
| K₁ (uniqueness theorem) | source | Nonnegative Lipschitz constant for v₁. |
| K₂ (uniqueness theorem) | source | Nonnegative Lipschitz constant for v₂. |
| v₁ | source | First candidate corrector. |
| v₂ | source | Second candidate corrector. |
| hv₁_lip | source | First corrector Lipschitz. |
| hv₁_per | source | First corrector periodic. |
| hv₁_sol | source | First corrector solves the displayed equation. |
| hv₂_lip | source | Second corrector Lipschitz. |
| hv₂_per | source | Second corrector periodic. |
| hv₂_sol | source | Second corrector solves the displayed equation. |
| c in conclusion | source | Existential additive difference. |
| y in conclusions | source | Every real point; the derivative identity is everywhere. |
| meanV, local definition | source | Integral of V over [0,1]. |
| v₀, local definition | source | Integral from 0 to y of the signed, mean-zero potential. |
| x in integrals | source | Real integration variable on bounded intervals. |
| Ω in the static predicates | standing | All ℝⁿ here unless the theorem explicitly supplies an open Ω. |
| F in the static predicates | standing | The displayed real equation, with the level moved to the left. |
| r in the equation operator | typing | Real value argument for the static PDE signature; used as λr or by F where stated, otherwise ignored because the cell equation is independent of the solution value. |
| u in the static predicates | standing | The function being tested; continuity is supplied separately. |
| x in the static predicates | standing | Every point of Ω. |
| x ∈ Ω | standing | Only points of the equation domain are tested. |
| q in the static predicates | standing | Every Fréchet supergradient for a subsolution, subgradient for a supersolution. |
| q ∈ D⁺Ωu(x) or q ∈ D⁻Ωu(x) | standing | Touching inequality, not a differentiability assumption on u. |
| δ in the relative differential | standing | Every positive error tolerance. |
| 0 < δ | standing | The small-error condition. |
| z in the relative differential | standing | All sufficiently close points of Ω, via the neighbourhood filter. |

## Constants and witnesses

The additive constant depends on the two solutions, namely v₁(0)−v₂(0), and not on y. The derivative formula depends on V and the sign of p, not the chosen corrector or its Lipschitz constant. The primitive is fixed by value zero at the origin.

## Definitions

The targets are theorems. Their project-defined predicates were nevertheless unfolded for this audit. Static solution **body: PASS**: conjunction of the ≤0 superdifferential and ≥0 subdifferential tests (`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:73`, `:86`, `:98`). **Carrier/type: PASS**: real functions on finite Euclidean space. **Representative independence: PASS**: all domains used here are open (often all space), where relative and ambient differentials agree; periodicity is the literal integer-translation equation (`lean/AnalysisBase/Spec/Domains/Torus.lean:27`). **Characterization: PASS**: continuous functions and the source’s C¹ touching tests agree with these differentials by Tran’s Theorem 1.8; continuity is supplied or proved in these statements rather than hidden in the PDE predicate. **Arbitrary choice: PASS** for these predicates: none uses choice or a numerical fallback. Empty individual differential sets are legitimate, and do not make the full continuous solution notion vacuous.

## Vacuity, junk values, endpoints and proof check

Lipschitz functions are absolutely continuous on compact intervals, so integration of their a.e. derivatives gives endpoint differences; mere integrability of an arbitrary derivative would not suffice. Equality in ∫abs(p+v′)≥abs(∫(p+v′)) forces the stated sign. The resulting continuous derivative density identifies v with its primitive plus a constant, proving C¹ and eliminating deriv fallback. At p=0 the hypotheses force mean V=0, hence V=0 by continuity/nonnegativity, so either sign convention gives derivative zero. Every integral is genuine. V=0 with any constant v is a witness, and the threshold endpoints are retained.

The hypotheses and conclusions are readable as the elementary PDE statements above. The known compact-support/density trap, L∞ duality trap, and L¹ weak-compactness trap are not used by these targets. All vector calculus here is real and finite-dimensional, so no missing infinite-dimensional target assumption is concealed. Any empty-set or zero-dimensional case mentioned above is separate from the substantive nonempty witnesses.

## Mechanical findings

`mfg.py coherence` was run read-only after verifying that the existing export is current. It reported no argument-free Prop warnings for any requested statement. It exited 1 for a stale `docs/ledger.csv` and eight missing Smooth-Periodic-Function note links; no records were regenerated. It reported no note-specific coherence problem for this note.

## Verdict

Verdict: PASS

The source, mathematical Statement, and formal targets agree in the stated scope.

Validation: `mfg.py audit-form` accepted this comparison’s verdict line and binder table. Only the requested comparison files were created; no audit or approval was recorded.
