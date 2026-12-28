# Fidelity comparison: GR-Signed-Integral

Auditor: codex (OpenAI). 2026-12-01.

## Source reconstruction, recorded before opening notes or Lean

Source: `literature/papers/GomesRicciardi2026/final_version.tex` in the main checkout (the worktree has no literature directory).

Definition defmfg (780–826): u∈BV(Q_T), so its distributional time derivative is a finite signed measure; u_t^{ac} is its Lebesgue density relative to dt dx, determined almost everywhere. Integrating a function against a signed measure means its Jordan positive integral minus its Jordan negative integral, with absolute integrability. The singular derivative is retained independently of its absolutely continuous density.

## Binder and hypothesis inventory

Rows for bundles include their individual fields; the `.mk` constructors take precisely these parameters and fields, and projections take the corresponding bundle. Ambient implicit N is included. Local summation/integration/evaluation indices are listed where needed; standard Mathlib typeclass infrastructure is typing, not an added mathematical premise.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| N : ℕ | typing | Finite coordinate index; the paper setting N≥1 is imposed by Hypothesis.dim_pos, not by the raw carrier. |
| integralSigned: τ | source | Finite signed derivative measure and measurable integrable test in the intended use. |
| integralSigned: f | source | Finite signed derivative measure and measurable integrable test in the intended use. |
| timeDerivAC: τ | source | Finite signed derivative measure and measurable integrable test in the intended use. |
| integralSigned integrands: z | typing | Ambient space-time integration/evaluation variable. |
| timeDerivAC evaluation: z | typing | Ambient space-time integration/evaluation variable. |

## Comparison and definition checks

Source → note: the Jordan integral and density of the absolutely continuous part are the correct operations. Note → Lean: integralSigned subtracts positive and negative Jordan integrals; timeDerivAC is SignedMeasure.rnDeriv against ambient volume. I checked Mathlib/MeasureTheory/VectorMeasure/Decomposition/Lebesgue.lean: rnDeriv is the difference of the two positive-measure RN densities, so it does not assume the original signed measure is absolutely continuous.

Body: PASS on integrable tests. Carrier/type: PASS for a finite signed measure and real density. Representative independence: PASS up to volume-a.e. equality for the density, and total-variation-a.e. equality for the integral. Characterization: PASS in the source use. Arbitrary choice: PASS a.e.; the chosen RN representative is not a pointwise canonical derivative.

The unguarded integralSigned is a totalized operation, not an assertion that every arbitrary f is integrable. For example a positive measure with nonintegrable f would return the Bochner default rather than an infinite extended integral. That behavior must not be used to infer an integral identity. Here its only defining use is green_time: carried forces both Jordan parts to be concentrated on the bounded cylinder; a global C¹ test is bounded on its compact closure, hence integrable for both finite Jordan parts. The note's “bounded continuous test” means bounded on that support, not globally bounded (the global test t is allowed). No junk integral therefore enters that identity. Taking τ=0 gives zero density; a Dirac mass in the cylinder also has zero density a.e., correctly retaining the singular mass in integralSigned rather than in timeDerivAC.

## Scope and mechanical checks

Read the named declarations and their project-defined dependency bodies in `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`. The citation `gomesTimeDependentFirstOrder2024` resolves in `bibliography/mfgv10_nn.bib` to Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (2026); the local TeX title and authors agree. The bibliography key's 2024 suffix is not the source version. Source line references above were checked in that TeX, not inferred from another review. No other comparison or seeded-test fixture was read.

`python3 tools/mfg.py coherence` completed with exit 1 because `docs/ledger.csv` is stale. It printed no warning for any declaration in this comparison and no argument-free Prop warning for these definitions. Its GR warnings concern the open task records for the proved existence and uniqueness theorems, not these definitions; the other warnings concern FGU/GPSM tasks, plus a project-wide count of 393 undocumented upstream declarations. No ledger was rewritten. Inspection of the actual definition bodies found no hidden nullary proposition. No compilation or proof certification is claimed by this fidelity review.

These are definitions and assumption predicates, not weakened substitutes for an existence or uniqueness theorem. There are no theorem-output constants to audit; existential witnesses below have exactly the dependencies stated. The L∞ duality, vector-valued duality and L¹ weak-compactness traps do not occur here. Support and derivative/integral totalization are checked explicitly where relevant.

Verdict: PASS

The source, note and Lean agree within the explicitly documented standing setting and recorded rulings, with the totalization and boundary qualifications above. No excess hypothesis or counterexample in that setting was found.
