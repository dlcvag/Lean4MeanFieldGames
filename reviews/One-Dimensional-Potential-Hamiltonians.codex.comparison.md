# Fidelity comparison: One-Dimensional-Potential-Hamiltonians

## Source premises (recorded before reading the note or Lean)

The mechanical Hamiltonian is H(y,p)=|p|^2/2-V(y); the norm Hamiltonian in dimension one is H(y,p)=|p|-V(y). V is a continuous periodic real potential, with extra normalizations only in subsequent propositions. All y,p are quantified; scalar momentum is the one-dimensional case. Source: literature/books/Tran2021/chapter-periodic.tex:1200–1209,2717–2720,2773–2781.

Source refinement before opening Lean: the note cites Example 4.17, at chapter-periodic.tex:1058–1074, which explicitly uses |p|^2-V, without the factor 1/2 of the later mechanical example. Proposition 4.44 at lines 2875–2891 uses |p|-V. Both assume continuous periodic V with minimum zero for their effective-Hamiltonian conclusions; those restrictions are not necessary to define either formula. These are the relevant source formulas for this audit.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| V : ℝ → ℝ, for quadraticPotentialHamiltonian | source |
| y : EuclideanSpace ℝ (Fin 1), spatial input | source |
| p : EuclideanSpace ℝ (Fin 1), momentum input | source |
| V : ℝ → ℝ, for normPotentialHamiltonian | source |
| y : EuclideanSpace ℝ (Fin 1), spatial input of norm formula | source |
| p : EuclideanSpace ℝ (Fin 1), momentum input of norm formula | source |


Verdict: PASS

Source against note: Example 4.17 uses |p|²-V, with coefficient one, whereas the later mechanical example uses a half. The note cites the correct example and makes no coefficient error. Proposition 4.44 uses |p|-V. The source assumes continuous periodic V with minimum zero to compute the effective Hamiltonians. The note explicitly separates those theorem hypotheses from the two algebraic definitions; no claim about an effective Hamiltonian for an arbitrary discontinuous or nonperiodic V is made.

Note against Lean: at `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:82` and :88 the bodies are exactly ‖p‖²-V(y 0) and ‖p‖-V(y 0). A one-dimensional Euclidean vector has norm |p₀|, so these reproduce both scalar formulas. There are no hidden structure hypotheses.

Separate definition verdicts: **body PASS**; **carrier PASS** (the explicit one-coordinate Euclidean encoding of the line); **representatives PASS** on the stated real-line carrier, and on the torus when V is periodic; **characterization PASS** (equalities of formulas, not only examples satisfying an unrelated predicate); **choice PASS** (none). General V does not define a torus function, and the note does not claim otherwise. Continuity, periodicity and minimum zero are deliberately absent from the formula constructors, not silently dropped from a theorem.

For V=0 and p₀=2 the values are 4 and 2; at p=0 both are -V(y₀), checking sign and exponent. For continuous periodic V, boundedness on one period supplies coercivity, while neither convexity nor nonnegativity of V is required to define the formulas. There is no quotient representative selection, integration, division, infimum or differentiation. No theorem witnesses or constants are being asserted by this note.


## Mechanical checks and scope

The read-only `coherence.disguised_theorems` routine used by `mfg.py coherence` was run on these notes and their existing production-export closures: all requested declarations were present and no warning was returned. This avoids the full command's automatic export rebuild and file writes. The relevant source definitions were also inspected directly; no argument-free project proposition is assumed. No fresh compilation or kernel replay is claimed. No other auditor's comparison was read.

These are definitions, not substitutes for the chapter's existence, homogenization or nonuniqueness theorems; there is no challenge. The compact-support, L-infinity duality, vector-valued duality and L1 weak-compactness traps do not arise. The carriers are explicit finite-dimensional real Euclidean spaces (or the real line). The misprint list in `paper_registry/misprints/Tran2021.md` was checked; none changes these definitions. Form validation: `mfg.py audit-form`.
