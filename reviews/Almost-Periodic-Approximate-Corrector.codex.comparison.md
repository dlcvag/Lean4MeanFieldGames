# Fidelity comparison: Almost-Periodic-Approximate-Corrector

## Source premises and quantifiers (recorded before Lean)

Source read first: `literature/books/Tran2021/chapter-almostperiodic.tex`, chapter 5, basic assumptions (5.3)-(5.4). Throughout, n is a finite spatial dimension, H: R^n × R^n → R is continuous, its translates in y are relatively compact in BUC(R^n × closedBall(0,R)) for every R>0, and H(y,q) tends to +infinity as |q|→infinity uniformly in y. No convexity is assumed unless explicitly added. Equations and inequalities are in the viscosity sense. BUC means bounded uniformly continuous real functions on the whole Euclidean space.

Theorem labelled thm: AP H bar and subsequent definition: fix arbitrary p and c. For each δ>0 a witness w in BUC satisfies c−δ≤H(y,p+Dw)≤c+δ in viscosity sense. A cell constant is a c for which such a w exists for every δ>0. The witness may depend on H,p,c,δ; c cannot depend on δ. An approximate corrector itself is a bounded uniformly continuous function satisfying both inequalities.

## Binder and hypothesis inventory

Rows expand the project predicates used by the statement; repeated occurrences use the same classification.

| Binder or hypothesis | Classification | Meaning and source correspondence |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension; Fin n supplies coordinates, including the harmless singleton case n=0. |
| H : ℝⁿ → ℝⁿ → ℝ | source | Hamiltonian, with space argument first. |
| p : ℝⁿ | source | Arbitrary fixed momentum. |
| c : ℝ in approximate corrector | source | Candidate level in Theorem 5.7. |
| δ : ℝ in approximate corrector | typing | Total parameter for the displayed residuals; source applications take δ>0. |
| c : ℝ in IsAlmostPeriodicCellConstant | source | One level, outside the tolerance quantifier. |
| δ : ℝ in IsAlmostPeriodicCellConstant | source | Every tolerance. |
| 0 < δ | source | Only positive tolerances required for cell constants. |
| w : ℝⁿ → ℝ | source | Existential corrector; may depend on δ. |
| Bornology.IsBounded (range w) | source | Boundedness on the whole Euclidean space. |
| UniformContinuous w | source | Uniform continuity on the whole Euclidean space. |
| upper static subsolution at c+δ | source | H(y,p+Dw) ≤ c+δ in viscosity sense. |
| lower static supersolution at c−δ | source | H(y,p+Dw) ≥ c−δ in viscosity sense. |
| x in the static viscosity predicate | standing | Every point of univ, an open domain. |
| x ∈ univ | typing | Domain membership is automatic. |
| q in the static viscosity predicate | standing | Every supergradient for subsolutions, every subgradient for supersolutions. |
| q ∈ frechetSuperdiffWithin / frechetSubdiffWithin | standing | The touching test; on univ this is exactly Tran Definitions 1.7 and 1.9. |
| ε and 0 < ε in the differential | standing | Every positive first-order error tolerance. |
| y eventually near x in the differential | standing | All sufficiently close points; the signed linear error is at most ε times distance. |
| static residual ≤ 0 / ≥ 0 | source | Correct sign for the upper / lower viscosity inequality. |
| unused scalar argument of a static cell residual | typing | Common PDE interface; these residuals do not depend on the value of the unknown. |

## Source against note; note against Lean

`lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicCell.lean:46` and `:55` reproduce the two inequalities of Theorem 5.7 and Definition 5.8 with correct signs. The uniform continuity and boundedness requirements are inside the predicate. In the cell-constant definition the quantifiers are exactly ∀δ>0 ∃w, with c and p fixed beforehand. Both viscosity directions are retained. Continuity, omitted by the underlying static predicate, follows here from UniformContinuous w.

## Definition checks

Body: PASS for both predicates. Carrier/type: PASS, real levels and functions on the full finite-dimensional Euclidean space. The raw approximate-corrector predicate accepts any real δ as the note explicitly says; its use in the cell-constant predicate and the source theorem is restricted to δ>0. At δ=0 it naturally describes an exact bounded solution, and the algebraic residuals remain meaningful outside that use. No theorem of existence for negative tolerances is smuggled in.

Representative independence: PASS, only function values and local touching inequalities are used, not quotient representatives. Characterization: PASS, this is both-sided viscosity approximate solvability, not an a.e. replacement or an exact corrector. A candidate level c need not already be Hbar(p); that is exactly the variable whose existence and uniqueness Theorem 5.7 proves. Arbitrary choice: PASS, no choice operation occurs in these predicates.

For H(y,q)=norm(q)^2, w=0 and c=norm(p)^2 are examples for every δ≥0. Adding a constant to w preserves all four clauses. At p=0,c=1,δ=1/2 no bounded corrector exists: comparison with the zero-level constant solution excludes it. Derivatives of w are not evaluated; super/subdifferentials prevent default-gradient junk. No division or integral occurs.

## Shared semantic and mechanical checks

The citation key `tranHamiltonJacobiEquationsTheory2021` was checked in `bibliography/mfgv10_nn.bib`; the chapter TeX sources were read directly from `literature/books/Tran2021/`. No other auditor's comparison was read. `mfg.py coherence` printed no statement-specific or nullary-Prop warning. It exited 1 because the generated `docs/ledger.csv` is out of date, and separately reported 349 upstream declarations without notes. Those repository-wide findings were not repaired. This is a textual fidelity audit, not a fresh compilation or kernel replay; absence of a warning is not a completeness guarantee for the export.

The relevant project predicates were expanded rather than trusted by name. No field assumes the theorem being audited. EuclideanSpace is finite-dimensional real Euclidean space; no unsupported vector-valued or infinite-dimensional extension is used. For n=0 the space is a singleton: cell values are H(0,0), oscillation is zero, convexity/continuity are automatic, and coercivity is the vacuous large-radius tail on a bounded space. This harmless endpoint does not hide a failure in positive dimension. The compact-support, L-infinity-duality, and weak-L1-compactness traps do not arise in these statements.

Form validation: `mfg.py audit-form` accepts this comparison. No audit record or source file was changed.

Verdict: PASS
The cited mathematical statement and the note agree with the Lean contract, with the representation details justified above.
