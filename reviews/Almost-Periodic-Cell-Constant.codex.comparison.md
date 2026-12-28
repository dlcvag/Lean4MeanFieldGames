# Fidelity comparison: Almost-Periodic-Cell-Constant

## Source premises and quantifiers (recorded before Lean)

Source read first: `literature/books/Tran2021/chapter-almostperiodic.tex`, chapter 5, basic assumptions (5.3)-(5.4). Throughout, n is a finite spatial dimension, H: R^n × R^n → R is continuous, its translates in y are relatively compact in BUC(R^n × closedBall(0,R)) for every R>0, and H(y,q) tends to +infinity as |q|→infinity uniformly in y. No convexity is assumed unless explicitly added. Equations and inequalities are in the viscosity sense. BUC means bounded uniformly continuous real functions on the whole Euclidean space.

Theorem labelled thm: AP H bar: for each p∈R^n there exists exactly one c∈R such that for every δ>0 there exists w∈BUC satisfying c−δ≤H(y,p+Dw)≤c+δ. Neither exact nor sublinear corrector existence is asserted. c depends on H,p; w also on δ.

## Binder and hypothesis inventory

Rows expand the project predicates used by the statement; repeated occurrences use the same classification.

| Binder or hypothesis | Classification | Meaning and source correspondence |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension; Fin n supplies coordinates, including the harmless singleton case n=0. |
| H : ℝⁿ → ℝⁿ → ℝ | source | Hamiltonian, with space argument first. |
| hH : IsAlmostPeriodicCoerciveHamiltonian H | standing | Exactly the two chapter assumptions, expanded below. |
| hH.almostPeriodic | standing | IsAlmostPeriodicInSpace H, Definition 5.3. |
| R : ℝ in almostPeriodic | source | Universally quantified strip radius. |
| 0 < R | source | Positive radii exhaust momentum space. |
| h : bounded continuous strip function | typing | Witness packaging the restriction of H in the uniform-norm function space. |
| y in the restriction identity | source | Every spatial point. |
| p in closedBall 0 R | source | Every momentum in the closed strip. |
| h (y,p) = H y p | typing | The witness is the restriction, not an independently chosen Hamiltonian. |
| UniformContinuous h | source | The U in BUC. |
| z in translateInSpace h | source | Every spatial translation; momentum stays fixed. |
| IsCompact (closure (range (translateInSpace h))) | source | Relative compactness of the full translation orbit. |
| hH.coercive | standing | Uniform momentum coercivity, not any solvability axiom. |
| M : ℝ in coercive | source | Every energy threshold. |
| R : ℝ in coercive | source | Existential radius depending on H,M only. |
| y in coercive | source | Every spatial point, after the radius is chosen. |
| p in coercive | source | Every momentum, after the radius is chosen. |
| R ≤ norm p | source | Outside the radius. |
| M ≤ H y p | source | Uniform lower bound. |
| p : ℝⁿ | source | Arbitrary fixed momentum. |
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
| hc in the identification theorem | source | Assumed cell-constant property of the arbitrary c; expanded above. |
| c′ and its cell-constant property in ∃! | source | Every competing level must equal c. |

## Source against note; note against Lean

Theorem 5.7 is stated in full, not only its uniqueness half. The three signatures at `lean/PDEBase/HamiltonJacobi/AlmostPeriodicCell.lean:288`, `:298`, and `:306` agree with `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicCell.lean:26` and its two following targets. The note accurately separates existence/uniqueness from the two consequences identifying the chosen effective Hamiltonian.

The witnesses have the source's dependencies: c depends on H,p only; δ is universally quantified afterwards; the bounded function w may depend on δ. Existence and uniqueness are not fields of hH. The proof of existence obtains c from bounded discounted values and the oscillation estimate; comparison of strict levels yields uniqueness. The identification theorem explicitly uses Classical.epsilon_spec on the established existence theorem, and the last theorem uses uniqueness.

## Vacuity, definitions, and target strength

For H(y,q)=norm(q)^2 the unique level is norm(p)^2, with w=0 at every tolerance. BUC is essential for uniqueness: allowing affine unbounded w would introduce other levels. The predicate retains this bound. The choice operator cannot return junk under hH because existence is proved; its possible arbitrary value without solvability is outside every use here. Static test definitions have no default derivatives. No integral or division is present. The challenge imports definitions, not the existence theorem; this is a genuine independent target and the note does not imply existence of exact sublinear correctors.

## Shared semantic and mechanical checks

The citation key `tranHamiltonJacobiEquationsTheory2021` was checked in `bibliography/mfgv10_nn.bib`; the chapter TeX sources were read directly from `literature/books/Tran2021/`. No other auditor's comparison was read. `mfg.py coherence` printed no statement-specific or nullary-Prop warning. It exited 1 because the generated `docs/ledger.csv` is out of date, and separately reported 349 upstream declarations without notes. Those repository-wide findings were not repaired. This is a textual fidelity audit, not a fresh compilation or kernel replay; absence of a warning is not a completeness guarantee for the export.

The relevant project predicates were expanded rather than trusted by name. No field assumes the theorem being audited. EuclideanSpace is finite-dimensional real Euclidean space; no unsupported vector-valued or infinite-dimensional extension is used. For n=0 the space is a singleton: cell values are H(0,0), oscillation is zero, convexity/continuity are automatic, and coercivity is the vacuous large-radius tail on a bounded space. This harmless endpoint does not hide a failure in positive dimension. The compact-support, L-infinity-duality, and weak-L1-compactness traps do not arise in these statements.

Form validation: `mfg.py audit-form` accepts this comparison. No audit record or source file was changed.

Verdict: PASS
The cited mathematical statement and the note agree with the Lean contract, with the representation details justified above.
