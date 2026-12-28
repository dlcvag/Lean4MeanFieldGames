# Fidelity comparison: Almost-Periodic-Effective-Hamiltonian-Inf-Sup

## Source premises and quantifiers (recorded before Lean)

Source read first: `literature/books/Tran2021/chapter-almostperiodic.tex`, chapter 5, basic assumptions (5.3)-(5.4). Throughout, n is a finite spatial dimension, H: R^n × R^n → R is continuous, its translates in y are relatively compact in BUC(R^n × closedBall(0,R)) for every R>0, and H(y,q) tends to +infinity as |q|→infinity uniformly in y. No convexity is assumed unless explicitly added. Equations and inequalities are in the viscosity sense. BUC means bounded uniformly continuous real functions on the whole Euclidean space.

Theorem labelled thm: AP formula H bar 1 and following Lipschitz reformulation: for each p, Hbar(p)=inf{c: exists v∈BUC, H(y,p+Dv)≤c}=sup{c: exists v∈BUC, H(y,p+Dv)≥c}. In the infimum only, BUC may be replaced by BUC∩Lip. All inequalities are viscosity inequalities. Finite constants c and witnesses v are existential inside the optimizing sets.

## Binder and hypothesis inventory

Project bundles are expanded field by field; the final block expands the cell-constant predicate used by the choice definition of Hbar.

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
| c in each optimizing set | source | Arbitrary real admissible level. |
| v in each optimizing set | source | Existential real-valued test function. |
| bounded range of v | source | The B in BUC. |
| UniformContinuous v (first two formulas) | source | The UC in BUC. |
| L : ℝ≥0 (third formula) | typing | Existential nonnegative Lipschitz constant, equivalent to v∈Lip. |
| LipschitzWith L v (third formula) | source | Global Lipschitz regularity. |
| subsolution at c (first/third formulas) | source | Upper inequality in viscosity sense. |
| supersolution at c (second formula) | source | Lower inequality in viscosity sense. |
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

Theorem 5.13 and its displayed Lipschitz variant (`chapter-almostperiodic.tex:523` and `:532`) match the three declarations at `lean/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonian.lean:41`, `:71`, and `:101`. All three are copied into the corresponding challenge. The note does not accidentally impose convexity, or replace viscosity supersolutions by a.e. supersolutions.

The IsGLB and IsLUB formulations are exact real order properties, not weakened one-sided bounds. Nonemptiness is supplied by approximate correctors at Hbar(p)±δ. Comparison between a bounded subsolution and a bounded supersolution at strictly ordered levels gives the other bounding direction, and letting δ decrease to zero gives the extrema. A subsolution with finite level is Lipschitz by coercivity, so the third optimizing class has the same infimum, not a restriction asserted without justification. The existential constant L is chosen with v and may depend on H,p,c,v.

Witness functions depend on their level and fixed H,p; the extremal value depends only on H,p. There is no assertion of attainment at the limiting level. For H(y,q)=norm(q)^2 the constant function supplies admissible upper levels c≥norm(p)^2 and lower levels c≤norm(p)^2. BUC supplies continuity for the static tests. There are no default derivatives, integrals or divisions; IsGLB/IsLUB introduce no default suprema. This is the whole representation theorem, not merely an inequality.

## Shared semantic and mechanical checks

The citation key `tranHamiltonJacobiEquationsTheory2021` was checked in `bibliography/mfgv10_nn.bib`; the chapter TeX sources were read directly from `literature/books/Tran2021/`. No other auditor's comparison was read. `mfg.py coherence` printed no statement-specific or nullary-Prop warning. It exited 1 because the generated `docs/ledger.csv` is out of date, and separately reported 349 upstream declarations without notes. Those repository-wide findings were not repaired. This is a textual fidelity audit, not a fresh compilation or kernel replay; absence of a warning is not a completeness guarantee for the export.

The relevant project predicates were expanded rather than trusted by name. No field assumes the theorem being audited. EuclideanSpace is finite-dimensional real Euclidean space; no unsupported vector-valued or infinite-dimensional extension is used. For n=0 the space is a singleton: cell values are H(0,0), oscillation is zero, convexity/continuity are automatic, and coercivity is the vacuous large-radius tail on a bounded space. This harmless endpoint does not hide a failure in positive dimension. The compact-support, L-infinity-duality, and weak-L1-compactness traps do not arise in these statements.

Form validation: `mfg.py audit-form` accepts this comparison. No audit record or source file was changed.

Verdict: PASS
The source, note and Lean state the same result with the dependency, regularity and totalization checks above. This approves the statement, not an unimplemented proof.
