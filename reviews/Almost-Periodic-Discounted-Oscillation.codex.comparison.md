# Fidelity comparison: Almost-Periodic-Discounted-Oscillation

## Source premises and quantifiers (recorded before Lean)

Source read first: `literature/books/Tran2021/chapter-almostperiodic.tex`, chapter 5, basic assumptions (5.3)-(5.4). Throughout, n is a finite spatial dimension, H: R^n × R^n → R is continuous, its translates in y are relatively compact in BUC(R^n × closedBall(0,R)) for every R>0, and H(y,q) tends to +infinity as |q|→infinity uniformly in y. No convexity is assumed unless explicitly added. Equations and inequalities are in the viscosity sense. BUC means bounded uniformly continuous real functions on the whole Euclidean space.

Proposition labelled pro: AP osc: fix p. For every λ>0 let v^λ be the bounded viscosity solution of λv^λ+H(y,p+Dv^λ)=0. Then λ sup_y |v^λ(y)−v^λ(0)|→0 as λ→0+. Equivalently for every ε>0 there is δ>0, depending on H,p,ε, such that for every 0<λ<δ and every y the scaled difference is <ε. The discounted solution has a Lipschitz bound independent of λ, derived from coercivity.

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
| v : ℝ → ℝⁿ → ℝ | source | Family of solutions at positive discount; extension to nonpositive λ is irrelevant. |
| hv | source | Family hypothesis, expanded in the next five rows. |
| λ : ℝ | source | Every discount parameter. |
| 0 < λ | source | Positive discount only. |
| Continuous (v λ) | standing | Continuity of the viscosity solution. |
| Bornology.IsBounded (range (v λ)) | standing | Bounded solution class on the whole space. |
| IsStaticViscositySolution of λr+H(y,p+q) | source | Both the upper and lower tests for the discounted equation. |
| x in the static viscosity predicate | standing | Every point of univ, an open domain. |
| x ∈ univ | typing | Domain membership is automatic. |
| q in the static viscosity predicate | standing | Every supergradient for subsolutions, every subgradient for supersolutions. |
| q ∈ frechetSuperdiffWithin / frechetSubdiffWithin | standing | The touching test; on univ this is exactly Tran Definitions 1.7 and 1.9. |
| ε and 0 < ε in the differential | standing | Every positive first-order error tolerance. |
| y eventually near x in the differential | standing | All sufficiently close points; the signed linear error is at most ε times distance. |
| static residual ≤ 0 / ≥ 0 | source | Correct sign for the upper / lower viscosity inequality. |
| r in the discounted residual | typing | Value argument of the PDE interface, evaluated at v λ y; λ*r is essential here. |
| ε : ℝ | source | Every error tolerance in the pointwise conclusion. |
| 0 < ε | source | Positive error. |
| λ₀ : ℝ and 0 < λ₀ | source | Existential positive threshold before λ and y. |
| λ ∈ Ioo 0 λ₀ | source | All sufficiently small positive discounts. |
| y : ℝⁿ in the conclusion/supremum | source | All space points; uniformity is retained. |

## Source against note; note against Lean

Proposition 5.5 matches the two targets in `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicDiscounted.lean:27` and `:43` and the production signatures at `lean/PDEBase/HamiltonJacobi/AlmostPeriodicDiscounted.lean:570` and `:640`. The center is v^λ(0), not a spatial mean, and the limit filter is nhdsWithin 0 (Ioi 0), not a two-sided limit. The ≤ε pointwise form is equivalent to the source's limit by applying it at ε/2. The threshold may depend on H,p,ε and the named family, but bounded discounted solutions are unique, so family choice does not add mathematical dependence; it never depends on y.

The source uses the usual BUC solution. Asking only bounded and continuous is equivalent under these hypotheses: boundedness of λv gives a uniform energy bound, coercivity bounds every viscosity supergradient, and the standard cone comparison yields global Lipschitz continuity. Thus no extra class of spurious continuous solutions changes the theorem. Existence is supplied independently by `exists_discounted_solution`, not assumed by hH.

For H(y,q)=norm(q)^2 one has v^λ(y)=−norm(p)^2/λ for λ>0, so the oscillation is zero. For each positive λ boundedness of v^λ makes the range of absolute differences bounded above and nonempty (y=0 supplies zero). Therefore the real iSup is genuine on the entire eventual domain of the filter; arbitrary values at λ≤0 cannot affect the limit. Static viscosity predicates use no derivative default; no action integral occurs. This is the actual uniform oscillation theorem, not a pointwise-in-y weakening.

## Shared semantic and mechanical checks

The citation key `tranHamiltonJacobiEquationsTheory2021` was checked in `bibliography/mfgv10_nn.bib`; the chapter TeX sources were read directly from `literature/books/Tran2021/`. No other auditor's comparison was read. `mfg.py coherence` printed no statement-specific or nullary-Prop warning. It exited 1 because the generated `docs/ledger.csv` is out of date, and separately reported 349 upstream declarations without notes. Those repository-wide findings were not repaired. This is a textual fidelity audit, not a fresh compilation or kernel replay; absence of a warning is not a completeness guarantee for the export.

The relevant project predicates were expanded rather than trusted by name. No field assumes the theorem being audited. EuclideanSpace is finite-dimensional real Euclidean space; no unsupported vector-valued or infinite-dimensional extension is used. For n=0 the space is a singleton: cell values are H(0,0), oscillation is zero, convexity/continuity are automatic, and coercivity is the vacuous large-radius tail on a bounded space. This harmless endpoint does not hide a failure in positive dimension. The compact-support, L-infinity-duality, and weak-L1-compactness traps do not arise in these statements.

Form validation: `mfg.py audit-form` accepts this comparison. No audit record or source file was changed.

Verdict: PASS
The cited mathematical statement and the note agree with the Lean contract, with the representation details justified above.
