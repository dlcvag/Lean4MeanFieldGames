# Fidelity comparison: Almost-Periodic-Effective-Hamiltonian-Large-Time

## Source premises and quantifiers (recorded before Lean)

Source read first: `literature/books/Tran2021/chapter-almostperiodic.tex`, chapter 5, basic assumptions (5.3)-(5.4). Throughout, n is a finite spatial dimension, H: R^n × R^n → R is continuous, its translates in y are relatively compact in BUC(R^n × closedBall(0,R)) for every R>0, and H(y,q) tends to +infinity as |q|→infinity uniformly in y. No convexity is assumed unless explicitly added. Equations and inequalities are in the viscosity sense. BUC means bounded uniformly continuous real functions on the whole Euclidean space.

Theorem labelled thm:AP H bar large time average: for arbitrary fixed p, let w be the unique viscosity solution of w_t+H(y,p+Dw)=0 on R^n×(0,∞), w(y,0)=0. Then w(y,t)/t→−Hbar(p) uniformly in y as t→∞. Bounded uniform continuity is on finite time strips, not globally in unbounded time. The convergence threshold may depend on H,p and tolerance, never y.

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
| w : ℝ × ℝⁿ → ℝ | source | Cauchy solution, written with time first; negative-time values unused. |
| hw : IsViscositySolution (Ioi 0) ... w | source | Both PDE directions on positive time. |
| hw, subsolution component | source | Every upper touching test gives φ_t+H(y,p+D_yφ)≤0. |
| hw, supersolution component | source | Every lower touching test gives the reverse inequality. |
| φ in time-dependent viscosity tests | standing | Arbitrary C¹ test function; local tests can be extended with a cutoff. |
| ContDiff ℝ 1 φ | standing | Classical first derivatives exist for all tests. |
| t₀ and t₀ ∈ Ioi 0 | source | Every strictly positive testing time. |
| x₀ in viscosity tests | source | Every spatial point. |
| IsLocalMaxOn / IsLocalMinOn (w−φ) | standing | Local touching on the open space-time domain. |
| Riesz inverse applied to spatial linear functional | typing | Converts the differential to the Euclidean gradient without changing the Hamiltonian. |
| T in hw_cont | standing | Every finite strip endpoint. |
| hw_cont : ContinuousOn w on Icc 0 T × univ | standing | Continuity of the usual Cauchy solution up to initial time. |
| T in hw_bdd | standing | Every finite strip endpoint, independently. |
| hw_bdd : bounded image of that strip | standing | Bounded solution class on each finite strip, not for all unbounded time. |
| y in hw0 | source | Every spatial point. |
| hw0 : w (0,y) = 0 | source | Zero initial data. |
| t in the limiting family | source | Time tends to positive infinity. |
| y in TendstoUniformly | source | Uniformity on the entire spatial domain. |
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

Theorem 5.17 at `chapter-almostperiodic.tex:632` matches the note and `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean:45`. This is an open challenge. The time variable is first in Lean, but the PDE and initial condition are unchanged. The minus sign in the limit is correct. The hypothesis asks only continuity and boundedness on finite strips; it does not mistakenly require w bounded as t→infinity. For T<0 the strip is empty and these universal hypotheses impose nothing further.

The usual BUC Cauchy solution belongs to this class. The apparent extension to any bounded continuous strip solution is valid: compare it with the Lipschitz sub- and supersolutions supplied by a bounded approximate corrector v. With B bounding v and tolerance δ, comparison yields norm(w(t,y)+Hbar(p)t)≤δt+2B for t≥0. Taking t sufficiently large and then δ small proves uniform convergence, independent of y. This argument also establishes that the larger solution class does not introduce an uncontrolled behavior at spatial infinity. Thresholds may depend on H,p,δ and the corrector bound, but never on y.

The actual solution w need not be differentiable. Every derivative in the viscosity predicate is of a C¹ test, so fderiv is genuine. Time and space derivatives are extracted by (1,0) and the spatial injection, and Riesz duality supplies exactly p+D_yφ. Division by t is safe on every eventual neighborhood of atTop; the value at t=0 is ignored. For H(y,q)=norm(q)^2, w(t,y)=−norm(p)^2 t satisfies every hypothesis and realizes the asserted limit. The target is uniform on all of ℝⁿ, not merely locally uniform.

## Shared semantic and mechanical checks

The citation key `tranHamiltonJacobiEquationsTheory2021` was checked in `bibliography/mfgv10_nn.bib`; the chapter TeX sources were read directly from `literature/books/Tran2021/`. No other auditor's comparison was read. `mfg.py coherence` printed no statement-specific or nullary-Prop warning. It exited 1 because the generated `docs/ledger.csv` is out of date, and separately reported 349 upstream declarations without notes. Those repository-wide findings were not repaired. This is a textual fidelity audit, not a fresh compilation or kernel replay; absence of a warning is not a completeness guarantee for the export.

The relevant project predicates were expanded rather than trusted by name. No field assumes the theorem being audited. EuclideanSpace is finite-dimensional real Euclidean space; no unsupported vector-valued or infinite-dimensional extension is used. For n=0 the space is a singleton: cell values are H(0,0), oscillation is zero, convexity/continuity are automatic, and coercivity is the vacuous large-radius tail on a bounded space. This harmless endpoint does not hide a failure in positive dimension. The compact-support, L-infinity-duality, and weak-L1-compactness traps do not arise in these statements.

Form validation: `mfg.py audit-form` accepts this comparison. No audit record or source file was changed.

Verdict: PASS
The source, note and Lean state the same result with the dependency, regularity and totalization checks above. This approves the statement, not an unimplemented proof.
