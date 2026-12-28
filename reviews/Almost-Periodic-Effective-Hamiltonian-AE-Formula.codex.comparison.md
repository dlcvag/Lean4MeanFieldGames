# Fidelity comparison: Almost-Periodic-Effective-Hamiltonian-AE-Formula

## Source premises and quantifiers (recorded before Lean)

Source read first: `literature/books/Tran2021/chapter-almostperiodic.tex`, chapter 5, basic assumptions (5.3)-(5.4). Throughout, n is a finite spatial dimension, H: R^n × R^n → R is continuous, its translates in y are relatively compact in BUC(R^n × closedBall(0,R)) for every R>0, and H(y,q) tends to +infinity as |q|→infinity uniformly in y. No convexity is assumed unless explicitly added. Equations and inequalities are in the viscosity sense. BUC means bounded uniformly continuous real functions on the whole Euclidean space.

Corollary labelled coro: formula AP H bar a.e.: additionally assume momentum convexity at every y. For each p, Hbar(p)=inf{c∈R: exists v∈Lip∩BUC, H(y,p+Dv(y))≤c almost everywhere}. Lebesgue a.e. differentiation is supplied by Lipschitz regularity; no restriction to classical C¹ functions.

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
| hconv : ∀ y, ConvexOn ℝ univ (H y) | source | Momentum convexity at every spatial point. |
| y in hconv | source | Every spatial point; no spatial convexity assumed. |
| q₁, q₂ in momentum convexity | source | Every pair of momenta in the whole Euclidean space. |
| a, b ≥ 0 with a+b=1 in convexity | source | All convex weights, including endpoints. |
| p : ℝⁿ | source | Arbitrary fixed momentum. |
| c in the IsGLB set | source | Finite upper level. |
| v : ℝⁿ → ℝ | source | Existential competitor. |
| K : ℝ≥0 | typing | Existential Lipschitz constant. |
| LipschitzWith K v | source | Global Lip regularity. |
| Bornology.IsBounded (range v) | source | Boundedness; uniform continuity follows from Lipschitz regularity. |
| y quantified almost everywhere under volume | source | Lebesgue almost every point of ℝⁿ. |
| H y (p + gradient v y) ≤ c a.e. | source | Exactly the source a.e. subsolution inequality. |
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

Corollary 5.19 at `chapter-almostperiodic.tex:720` matches the note and `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianProperties.lean:86`. This is an open challenge. The formal target retains global Lipschitz regularity, boundedness, momentum convexity, and the Lebesgue almost-everywhere quantifier. Replacing Lip∩BUC by bounded Lipschitz is an equivalence, since Lipschitz implies uniform continuity.

Rademacher's theorem applies on finite-dimensional real Euclidean space with Lebesgue measure. Consequently the default value of gradient v at nondifferentiable points occurs only on a null set. It cannot enlarge the admissible set through a positive-measure junk derivative. No representative of an Lp equivalence class is selected: v is a specified globally Lipschitz function. IsGLB avoids a default real infimum. Constant v=0 at any upper bound for H(·,p) supplies a competitor, independently of a proof of the target.

For the equality, the Lipschitz approximate correctors give levels Hbar(p)+δ; conversely the convex mollification argument turns an a.e. subsolution at c into a C¹ bounded uniformly continuous competitor at c+ω(ε), so Hbar(p)≤c. This excludes a weak one-direction target. The constants K and witnesses v may depend on H,p,c; no uniform Lipschitz constant is claimed. H(y,q)=norm(q)^2 is a concrete satisfiable example. No integral or division occurs in the target.

## Shared semantic and mechanical checks

The citation key `tranHamiltonJacobiEquationsTheory2021` was checked in `bibliography/mfgv10_nn.bib`; the chapter TeX sources were read directly from `literature/books/Tran2021/`. No other auditor's comparison was read. `mfg.py coherence` printed no statement-specific or nullary-Prop warning. It exited 1 because the generated `docs/ledger.csv` is out of date, and separately reported 349 upstream declarations without notes. Those repository-wide findings were not repaired. This is a textual fidelity audit, not a fresh compilation or kernel replay; absence of a warning is not a completeness guarantee for the export.

The relevant project predicates were expanded rather than trusted by name. No field assumes the theorem being audited. EuclideanSpace is finite-dimensional real Euclidean space; no unsupported vector-valued or infinite-dimensional extension is used. For n=0 the space is a singleton: cell values are H(0,0), oscillation is zero, convexity/continuity are automatic, and coercivity is the vacuous large-radius tail on a bounded space. This harmless endpoint does not hide a failure in positive dimension. The compact-support, L-infinity-duality, and weak-L1-compactness traps do not arise in these statements.

Form validation: `mfg.py audit-form` accepts this comparison. No audit record or source file was changed.

Verdict: PASS
The source, note and Lean state the same result with the dependency, regularity and totalization checks above. This approves the statement, not an unimplemented proof.
