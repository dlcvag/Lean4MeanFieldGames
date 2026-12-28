# Fidelity comparison: Viscosity-Uniqueness-Cauchy

Auditor: codex. Date: 7 December 2026.

## Source premises reconstructed before reading the note or Lean

This section was written before opening the note, solution module or challenge.
The source is Tran, `tranHamiltonJacobiEquationsTheory2021`, the author's
`literature/books/Tran2021/chapter1-HJ.tex`, read in the main checkout at
`` because this worktree
has no `literature/` directory. No other auditor's comparison was read.

The Cauchy uniqueness corollary at lines 1216–1223 fixes arbitrary finite
Euclidean dimension n and an autonomous Hamiltonian H(x,p) satisfying
the section's standing condition (lines 1038–1044): a single C > 0 works
for every x,y,p,q in R^n in the bounds
|H(x,p)-H(y,p)| <= C(1+|p|)|x-y| and
|H(x,p)-H(x,q)| <= C|p-q|. For every pair u,v of viscosity solutions of
the same Cauchy problem, u equals v for all x and all t > 0. Their initial
values both equal the same u0, so equality also holds at t = 0.

The solution convention (Definition 1.5, lines 316–331) imposes boundedness
and uniform continuity on finite time strips, not a global bound uniform
over all positive times. Each function satisfies both the subsolution and
supersolution C1 touching tests on positive time, using the time derivative
and spatial gradient of the test. The printed Du in Definition 1.5 is a
misprint, as shown by lines 296–303 and 1174–1195. Applying the finite-strip
comparison theorem (lines 1088–1094) twice, on any T > 0, gives equality
on the entire closed strip [0,T], hence on all nonnegative times.

There is no coercivity, convexity, solution differentiability, or solution
Lipschitz hypothesis. Uniqueness is an implication for any two solutions,
not an existence theorem. It introduces no constants or chosen witnesses.

## Verdict and source verification

Verdict: PASS

The note gives the genuine uniqueness implication in the source's BUC class,
with the common datum and every structural assumption stated explicitly.
Its finite-strip form recovers the positive-time source result by arbitrary
choice of T; the absence of a separate infinite-time wrapper is disclosed.

The canonical bibliography contains the Tran and Evans keys. I checked Evans,
`literature/books/foundations/Evans2010.pdf`, section 10.2, printed pp. 586–590
(PDF pages 597–601), including a rendered visual check of p. 587 because its
OCR loses inequality bars. Evans explicitly defines the finite-strip BUC
solution class at p. 586 and Theorem 1 at p. 587 asserts at most one such
solution. His condition (3) allows C >= 0, exactly as Lean does. Thus this
finite-strip formulation is also directly printed in the second cited source.
The test-gradient correction is recorded as `TRAN-DEF-TEST-GRADIENT` and
misprint 1; no source statement is silently repaired here.

## Complete binder and hypothesis accounting

Let E = `EuclideanSpace ℝ (Fin d)`, E* = `E →L[ℝ] ℝ`, S = [0,T] x E.
The production signature at
`lean/PDEBase/HamiltonJacobi/ViscosityUniqueness.lean`, lines 648–666,
matches the corresponding challenge signature exactly. The table includes
the binders inside hypotheses and every conjunct of the project solution
predicate; there is no additional solution structure.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`, finite Euclidean spatial dimension | standing |
| `T : ℝ`, arbitrary finite horizon | source |
| `C : ℝ`, common structural constant | source |
| `hT : 0 < T` | source |
| `hC : 0 ≤ C`; Evans section 10.2 (3), p. 587 | source |
| `H₀ : E* → E → ℝ`, autonomous Hamiltonian | source |
| Continuous real dual E* used to represent the Euclidean gradient | typing |
| `hHp`, uniform momentum Lipschitz inequality | source |
| `hHp.p : E*`, arbitrary first momentum | source |
| `hHp.q : E*`, arbitrary second momentum | source |
| `hHp.x : E`, arbitrary position | source |
| `hHx`, spatial Lipschitz inequality with `1 + ‖p‖` | source |
| `hHx.p : E*`, arbitrary momentum | source |
| `hHx.x : E`, arbitrary first position | source |
| `hHx.y : E`, arbitrary second position | source |
| `g : E → ℝ`, common initial datum | source |
| `u : ℝ × E → ℝ`, first solution | source |
| `v : ℝ × E → ℝ`, second solution | source |
| Ambient total-function extensions of u and v; no conditions outside S | typing |
| `hu_bdd : Bornology.IsBounded (u '' S)` | source |
| `hu_uc : UniformContinuousOn u S` | source |
| `hv_bdd : Bornology.IsBounded (v '' S)` | source |
| `hv_uc : UniformContinuousOn v S` | source |
| `hu_sol : IsViscositySolution (Ioo 0 T) (fun _ x p => H₀ p x) u` | source |
| `hv_sol : IsViscositySolution (Ioo 0 T) (fun _ x p => H₀ p x) v` | source |
| The time, space and momentum lambda binders of the autonomous lift | typing |
| `hu_init : ∀ x, u (0,x) = g x` | source |
| `hu_init.x : E`, every initial position | source |
| `hv_init : ∀ x, v (0,x) = g x` | source |
| `hv_init.x : E`, every initial position | source |
| Conclusion `p : ℝ × E`, every evaluation point | source |
| Conclusion membership `p ∈ Icc 0 T ×ˢ univ` | source |
| `IsViscositySolution.d`, same finite dimension | typing |
| `IsViscositySolution.I`, the open interval `(0,T)` | source |
| `IsViscositySolution.H`, the autonomous lift of H₀ | source |
| `IsViscositySolution.u`, each of u and v | source |
| `hu_sol.1`, u's subsolution conjunct | source |
| `hu_sol.2`, u's supersolution conjunct | source |
| `hv_sol.1`, v's subsolution conjunct | source |
| `hv_sol.2`, v's supersolution conjunct | source |
| In each subsolution conjunct: `d`, the shared dimension | typing |
| In each subsolution conjunct: `I = Ioo 0 T` | source |
| In each subsolution conjunct: `H`, the shared autonomous Hamiltonian | source |
| In each subsolution conjunct: solution function argument u or v | source |
| In each subsolution conjunct: arbitrary test `φ : ℝ × E → ℝ` | source |
| In each subsolution conjunct: `ContDiff ℝ 1 φ` | source |
| In each subsolution conjunct: arbitrary `t₀ : ℝ` | source |
| In each subsolution conjunct: `t₀ ∈ I` | source |
| In each subsolution conjunct: arbitrary `x₀ : E` | source |
| In each subsolution conjunct: relative local maximum of solution minus φ | source |
| In each supersolution conjunct: `d`, the shared dimension | typing |
| In each supersolution conjunct: `I = Ioo 0 T` | source |
| In each supersolution conjunct: `H`, the shared autonomous Hamiltonian | source |
| In each supersolution conjunct: solution function argument u or v | source |
| In each supersolution conjunct: arbitrary test `φ : ℝ × E → ℝ` | source |
| In each supersolution conjunct: `ContDiff ℝ 1 φ` | source |
| In each supersolution conjunct: arbitrary `t₀ : ℝ` | source |
| In each supersolution conjunct: `t₀ ∈ I` | source |
| In each supersolution conjunct: arbitrary `x₀ : E` | source |
| In each supersolution conjunct: relative local minimum of solution minus φ | source |

## Source against note, and note against Lean

The prose and Lean both assert equality only on S, not equality of arbitrary
extensions for negative times or after T. Both PDE hypotheses use `(0,T)`,
not `[0,T]`; the endpoints in the conclusion follow from the initial data
and continuity. A global-time solution has the required strip properties
for every finite T, so applying this result at any T > t yields the source's
global positive-time conclusion. No bound uniform over all time is added.
The common datum does not need a separately stated BUC assumption: it inherits
boundedness and uniform continuity from the trace of either solution. No
existence is claimed for arbitrary g, so impossible data do not make the
theorem misleading.

Momentum as a continuous functional is the Riesz-isometric representation
of the Euclidean gradient; it preserves the norms in both structural bounds.
Time-first space-time and momentum-first H are coordinate-order conventions.
The product norm in Lean is uniformly equivalent to the usual Euclidean
product norm, preserving the BUC class. C = 0 is explicitly allowed by Evans;
it can also be replaced by C + 1 for Tran without affecting the conclusion.
The d = 0 instance is a nonempty scalar-time problem, not a contradiction.
The note's qualification that Tran's corollary does not restate the function
class is reasonable: that class is inherited from his viscosity convention
and comparison theorem, not an optional smoothness assumption.

## Dependency definitions: five separate checks

The complete bodies were inspected in
`lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`, lines 56–98.

- Body: PASS. `IsViscositySolution` is exactly the conjunction of subsolution
  and supersolution. Their inequalities use the time component of `fderiv φ`
  and its spatial restriction, with <= 0 at maxima and >= 0 at minima.
- Carrier/type: PASS. These are predicates on actual real-valued functions
  over finite Euclidean space-time. BUC and initial data are explicit theorem
  assumptions rather than hidden fields. There is no arbitrary Banach-valued
  target or missing geometric structure.
- Independence of representatives: PASS. There are no quotient representatives.
  Relative extrema use only values in the domain; since `(0,T) × E` is open,
  they coincide locally with ambient extrema. Arbitrary extensions elsewhere
  have no effect on the hypotheses or the conclusion on S.
- Characterization: PASS. Every domain-local C1 test extends near its touching
  point to a global C1 test by a smooth cutoff supported inside the open domain.
  Constant shifts normalize touching values. Adding a positive quadratic to
  an upper test or subtracting one from a lower test makes the extremum strict
  and keeps its first derivative unchanged. Thus global tests and non-strict
  extrema describe the same local PDE tests as Tran's convention.
- Arbitrary choice/junk: PASS. No chosen representative, zero fallback,
  integration or division enters these predicates. The `ContDiff ℝ 1`
  hypothesis forces the derivatives to be genuine; no derivative of the
  nonsmooth candidate solution is evaluated.

## Nonvacuity, constants, readability, and weak targets

For every d and T > 0, `H₀ = 0`, `C = 0` and constant `u = v = g = a`
satisfy every hypothesis: the derivative of any smooth touching test is zero
at an interior extremum. This verifies both solution conjuncts, rather than
merely assigning a value to an abstract solution predicate. Boundedness and
uniform continuity on the closed strip are compatible with the PDE.

The conclusion has no existential constants or chosen witnesses and holds
at every point of the closed strip. The actual proof applies comparison in
the two directions using opposite components of the two solution conjunctions
and the two initial equalities. It is therefore full uniqueness in the stated
class, not a theorem assuming equality or a comparison oracle. It does not
pretend to prove existence. Every binder has a standard mathematical reading.
No support condition on a restricted measure, L-infinity dual identification,
unjustified vector-valued calculus, or L1 weak compactness inference occurs.

## Mechanical warnings and verification scope

The shared read-only coherence inspection confirmed that `project.input_hash`
matches `.lake/build/lean4mfg/inputs.sha` before running the CLI implementation
`mfg.check_coherence(root, False)`. The current export contains the audited
declaration. There was no warning naming this note or its target, and
`coherence.disguised_theorems` on the seven requested notes returned `[]`.
In particular, no nullary Prop-valued definition is assumed. The only local
definition closure consists of the three parameterized viscosity predicates
expanded above. Global coherence did not pass: it reports stale
`docs/ledger.csv`, plus the separate generic backlog of 426 upstream declarations
without notes. Nothing was rewritten. This audit did not build Lean or run
any record-writing or git-writing command.

The required read-only form check was run with the exact tool path supplied
in the request and both assigned comparison paths; it exited 0 and reported
`the form is right (PASS)` for this file.
