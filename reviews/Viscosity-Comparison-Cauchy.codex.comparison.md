# Fidelity comparison: Viscosity-Comparison-Cauchy

Auditor: codex. Date: 7 December 2026.

## Source premises reconstructed before reading the note or Lean

This section was written before opening the note, solution module or challenge.
The source is Tran, `tranHamiltonJacobiEquationsTheory2021`, the author's
`literature/books/Tran2021/chapter1-HJ.tex`, read in the main checkout at
`` because this worktree
has no `literature/` directory. No other auditor's comparison was read.

The Cauchy comparison theorem at lines 1088–1094 concerns arbitrary finite
Euclidean dimension n, arbitrary autonomous H(x,p), and every finite T > 0.
The section's standing condition (lines 1038–1044, restating lines 815–822)
is that one constant C > 0 works for every x,y,p,q in R^n:
|H(x,p)-H(y,p)| <= C(1+|p|)|x-y| and
|H(x,p)-H(x,q)| <= C|p-q|. The functions u and v are arbitrary bounded,
uniformly continuous real-valued functions on R^n x [0,T], respectively
a viscosity subsolution and supersolution in positive time, with ordered
initial traces. The source writes them as sub/supersolutions of the same
Cauchy problem; Definition 1.5 (lines 316–331) includes u(x,0) <= u0(x)
and v(x,0) >= u0(x), while Step 3 (lines 1154–1167) uses only u(x,0) <= v(x,0).
The conclusion is u(x,t) <= v(x,t) for every x and every 0 <= t <= T.

The source viscosity convention uses arbitrary C1 touching test functions,
with the test time derivative and spatial gradient at the touching point.
The printed Du in Definition 1.5 is contradicted by its derivation at
lines 296–303 and by the tests in this theorem's proof (lines 1174–1195):
Dphi is intended. Strict touching and equality of values are normalizations,
not regularity assumptions on u or v. BUC is explicitly defined at line 309.
No coercivity, convexity, solution differentiability, solution Lipschitz
regularity, or existence premise is part of the comparison theorem. There
are no witnesses or conclusion constants whose dependencies can be hidden.

## Verdict and source verification

Verdict: PASS

The note and target express the full finite-strip comparison principle with
the source's hypotheses, not comparison assuming a comparison oracle.
The only project predicates in the statement unfold to the genuine viscosity
tests described below. All assumptions have a source or typing justification.

The canonical bibliography contains both cited keys. I also checked Evans,
`literature/books/foundations/Evans2010.pdf`, section 10.2, printed pp. 586–590
(PDF pages 597–601); p. 587 was rendered and visually checked, because the OCR
turns weak inequalities into strict ones. Evans's condition (3) explicitly
allows C >= 0 and his Theorem 1 is uniqueness in the bounded uniformly
continuous class on a finite strip. Its doubling proof uses precisely the
subsolution/supersolution inequalities. Tran prints comparison itself, so
Evans is supporting context rather than a falsely identified comparison theorem.
The source-gradient correction is already recorded as
`TRAN-DEF-TEST-GRADIENT` and misprint 1; this audit does not silently change it.

## Complete binder and hypothesis accounting

Here E denotes `EuclideanSpace ℝ (Fin d)`, E* its continuous real dual, and
S = [0,T] x E. The challenge and production theorem have identical signatures
(`Challenges/PDEBase/HamiltonJacobi/ViscosityUniqueness.lean`, lines 36–52;
`lean/PDEBase/HamiltonJacobi/ViscosityUniqueness.lean`, lines 388–404).
Rows for universally quantified variables inside hypotheses are included.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`, the finite Euclidean spatial dimension | standing |
| `T : ℝ`, arbitrary finite time horizon | source |
| `C : ℝ`, one common Lipschitz constant | source |
| `hT : 0 < T` | source |
| `hC : 0 ≤ C`; Evans section 10.2 (3), p. 587, includes zero | source |
| `H₀ : E* → E → ℝ`, the autonomous Hamiltonian | source |
| `E* = E →L[ℝ] ℝ` in place of vector momentum, using the Euclidean Riesz isometry | typing |
| `hHp`, the uniform momentum Lipschitz inequality | source |
| `hHp.p : E*`, universally quantified first momentum | source |
| `hHp.q : E*`, universally quantified second momentum | source |
| `hHp.x : E`, universally quantified position | source |
| `hHx`, the position bound with factor `1 + ‖p‖` | source |
| `hHx.p : E*`, universally quantified momentum | source |
| `hHx.x : E`, universally quantified first position | source |
| `hHx.y : E`, universally quantified second position | source |
| `u : ℝ × E → ℝ`, candidate subsolution | source |
| `v : ℝ × E → ℝ`, candidate supersolution | source |
| Total-function extension of `u` and `v` outside S; no imposed values there | typing |
| `hu_bdd : Bornology.IsBounded (u '' S)` | source |
| `hu_uc : UniformContinuousOn u S` | source |
| `hv_bdd : Bornology.IsBounded (v '' S)` | source |
| `hv_uc : UniformContinuousOn v S` | source |
| `hu_sub : IsViscositySubsolution (Ioo 0 T) (fun _ x p => H₀ p x) u` | source |
| `hv_sup : IsViscositySupersolution (Ioo 0 T) (fun _ x p => H₀ p x) v` | source |
| The ignored time argument, position and momentum arguments of the autonomous lift | typing |
| `hinit : ∀ x, u (0,x) ≤ v (0,x)`; the initial ordering used in Tran's Step 3 | source |
| `hinit.x : E`, every initial position | source |
| Conclusion `p : ℝ × E`, arbitrary evaluation point | source |
| Conclusion membership `p ∈ Icc 0 T ×ˢ univ` | source |
| `IsViscositySubsolution.d`, the same dimension | typing |
| `IsViscositySubsolution.I`, instantiated as `(0,T)` | source |
| `IsViscositySubsolution.H`, instantiated as the autonomous lift | source |
| `IsViscositySubsolution.u`, instantiated as u | source |
| Subsolution test `φ : ℝ × E → ℝ`, arbitrary global test extension | source |
| Subsolution `ContDiff ℝ 1 φ`, C1 test regularity | source |
| Subsolution `t₀ : ℝ`, arbitrary touching time | source |
| Subsolution `t₀ ∈ I`, interior-time membership | source |
| Subsolution `x₀ : E`, arbitrary touching position | source |
| Subsolution `IsLocalMaxOn (u - φ) (I ×ˢ univ) (t₀,x₀)` | source |
| `IsViscositySupersolution.d`, the same dimension | typing |
| `IsViscositySupersolution.I`, instantiated as `(0,T)` | source |
| `IsViscositySupersolution.H`, instantiated as the autonomous lift | source |
| `IsViscositySupersolution.u`, instantiated as v | source |
| Supersolution test `φ : ℝ × E → ℝ`, arbitrary global test extension | source |
| Supersolution `ContDiff ℝ 1 φ`, C1 test regularity | source |
| Supersolution `t₀ : ℝ`, arbitrary touching time | source |
| Supersolution `t₀ ∈ I`, interior-time membership | source |
| Supersolution `x₀ : E`, arbitrary touching position | source |
| Supersolution `IsLocalMinOn (v - φ) (I ×ˢ univ) (t₀,x₀)` | source |

There are no project-defined structures or bundles in this statement. The two
predicates' complete binder lists and hypotheses are expanded above. The
underlying Mathlib normed-space instances and linear-map operations only
provide the usual Euclidean real calculus.

## Source against note, and note against Lean

Both comparisons are exact after the explicitly documented coordinate order
changes `(x,t)` to `(t,x)` and `H(x,p)` to `H₀(p,x)`. The Riesz isometry
identifies the norm of a spatial differential with the gradient norm, so it
preserves both Lipschitz bounds, including their common constant. The product
max norm used by Lean is equivalent to the Euclidean product norm, preserving
boundedness, uniform continuity, and local extrema.

Tran's pair of initial inequalities is used only through `u(0,x) ≤ v(0,x)`;
the note expressly says this. No existence, regularity, or comparison assertion
is hidden in `hinit`. Evans explicitly admits zero C; alternatively any bound
with C = 0 also has a positive bound C + 1, and C does not occur in the
conclusion. Dimension zero causes no vacuity: E is a singleton and the result
becomes comparison for scalar functions of time. The PDE hypotheses are on
the open strip and the conclusion includes both endpoints; bounded uniform
continuity supplies the terminal trace, rather than assuming the desired
inequality at T. Nothing is asserted outside the closed strip.

## Dependency definitions: five separate checks

The definitions were read directly in
`lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`, lines 56–86.

- Body: PASS. The subsolution inequality is the time component
  `fderiv ℝ φ (t₀,x₀) (1,0)` plus H applied to the spatial restriction
  `fderiv ... .comp (ContinuousLinearMap.inr ...)`, with sign <= 0.
  Supersolutions use local minima and sign >= 0. They differentiate the test,
  never the possibly nonsmooth solution.
- Carrier/type: PASS. Actual real-valued functions on finite Euclidean
  space-time are the correct objects. BUC and initial order are supplied
  separately by the theorem, so omitting them from the interior PDE predicate
  loses no premise.
- Independence of representatives: PASS. There are no equivalence classes.
  Relative extrema depend only on values on the time-space domain. Because
  `(0,T) × E` is open, these are exactly the ambient local extrema used by
  the source; modifications outside the domain cannot affect the tests.
- Characterization: PASS. A local C1 test on the open strip can be multiplied
  by a smooth cutoff supported in a small ball about the touching point and
  extended by zero; it agrees near that point with a global C1 test. Conversely,
  global tests restrict to local ones. Add a constant to arrange touching value
  equality. Add `ε((t-t₀)^2 + ‖x-x₀‖^2)` for a subsolution test, or subtract it
  for a supersolution test, to make touching strict without changing either
  derivative at the point. Thus the source's normalizations do not restrict
  the represented solution class.
- Arbitrary choice/junk: PASS. These bodies contain no chosen witness,
  fallback branch, integral or division. C1 regularity guarantees that every
  `fderiv` used is a genuine derivative. Proof-level classical choices do not
  enter the meaning of the statement.

## Nonvacuity, dependencies, and weak-target checks

For every d and T > 0, take `H₀ = 0`, `C = 0`, `u = v = 0`.
All Lipschitz, BUC and initial conditions hold. Any smooth test touching a
constant at an interior point has zero derivative, so both viscosity tests
hold. More substantively, constant ordered functions `u = a`, `v = b` with
a <= b give the comparison direction without assuming equality.

The conclusion contains no new constant or witness. Its point is universally
quantified; it cannot depend on a favorable choice of a maximizer or a time.
The proof uses coercive spatial penalties and the Lipschitz conditions to
contradict a positive difference, as in the source, and does not take comparison
as an assumption. All hypotheses have readable standard mathematical meanings.
This is the advertised comparison theorem itself, not a smooth-only lemma or
a conditional reduction standing in for it. The compact-support-on-restricted-
measure, L-infinity-duality, vector-target-space, and L1 weak compactness traps
do not occur: the result has no integration, quotient function space, duality
of Lp, or compactness assumption of that kind.

## Mechanical warnings and verification scope

The shared read-only coherence inspection checked that `project.input_hash`
equals `.lake/build/lean4mfg/inputs.sha`, then called the CLI implementation
`mfg.check_coherence(root, False)` against that current export. It printed
no warning for this note or statement. In particular, the mechanical
`coherence.disguised_theorems` scan on the seven requested notes returned
`[]`: no nullary Prop-valued definition is being assumed here. Inspection
of this statement's two local definition dependencies agrees with that
result; they are parameterized viscosity predicates, not unproved claims.
The global command returned failure because `docs/ledger.csv` is out of date,
and separately reported the generic backlog of 426 upstream declarations
without notes. Those are not a successful global coherence check, and were
left untouched. No build, audit-record command or git write was performed.

The required read-only form check was run with the exact tool path supplied
in the request and both assigned comparison paths; it exited 0 and reported
`the form is right (PASS)` for this file.
