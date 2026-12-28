# Fidelity audit: Periodic-Fokker-Planck-Scheme

Auditor: codex.

## Premises reconstructed before opening Lean or the challenge

The mathematical brief in `tasks/SCHEMES-PERIODIC-FP-MIDPOINT.toml:20`
is the available independent specification. It describes a private formalization,
not a printed theorem. This checkout has no `literature/` directory; no printed
citation can therefore be verified here. Initial source-discovery search exposed
snippets of the notes, including their no-printed-source declarations, before this
record was written; no Lean or challenge has yet been opened. This audit uses
`plan.md` section 7's project-lemma rule and supplies an independent derivation,
not a claim of fidelity to an unavailable paper or private implementation.

The brief quantifies universally over an integer N >= 1, a uniform periodic grid
Z/N, real mesh h, real time increment dt, and real grid functions nu, b, U, m.
For genuine finite differences h is nonzero; for a genuine time quotient dt is
nonzero. Positivity requires h > 0 and dt > 0. No smoothness, normalization,
constant-coefficient assumption, or positivity of arbitrary test functions is
implicit. Indices and their shifts are modulo N. The coordinate x_i = xMin + h i
uses representatives 0,...,N-1 and is not a periodic affine coordinate.

The specified operators are Dc U_i = (U_(i+1)-U_(i-1))/(2h),
Delta U_i = (U_(i+1)-2U_i+U_(i-1))/h^2,
H U_i = -nu_i Delta U_i - b_i Dc U_i, and
F m_i = -Delta(nu m)_i + Dc(b m)_i. Stabilization uses
nu_i = max(nu, h |b_i|/2). The matrix must represent F, including coinciding
neighbors when N = 1 or 2. Mass is h sum m; moments are h sum x m and h sum x^2 m.
A midpoint step universally quantifies three grid functions m0, mh, m1 subject
exactly to mh = (m0+m1)/2 and (m1-m0)/dt + F mh = 0 at every node.

Expected conclusions: adjointness and zero sums for arbitrary grid functions;
mass preservation for every such step with dt != 0; midpoint nonnegativity
under h,dt > 0, m0 >= 0 and h|b_j|/2 <= nu_j for every j; endpoint
nonnegativity additionally under dt nu_j/h^2 <= 1. Linear and quadratic test
identities require h != 0 and interior indices i != 0,-1. Moment balances
require the midpoint density to vanish at both seam nodes 0,-1, not periodicity
of the affine coordinate. Expected first-moment rate is h sum b mh and
second-moment rate is 2h sum (nu + x b) mh. Two-dimensional mass is
h^2 sum_(i,j) m_ij. A Strang step consists of a first-coordinate dt/2 step,
a second-coordinate dt step, and a first-coordinate dt/2 step, with separate
coefficient functions, intermediate densities and midpoint densities. Mass and
nonnegativity follow with the corresponding hypotheses for every slice and
substep. No constant depending secretly on the density or grid is allowed;
the two examples are fixed five-node existential witnesses, one positive,
nonstationary and mass one, the other interior-supported with nonzero moment rates.

Verdict: PASS

The thirteen definitions characterize the declared periodic scheme, including its
explicitly disclosed totalized values, and contain no hidden hypotheses.

## Source against note and audit scope

Both front matters have `sources: []` and the `project-lemma` tag. Both Fidelity
sections expressly disclaim a printed source. `mfg.py references --note ... --check`
was run separately for each note and reported no reference errors and zero checked
anchors for these source-free notes. Thus no paper citation, coverage claim or
misprint correction is being silently accepted. The task record is treated only as
mathematical specification data, not as authority to execute its porting directions.
`docs/SPEC_CHANGES.md:1284` records creation of the Spec module, explicitly without
approving it. The pass below rests on direct comparison and independent mathematics.

In the tables, `source` means the mathematical brief reconstructed above, including
the definition of a midpoint step and its Strang composition; it does not mean a
printed publication. `standing` denotes N >= 1 and its `NeZero N` encoding.
The predicates are conjunctions rather than structures: their full components are
expanded as fields below. There are no hidden regularity or invertibility fields.
All names are in `NumericsBase.Schemes`.

## Binder and predicate-field table

| Binder or hypothesis | Classification |
|---|---|
| `periodicCentralDiff`: `N : ℕ` | source |
| `periodicCentralDiff`: `h : ℝ` | source |
| `periodicCentralDiff`: `U : ZMod N → ℝ` | source |
| `periodicCentralDiff`: `i : ZMod N` | source |
| `periodicLaplacian`: `N : ℕ` | source |
| `periodicLaplacian`: `h : ℝ` | source |
| `periodicLaplacian`: `U : ZMod N → ℝ` | source |
| `periodicLaplacian`: `i : ZMod N` | source |
| `periodicGridViscosity`: `h : ℝ` | source |
| `periodicGridViscosity`: `ν : ℝ` | source |
| `periodicGridViscosity`: `b : ℝ` | source |
| `periodicHJBOp`: `N : ℕ` | source |
| `periodicHJBOp`: `h : ℝ` | source |
| `periodicHJBOp`: `ν : ZMod N → ℝ` | source |
| `periodicHJBOp`: `b : ZMod N → ℝ` | source |
| `periodicHJBOp`: `U : ZMod N → ℝ` | source |
| `periodicHJBOp`: `i : ZMod N` | source |
| `periodicFPOp`: `N : ℕ` | source |
| `periodicFPOp`: `h : ℝ` | source |
| `periodicFPOp`: `ν : ZMod N → ℝ` | source |
| `periodicFPOp`: `b : ZMod N → ℝ` | source |
| `periodicFPOp`: `m : ZMod N → ℝ` | source |
| `periodicFPOp`: `i : ZMod N` | source |
| `periodicFPMatrix`: `N : ℕ` | source |
| `periodicFPMatrix`: `h : ℝ` | source |
| `periodicFPMatrix`: `ν : ZMod N → ℝ` | source |
| `periodicFPMatrix`: `b : ZMod N → ℝ` | source |
| `periodicGridNode`: `N : ℕ` | source |
| `periodicGridNode`: `xMin : ℝ` | source |
| `periodicGridNode`: `h : ℝ` | source |
| `periodicGridNode`: `i : ZMod N` | source |
| `periodicMass`: `N : ℕ` | source |
| `periodicMass`: `[NeZero N]` | standing |
| `periodicMass`: `h : ℝ` | source |
| `periodicMass`: `m : ZMod N → ℝ` | source |
| `periodicFirstMoment`: `N : ℕ` | source |
| `periodicFirstMoment`: `[NeZero N]` | standing |
| `periodicFirstMoment`: `xMin : ℝ` | source |
| `periodicFirstMoment`: `h : ℝ` | source |
| `periodicFirstMoment`: `m : ZMod N → ℝ` | source |
| `periodicSecondMoment`: `N : ℕ` | source |
| `periodicSecondMoment`: `[NeZero N]` | standing |
| `periodicSecondMoment`: `xMin : ℝ` | source |
| `periodicSecondMoment`: `h : ℝ` | source |
| `periodicSecondMoment`: `m : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep`: `N : ℕ` | source |
| `IsPeriodicFPMidpointStep`: `h : ℝ` | source |
| `IsPeriodicFPMidpointStep`: `Δt : ℝ` | source |
| `IsPeriodicFPMidpointStep`: `ν : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep`: `b : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep`: `m0 : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep`: `mHalf : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep`: `m1 : ZMod N → ℝ` | source |
| `periodicMass2D`: `N : ℕ` | source |
| `periodicMass2D`: `[NeZero N]` | standing |
| `periodicMass2D`: `h : ℝ` | source |
| `periodicMass2D`: `m : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `N : ℕ` | source |
| `IsPeriodicStrangStep2D`: `h : ℝ` | source |
| `IsPeriodicStrangStep2D`: `Δt : ℝ` | source |
| `IsPeriodicStrangStep2D`: `ν₁ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `b₁ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `ν₂ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `b₂ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `ν₁' : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `b₁' : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `m0 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `m13 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `mHalf1 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `m23 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `mHalf2 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `m1 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `mHalf3 : ZMod N → ZMod N → ℝ` | source |
| `periodicFPOp`: j : ZMod N in ν j * m j | source |
| `periodicFPOp`: j : ZMod N in b j * m j | source |
| `periodicFPMatrix`: i : ZMod N, row argument | source |
| `periodicFPMatrix`: j : ZMod N, column argument | source |
| `periodicMass`: i : ZMod N, finite-sum index | source |
| `periodicFirstMoment`: i : ZMod N, finite-sum index | source |
| `periodicSecondMoment`: i : ZMod N, finite-sum index | source |
| `periodicMass2D`: i : ZMod N, outer-sum index | source |
| `periodicMass2D`: j : ZMod N, inner-sum index | source |
| `IsPeriodicFPMidpointStep`: first conjunct: ∀ i, mHalf i = (m0 i + m1 i)/2 | source |
| `IsPeriodicFPMidpointStep`: i : ZMod N in first conjunct | source |
| `IsPeriodicFPMidpointStep`: second conjunct: ∀ i, (m1 i - m0 i)/Δt + F mHalf i = 0 | source |
| `IsPeriodicFPMidpointStep`: i : ZMod N in second conjunct | source |
| `IsPeriodicStrangStep2D`: first conjunct: ∀ j, first-coordinate step m0 → m13 of length Δt/2 | source |
| `IsPeriodicStrangStep2D`: j : ZMod N, first-substep slice | source |
| `IsPeriodicStrangStep2D`: i : ZMod N, each first-substep coefficient and density slice | source |
| `IsPeriodicStrangStep2D`: second conjunct: ∀ i, second-coordinate step m13 → m23 of length Δt | source |
| `IsPeriodicStrangStep2D`: i : ZMod N, second-substep slice | source |
| `IsPeriodicStrangStep2D`: j : ZMod N, second-substep coordinate | source |
| `IsPeriodicStrangStep2D`: third conjunct: ∀ j, first-coordinate step m23 → m1 of length Δt/2 | source |
| `IsPeriodicStrangStep2D`: j : ZMod N, third-substep slice | source |
| `IsPeriodicStrangStep2D`: i : ZMod N, each third-substep coefficient and density slice | source |
| `IsPeriodicStrangStep2D`: first-substep midpoint field: mHalf1 i j = (m0 i j + m13 i j)/2 | source |
| `IsPeriodicStrangStep2D`: first-substep equation field: (m13 i j - m0 i j)/(Δt/2) + F₁(mHalf1) i j = 0 | source |
| `IsPeriodicStrangStep2D`: second-substep midpoint field: mHalf2 i j = (m13 i j + m23 i j)/2 | source |
| `IsPeriodicStrangStep2D`: second-substep equation field: (m23 i j - m13 i j)/Δt + F₂(mHalf2) i j = 0 | source |
| `IsPeriodicStrangStep2D`: third-substep midpoint field: mHalf3 i j = (m23 i j + m1 i j)/2 | source |
| `IsPeriodicStrangStep2D`: third-substep equation field: (m1 i j - m23 i j)/(Δt/2) + F₁′(mHalf3) i j = 0 | source |

## Definition-by-definition checks

The bodies are in `lean/NumericsBase/Spec/Schemes/PeriodicFokkerPlanck.lean`.
The following separate verdicts apply to each definition. “Representation PASS”
means intrinsic arithmetic on the grid, or the explicitly specified canonical
coordinate section; it does not assert invariance under changing that section.

| Definition and line | Body | Carrier/type | Representatives | Characterization | Arbitrary choice |
|---|---|---|---|---|---|
| `periodicCentralDiff`:38 | PASS: numerator U(i+1)-U(i-1), denominator 2h | PASS: real stencil on ZMod N | PASS: modular shifts | PASS: exact centred difference for h != 0 | PASS: no choice; disclosed zero division |
| `periodicLaplacian`:43 | PASS: coefficients 1,-2,1 over h² | PASS: real stencil | PASS: modular shifts | PASS: second difference for h != 0 | PASS: same disclosed totalization |
| `periodicGridViscosity`:48 | PASS: max(ν,h abs(b)/2) | PASS: scalar real coefficients, applied pointwise when needed | PASS: no representative involved | PASS: exact specified stabilization | PASS: max is unique and explicit |
| `periodicHJBOp`:53 | PASS: -ν Delta U - b Dc U | PASS: coefficient grid functions and real output | PASS: modular | PASS: stated frozen HJB operator, including drift sign | PASS: no selection |
| `periodicFPOp`:57 | PASS: -Delta(ν m) + Dc(b m) | PASS: real density and coefficient grids | PASS: modular | PASS: coefficients are inside differences, as required | PASS: no selection |
| `periodicFPMatrix`:61 | PASS: sum of three indicators with column-j coefficients | PASS: square real matrix | PASS: equalities are in ZMod N | PASS: its action equals F, even for coincident neighbors | PASS: equality decisions do not choose mathematics |
| `periodicGridNode`:68 | PASS: xMin + h * i.val | PASS: real coordinate of canonical index | PASS: unique least nonnegative representative when N > 0 | PASS: the specified cut coordinate, not an intrinsic affine torus coordinate | PASS: fixed canonical section, no arbitrary representative |
| `periodicMass`:72 | PASS: h sum m | PASS: finite real sum, N > 0 | PASS: index enumeration independent | PASS: quadrature mass, with physical interpretation for h > 0 | PASS: no choice |
| `periodicFirstMoment`:76 | PASS: h sum x m | PASS: finite real sum | PASS: fixed coordinate section explicitly used | PASS: unnormalized first moment about the stated origin | PASS: depends openly on xMin and the cut |
| `periodicSecondMoment`:80 | PASS: h sum x² m | PASS: finite real sum | PASS: fixed coordinate section explicitly used | PASS: raw second moment, not centered variance | PASS: depends openly on xMin and the cut |
| `IsPeriodicFPMidpointStep`:85 | PASS: midpoint equality AND full step equation | PASS: parameterized Prop | PASS: equations at all modular nodes | PASS: exactly both equations, not merely a necessary conservation law | PASS: no chosen solution or inverse; dt=0 convention disclosed |
| `periodicMass2D`:90 | PASS: h² double sum | PASS: square finite grid | PASS: finite enumeration independent | PASS: square-mesh quadrature mass | PASS: no choice |
| `IsPeriodicStrangStep2D`:98 | PASS: x half-step, y full-step, x half-step | PASS: seven density grids and six coefficient grids, parameterized Prop | PASS: row/column slicing on the product grid | PASS: exact stated composition with separate frozen coefficients | PASS: no choice of intermediate solution hidden in the predicate |

### Independent derivation and edge cases

Expanding F at i gives coefficients 2ν_i/h² at i,
-ν_(i+1)/h² + b_(i+1)/(2h) at i+1 and
-ν_(i-1)/h² - b_(i-1)/(2h) at i-1. The matrix ADDS the
three indicator terms, rather than selecting mutually exclusive branches. For N=1
the diagonal contributions cancel and the whole operator is zero. For N=2 the
two neighbors coincide, so the drift cancels and their diffusion coefficients add.
These are genuine small grids, not empty domains.

Finite index shifts give sum U Dc v = -sum (Dc U) v and
sum U Delta v = sum (Delta U) v. Substituting v=νm or bm proves
the claimed adjoint relation with exactly these signs. Testing by U=1 gives
zero column sums. The scalar max is at least its second argument, so stabilization
satisfies Péclet. These computations establish the mathematical characterization
independently of the production proofs, as required for a project construction.

The pointwise definitions do not carry `NeZero N`; they also have total Lean
values at N=0 (`ZMod 0` is the integers). In particular `ZMod.val` there is
`Int.natAbs`, not a representative in [0,N). No assertion about such an N=0
periodic grid is made in either note: their standing domain is N >= 1. Finite
sums and all grid theorems require `NeZero N`. In the stated domain, `i.val`
is unique, and x is a function on the residue classes, but the affine formula
on integer lifts is not periodic across the chosen cut. Changing the cut/origin
can change moments; the notes explicitly fix them rather than claiming invariance.

For h=0 all stencil divisions return zero, as do both masses and moments.
For dt=0 the predicate requires only the midpoint equation and F(mHalf)=0;
it is NOT an identity step. The note explicitly gives the valid N=3, h=1,
ν=b=0, m0=0, mHalf=1, m1=2 example, whose masses are 0 and 6.
For h=0 and dt != 0, by contrast, the step equation forces m1=m0.
These totalized values are disclosed in the Statement, not passed off as physical
differences. There is no `Classical.choose`, no default solution and no inverse
in any audited definition. The use of noncomputable real arithmetic introduces
no mathematical choice dependence.

The two conjuncts of a step neither assume mass preservation nor positivity.
Likewise the six equations of the Strang predicate do not encode its advertised
conclusions. Taking constant coefficients and equal constant nonnegative grids
satisfies all the step relations; the nonstationary five-node example below
also gives a substantive witness. No field smuggles a theorem into a hypothesis.

The note's CFL statement is a sufficient uniform guarantee, not a sharp necessary
condition for every individual solution: constant solutions remain positive for
arbitrarily large dt. Its example does correctly show that Péclet alone gives no
uniform endpoint guarantee. Read “only under ... as well” in Behaviour with the
precise sufficient statement in the theorem note, not as an iff characterization.
The theorem docstring's “no condition on Δt” likewise means no additional upper
bound, after its explicit Δt > 0 hypothesis. These wording cautions do not change
the formal claims being approved.

## Mechanical checks, readability and known traps

`mfg.py coherence` completed with `1614 notes, 0 problems`. Its only statement-related
warning was `Periodic-Fokker-Planck-Midpoint-Scheme is proved, but task
SCHEMES-PERIODIC-FP-MIDPOINT is claimed`. That is workflow metadata, not a mathematical
assumption, and is left unchanged. It also reported 374 upstream declarations
without notes project-wide, without attributing a failure to these notes.
It printed no argument-free Prop-definition warning. Direct inspection confirms
that both step predicates depend on their grid/coefficient/density arguments;
the closed witness propositions are proved theorems, never assumed definitions.

There are no integrals, derivatives, Sobolev supports, dual-space identifications,
compactness claims, infinite-dimensional target spaces or weak subsequence
arguments here. Thus none of the four listed functional-analytic traps is used.
Finite real sums require neither integrability nor a convergence hypothesis.
The relevant traps are totalized division, modular neighbor coincidences,
column versus row sums, and the nonperiodic coordinate cut; each is addressed
explicitly above. Hypotheses translate directly into numerical analysis language.
No mesh normalization h=1/N, smoothness, unit mass or hidden strict positivity is
assumed. This is a finite-grid scheme and its algebraic properties, not a claim
of consistency order, convergence to a PDE, or existence of a nonlinear MFG solution.

No other auditor's comparison or seeded-test fixture was read. No audit record,
source, note, challenge or proof was edited, and no git write was run. The check
is a statement audit with exact-arithmetic verification, not a new Lean build or
kernel replay. `mfg.py audit-form` is the final read-only comparison-form check.

## Direct checks of the examples and weak-target assessment

Exact rational computation confirms the positive five-node midpoint
(1,2,4,2,1)/10 yields m0=(7,15,36,15,7)/80 and
m1=(9,17,28,17,9)/80 for h=1, dt=1/4, ν=1,b=0. Both have mass one,
strict positivity and distinct endpoints. Thus the definitions permit a genuine
nonstationary diffusion step. Constant data also give valid Strang steps.

The note's N=3 no-CFL example was independently checked: with h=1,
dt=10, ν=1,b=0, m0=(1,0,0), mHalf=(3/8,5/16,5/16),
m1=(-1/4,5/8,5/8), both step equations hold exactly. The midpoint
is positive and the endpoint is not. Its dt=0 mass-jump example also follows
directly from the zero operator. These are warnings about omitted hypotheses,
not counterexamples to the precise statements.

The definition note makes no convergence or universal existence claim. Its
matrix is the full operator matrix, its midpoint predicate specifies both
required equations, and its splitting predicate specifies all three substeps.
These are substantive specifications, not weakened placeholders for the requested
scheme. All thirteen requested definitions were inspected.
