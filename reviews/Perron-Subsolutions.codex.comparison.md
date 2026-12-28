# Fidelity comparison: Perron-Subsolutions

Auditor: codex (OpenAI). Date: 2026-12-04.

## Source premises reconstructed before reading the Lean

Source read: the main checkout's `literature/books/Tran2021/chapter1-HJ.tex`
(the worktree has no literature directory), Theorem 1.34, label
`Perron method for Cauchy problem`, lines 1662–1784; viscosity conventions at
lines 307–345 and 470–487. Only citation-search excerpts of the notes were
seen before this reconstruction; neither Lean nor challenge was opened.

Fix a finite spatial dimension n and work over real Euclidean space. The
Hamiltonian H(x,p) is autonomous in time, bounded and uniformly continuous
on R^n times each momentum ball B(0,R), for every R>0, and uniformly coercive:
inf_x H(x,p) tends to positive infinity as |p| tends to infinity. The datum
u0 is C1 with finite C1 norm (both value and gradient bounded). Choose a
single constant C0>0 bounding |H(x,Du0(x))| for every x. Define the lower and
upper barriers phi1(x,t)=u0(x)-C0*t and phi2(x,t)=u0(x)+C0*t; they are classical
sub- and supersolutions respectively.

The family consists of all continuous functions on R^n times (0,infinity)
that are viscosity subsolutions and lie between these two barriers at every
positive-time point. Tests are arbitrary C1 functions touching from above
at an interior point, with phi_t+H(x,Dphi)<=0; supersolutions use touching
from below and the reversed inequality. Normalization at the touching point
is dispensable by addition of a constant; strict extrema can be replaced by
local extrema. The source's general Cauchy definition includes the initial
inequality and bounded uniform continuity on finite time strips; the Perron
display itself explicitly uses continuity on the open cylinder. The barrier
squeeze supplies the continuous initial extension equal to u0.

For every (x,t) in R^n times [0,infinity), Theorem 1.34 defines the pointwise
supremum over that family and asserts a viscosity solution of the Cauchy
problem, including u(x,0)=u0(x). There is a literal endpoint ambiguity in
this display: the competing functions are declared on positive times only.
The natural reading uses their barrier-forced extensions at zero, not
arbitrary independently assigned values there. The proof at line 1727
explicitly assumes continuity of the envelope for simplicity, although the
printed theorem does not. The following remark discusses semicontinuous
envelopes and an additional comparison assumption that gives continuity.
Thus the continuous-envelope proof and the full printed theorem must be
distinguished. No uniqueness is claimed by Theorem 1.34 alone. C0 depends
on H and u0; the envelope is determined by the entire family and these data,
not by a chosen member or a test function.

## Source identity and conventions

The source chapter's SHA-256 is
`f499d1731e07b5688a8122c1a5d06cf943fba5fa8f8e4ca8b122627e828c84fb`, matching
`paper_registry/inventory/Tran2021-sources.sha256`. The bibliography contains
`tranHamiltonJacobiEquationsTheory2021`; the notes cite the correct source
label and lines, although their machine-readable `sources` arrays are empty.
The registry identifies this as the author's LaTeX, not the publisher's
edition. No claim about publisher pagination is needed here.

The misprint list has no row for Theorem 1.34. Its row 1 does correct the
viscosity definition's printed Du to the derivative of the touching test;
the derivation immediately preceding that definition confirms this reading.
The Lean uses the test derivative correctly. Row 26 concerns a different
theorem's proof and does not change the barriers here.

Throughout, E denotes `EuclideanSpace ℝ (Fin d)` and Ω denotes
`Set.Ioi 0 ×ˢ Set.univ`. Covectors are the continuous linear dual of E,
identified isometrically with vectors by the Euclidean inner product. The
change from (x,t) to (t,x) changes no quantifier or differential operator.
There is no project-defined structure or bundle in these statement closures:
the project predicates are unfolded below. Mathlib's continuous linear maps
supply linearity and continuity, not additional assumptions on the data.

## Binder and hypothesis table

Rows include the binders and conjuncts exposed by unfolding the family and
its viscosity predicate. Specialized arguments are listed explicitly so that
no hypothesis can hide behind that predicate.

| Binder or hypothesis | Classification | Mathematical role and justification |
|---|---|---|
| `d : ℕ` | standing | Finite Euclidean spatial dimension; d=0 is harmless, reducing the tests to one time variable. |
| `H : E → (E →L[ℝ] ℝ) → ℝ` | source | Autonomous Hamiltonian, with momentum represented by a covector. |
| `u₀ : E → ℝ` | source | Initial profile used in the two barriers. |
| `C₀ : ℝ`, without positivity or a bound hypothesis in this definition | ruled (plan.md, section 14) | Readable extension of the family formula to arbitrary real barrier parameters; direct characterization proof below. |
| Candidate `v : ℝ × E → ℝ` in the set comprehension | typing | Total-function representation of an open-cylinder candidate; only its restriction is relevant. |
| `ContinuousOn v Ω` | source | The explicit C(open cylinder) condition in the Perron display. |
| Bound point `z : ℝ × E` | source | Every space-time point where barriers are imposed. |
| `z ∈ Ω` (positive time; spatial membership in univ) | source | Exactly t>0, with all x allowed; univ is just set syntax. |
| `u₀ z.2 - C₀*z.1 ≤ v z` | source | Lower barrier. |
| `v z ≤ u₀ z.2 + C₀*z.1` | source | Upper barrier. |
| `IsViscositySubsolution (Ioi 0) (fun _ x p => H x p) v` | source | The subsolution condition, expanded in the following rows. |
| Predicate dimension argument `d` | typing | Same spatial dimension, not a second independent choice. |
| Predicate time-set argument `I := Ioi 0` | source | The open positive-time domain. |
| Predicate Hamiltonian argument `(t,x,p) ↦ H x p` | typing | Ignores t to encode the autonomous source equation; x and p range freely. |
| Predicate function argument `u := v` | typing | The candidate itself, not a further hypothesis. |
| Every test `φ : ℝ × E → ℝ` | source | All touching tests; global versus local presentation is equivalent by cutoff. |
| Test hypothesis `ContDiff ℝ 1 φ` | source | C1 regularity; global extension is justified below. |
| Test time `t₀ : ℝ` | source | Every testing time. |
| `t₀ ∈ Ioi 0` | source | Tests only at positive times. |
| Test position `x₀ : E` | source | Every spatial point. |
| `IsLocalMaxOn (fun p => v p - φ p) Ω (t₀,x₀)` | ruled (docs/SPEC_CHANGES.md, 3 December 2026) | Relative extrema; equivalent to ambient extrema here since Ω is open. |
| Test inequality `Dφ(t₀,x₀)(1,0) + H x₀ (Dφ(t₀,x₀) ∘ inr) ≤ 0` | source | Correct time derivative, spatial derivative, and subsolution sign. |

## Source against note; note against Lean

The three clauses in the Statement match the three conjuncts in
`lean/PDEBase/Spec/HamiltonJacobi/Perron.lean:34` exactly. Continuity is a
separate, indispensable conjunct: the viscosity predicate alone does not
include continuity or semicontinuity. There is no initial-value test hidden
in that predicate. The note's Behaviour and Fidelity sections explicitly
restrict the interpretation to positive times and disclose arbitrary values
at nonpositive times. This is the open-cylinder family appearing in the
source display, not a definition of a full initial-value solution.

The source's coercivity and bounded C1 assumptions ensure this family is
usable for Perron's theorem; they are not needed to define the set. The note
correctly allows arbitrary data and describes possible emptiness. The
section 14 generalization is justified directly: for any data the displayed
three predicates define a set of real functions; for source-admissible data,
restriction to Ω gives precisely the source's continuous, barrier-confined
interior subsolutions. Every such source function extends as a function to
the ambient product, for example by setting it to zero outside Ω. Conversely,
every member restricts to such a source function. Neither direction needs
coercivity, regularity of H, or positivity of C₀. Those assumptions only matter
for nonemptiness and subsequent conclusions. This parameterization serves
the identified Perron construction, rather than introducing abstract spaces.

The source's C1 domain tests can be multiplied by a smooth cutoff supported
in a small ball compactly contained in Ω and equal to one near the testing
point, then extended by zero. The resulting global C1 test has the same germ
and derivative. This proves the global/domain test equivalence here even
without continuity of H; merely citing a smooth-test theorem that assumes
continuous H would not suffice for this definition's arbitrary H. Shifting
the test normalizes its value; adding a small positive quadratic to an
upper test makes a local contact strict without changing its first derivative.
Thus neither normalization nor strictness restricts the predicate.

## Separate definition verdicts

- Body: PASS. Exactly continuity, both barrier inequalities, and the correctly
  signed viscosity subsolution test on Ω.
- Carrier/type: PASS. A set of actual total real-valued functions, explicitly
  representing open-cylinder functions. The carrier is not a quotient and is
  not being presented as functions with fixed values at time zero.
- Independence of representatives: PASS. If v and w agree on Ω, their
  ContinuousOn predicates, barrier inequalities, and relative touching tests
  agree. Membership is therefore invariant under every change outside Ω.
  Restriction is surjective onto the source family but need not be injective.
- Characterization: PASS for the disclosed interior family. The restriction
  argument above proves both directions, not just consistency with examples.
  Under the source's regular data the barriers force the unique continuous
  initial extension u₀; the chosen total representative need not use it.
- Arbitrary choices/junk values: PASS. Membership uses no supremum, integral,
  division, or Classical.choose. Test derivatives are genuine by C1
  regularity. Unconstrained outside values do not affect membership.

## Vacuity, endpoints, readability, and known traps

For H=0, u₀=0, C₀=0, the zero function belongs: a touching test at an interior
point has zero time derivative when restricted to the time line, so the
subsolution inequality holds. In fact every function vanishing on Ω belongs.
For C₀<0 the two bounds are inconsistent at t=1 and x=0, in every dimension,
so the family is empty, exactly as documented. For C₀=0 the bounds force the
profile on Ω; this endpoint is included. Nonemptiness is not falsely inferred
from subsolution status without continuity. The discontinuous-profile
example in Behaviour is correct: fixing x at any contact makes the time
derivative of the test zero, while continuity of the profile still fails.

All conditions have ordinary PDE meanings. No weak compactness, L1
subsequence extraction, L-infinity dual representation, quotient measure
representative, or compact-support assertion occurs. The covector space is
finite dimensional, with all required structure supplied. This is a
definition of the entire specified family, not a weak theorem substituted
for an existence result. Values at t=0 are deliberately outside its scope;
using them to assert a Cauchy initial equality would be invalid.

Verdict: PASS

The definition faithfully characterizes the explicitly disclosed interior
Perron family, with transparent total-function representation and parameter
extension. It does not characterize arbitrary total representatives as
solutions of the closed-time Cauchy problem.

## Mechanical warnings and validation scope

`python3 tools/mfg.py coherence` was attempted without `--write`. It stopped
before producing warnings because the sandbox denies opening the shared
`~/WorkLocal/lean4mfg/memory.lock` for writing. No lock was bypassed
and no full export was loaded. Instead, I streamed only these two requested
declarations from the existing production and challenge JSON-line exports,
and ran the actual `coherence.disguised_theorems` function on those records.
Both runs returned an empty warning list. The displayed local closures
contain only the family, supremum, parameterized viscosity predicates, and
an internal theorem as applicable: no argument-free Prop definition or
project-defined hypothesis bundle. Direct source inspection agrees. This
is a targeted statement-warning check, not a claim that full project
coherence passed. No build, audit recording, or Git write was performed;
no other system's comparison was read.

The worktree's CLI predates `audit-form` and rejects that subcommand. The
finished comparison is therefore also checked with the main checkout's
current, read-only `tools/mfg.py audit-form`, using this file's absolute path;
that command reads only the supplied comparison files and writes nothing.
