# Fidelity comparison: Periodic-Grid-Difference-Operators

## Premises and quantifiers, recorded before opening the Lean

This is a project definition, not a transcription of a printed source. The note's
`sources` list is empty and its Fidelity section expressly says that no printed
source states these definitions in this form. Consequently there are no cited
passages in `literature/` from which to reconstruct independent source premises.
The project-definition exception in `plan.md`, section 7, applies; the mathematical
reconstruction below must be justified directly, not attributed to a book or paper.
The note's provenance and prose were read to establish this absence of a source;
no Lean implementation or challenge has been opened at this stage.

The intended mathematical setting is the unit circle sampled on a uniform grid:
fix an integer N >= 1, set h = 1/N, and identify indices modulo N. For every pair
of arbitrary real grid functions y and z, and every index i, the forward quotient
is (y(i+1)-y(i))/h and the backward quotient is (y(i)-y(i-1))/h. The discrete
inner product is h times the sum of y(i)z(i) over all N indices. There are no
regularity, zero-mean, normalization, or sign hypotheses on the grid functions.

The candidate gap is the number 4 N^2 sin^2(pi/N), depending on N alone. Its
interpretation as the smallest positive eigenvalue of minus the backward-forward
composition requires N >= 2. At N = 1 the operator is zero and there is no positive
eigenvalue; the displayed number is zero. N = 0 is not a finite periodic grid with
positive mesh. Any total extension of individual formulas there must be stated
as an out-of-regime convention, not used as a mathematical finite-grid case.

The direct checks required after reading Lean are: cyclic indexing and orientation;
normalization by 1/h and h; representative independence; positive definiteness
of the inner product for N >= 1; the Fourier eigenvalue calculation for N >= 2;
and explicit separation of the N = 0 and N = 1 conventions from that spectral claim.

## Verdict and scope

Verdict: PASS

All four bodies implement the stated project definitions. The note explicitly
discloses their total extensions outside the finite-grid regime and the absence
of spectral meaning at N = 1. The spectral interpretation for N >= 2 is justified
below independently of the project's proofs. This is an audit of definitions,
not certification that any companion theorem or challenge has been proved.
There is no challenge assigned to this note. No other system's comparison was read.

## Binder and hypothesis table

There is no printed source, so no row is classified as `source` or as a source's
`standing` assumption. The project-definition ruling is `plan.md`, section 7,
"Restricted statements and project lemmas". The specific grid, mesh, formulas,
and nonzero requirement are recorded in `docs/SPEC_CHANGES.md:1299`, the entry
dated 16 December 2026. That entry records the specification, not an approval;
the independent justification for approval is this comparison's proof sketch.
The table enumerates every explicit and instance binder of all four declarations.

| Binder or hypothesis | Classification |
| --- | --- |
| `periodicForwardDiff`: `N : ℕ`, the number of grid points in the intended positive regime, with a disclosed total extension at zero | ruled (docs/SPEC_CHANGES.md:1299; plan.md section 7, project definitions) |
| `periodicForwardDiff`: `y : ZMod N → ℝ`, any real grid function | ruled (docs/SPEC_CHANGES.md:1299; plan.md section 7, project definitions) |
| `periodicForwardDiff`: `i : ZMod N`, any evaluation index | typing |
| `periodicBackwardDiff`: `N : ℕ`, with the same positive regime and zero extension | ruled (docs/SPEC_CHANGES.md:1299; plan.md section 7, project definitions) |
| `periodicBackwardDiff`: `y : ZMod N → ℝ`, any real grid function | ruled (docs/SPEC_CHANGES.md:1299; plan.md section 7, project definitions) |
| `periodicBackwardDiff`: `i : ZMod N`, any evaluation index | typing |
| `periodicGridInner`: `N : ℕ`, the number of grid points | ruled (docs/SPEC_CHANGES.md:1299; plan.md section 7, project definitions) |
| `periodicGridInner`: `[NeZero N]`, equivalent to N >= 1 for natural N | ruled (docs/SPEC_CHANGES.md:1299, explicitly records `NeZero N` and the intended regime) |
| `periodicGridInner`: `y : ZMod N → ℝ`, arbitrary first argument | ruled (docs/SPEC_CHANGES.md:1299; plan.md section 7, project definitions) |
| `periodicGridInner`: `z : ZMod N → ℝ`, arbitrary second argument | ruled (docs/SPEC_CHANGES.md:1299; plan.md section 7, project definitions) |
| `periodicGridGap`: `N : ℕ`, with the disclosed zero and one-point conventions | ruled (docs/SPEC_CHANGES.md:1299; plan.md section 7, project definitions) |
| Inner-product body: the bound summation variable `i : ZMod N` | typing |
| Upstream `NeZero` field `out : N ≠ 0`, the proof carried by the already listed instance | typing |
| Prose convention `h = 1/N`; h is not an independent Lean parameter | ruled (docs/SPEC_CHANGES.md:1299) |
| Prose restriction N >= 2 for the positive-eigenvalue interpretation; not an extra binder of the gap definition | ruled (plan.md section 7, project definitions; verified by the Fourier calculation below) |

There is no project-defined structure or bundle in these signatures or their
local definition closures. `ZMod`, `ℝ`, `NeZero` and the finite-sum machinery are
upstream types and instances. The derived finite enumeration and decidable
equality introduce no additional mathematical assumption or selected ordering.
In particular, neither a mean-zero condition nor a hidden spectral theorem is
assumed by any of these definitions.

## Source against note, and note against Lean

The empty citation list and explicit project-definition disclosure agree. There
is no literature citation to verify, and no claim to have reproduced a source's
more general mesh or multidimensional grid. The fixed unit-period mesh serves
the identified uses in summation by parts and the discrete Poincaré inequality.
The note carries the required `project-lemma` tag.

The complete implementation was inspected in
`lean/NumericsBase/Spec/Schemes/PeriodicGridDifference.lean:34` (forward),
line 38 (backward), line 42 (inner product), and line 46 (gap). The current
export also gives exactly the four signatures inspected in that file.
The forward sign is y(i+1)-y(i), the backward sign is y(i)-y(i-1), and both
are multiplied by N, not divided by N. The inner product has weight 1/N,
not N or 1/N squared. The gap squares both N and the sine and has factor 4.
Natural numbers are cast to real numbers before division and multiplication.
There is no integer division, shifted exponent, free mesh parameter, or missing
function argument.

The Statement's intended regime and its explicit totalization paragraph at
`vault/NumericsBase/Schemes/Periodic-Grid-Difference-Operators.md:19` reconcile
the unrestricted N binders of the differences and gap with the finite-grid
mathematics. The Fidelity paragraph at line 27 explicitly excludes N = 1 from
the positive-eigenvalue claim. Thus the short name "spectral gap" is not being
used to assert that a positive eigenvalue exists on the one-point grid.

## Separate definition verdicts

**Forward difference.** Body: PASS, the forward quotient with h = 1/N is exactly
N(y(i+1)-y(i)). Carrier/type: PASS, real functions on the cyclic grid, evaluated
at an arbitrary cyclic index. Representative independence: PASS, addition is
in `ZMod N`; evaluation never selects an integer representative. Characterization:
PASS, this is the actual forward difference at every index, including the wrap
from N-1 to 0. Arbitrary choice: PASS, the body is explicit and contains no
choice of witness or fallback branch; at N = 0 its prefactor makes it zero,
which the note places outside the finite-grid interpretation.

**Backward difference.** Body: PASS, N(y(i)-y(i-1)) is the backward quotient.
Carrier/type: PASS, with the same real cyclic-function space. Representative
independence: PASS, subtraction is cyclic, including at index 0.
Characterization: PASS, its orientation is the one required for the usual
backward-forward second difference. Arbitrary choice: PASS, explicit arithmetic
with the same disclosed zero prefactor at N = 0; no chosen representative or witness.

**Discrete inner product.** Body: PASS, it is precisely the weighted dot product
(1/N) sum y(i)z(i). Carrier/type: PASS, `[NeZero N]` gives a finite nonempty
N-point grid and a strictly positive real weight. Representative independence:
PASS, a sum over the entire finite cyclic type is invariant under enumeration
and cyclic reindexing. Characterization: PASS, it is a real inner product,
not just an arbitrary bilinear expression; positive definiteness is checked
below. Arbitrary choice: PASS, the finite sum is canonical and independent of
the proof supplied for `NeZero N`. No zero-denominator fallback is reachable
with a valid instance.

**Gap.** Body: PASS, exactly 4 N^2 sin^2(pi/N). Carrier/type: PASS, a real-valued
function of the natural grid size; positivity is a property in the N >= 2 regime,
not a claimed property of every output. Representative independence: PASS,
there is no grid representative or eigenvector parameter. Characterization:
PASS in the expressly stated N >= 2 regime, by the spectrum calculation below;
the note correctly assigns no spectral interpretation at N = 0 or N = 1.
Arbitrary choice: PASS, no eigenvalue or eigenvector is selected by choice.
The value at N = 0 uses Lean's total division convention openly, and N = 1 gives
zero because sin(pi) = 0. These values are not evidence for a positive gap there.

## Independent mathematical checks

For N >= 1, N is positive as a real number, so 1/h = N. Expanding the composition
gives

    (D_- D_+ y)(i) = N^2 (y(i+1) - 2 y(i) + y(i-1)).

This is the three-point second difference with mesh h = 1/N, including for
N = 2 where the two neighbors coincide and both contributions remain.
It also matches the variable-mesh formula in
`lean/NumericsBase/Spec/Schemes/PeriodicFokkerPlanck.lean:41` after that substitution.

The weighted dot product is symmetric and bilinear by finite-sum algebra.
Its quadratic value is (1/N) sum y(i)^2. Each term is nonnegative, and if y is
nonzero some term is strictly positive; the positive prefactor preserves that
strict inequality. Thus it is positive definite for every N >= 1. For the
constant function 1 its squared norm is (1/N)N = 1, confirming the unit-circle
normalization. No completeness or integrability assumption is involved.

For N >= 2, complexify the real grid space and put
v_k(j) = exp(2 pi i k j/N), for k = 0,...,N-1. These functions are well defined
on residue classes, since changing j by N multiplies the value by exp(2 pi i k)=1.
Writing a = exp(2 pi i k/N), the two difference multipliers are N(a-1) and
N(1-a^(-1)). Therefore minus their product is

    N^2 (2 - a - a^(-1)) = 4 N^2 sin^2(pi k/N).

The N characters form a basis: the sum of any nontrivial character is zero by
the finite geometric-series identity, yielding pairwise orthogonality, and
each has squared unweighted norm N. Hence these are all eigenvalues. Only k=0
gives zero. For 1 <= k <= N-1, put r=min(k,N-k). Then 1 <= r <= N/2 and
sin(pi k/N)=sin(pi r/N) >= sin(pi/N)>0, by monotonicity on [0,pi/2]. Equality
holds at k=1 and k=N-1. Consequently the displayed gap is the smallest positive
eigenvalue. This also holds for the real operator: real and imaginary parts
of v_1 are real eigenvectors, and its cosine part is nonzero at j=0. No complex
scalar assumption has silently been imposed on the real grid functions.

At N=2 the matrix of -D_-D_+ is [[8,-8],[-8,8]], with eigenvalues 0 and 16;
the gap formula gives 16. At N=1 both shifts are the identity, both differences
vanish, the inner product is the product of the single pair of values, and
the gap formula gives zero. These boundary checks agree with the note.

## Vacuity, junk values, readability, weak targets, and warnings

The finite-grid setting is inhabited: N=2 with any real-valued two-point data
satisfies it. Constant functions test the kernel without making the definitions
vacuous; for example y(0)=1 and y(1)=-1 has squared norm 1 and squared forward
difference norm 16. There are no implication hypotheses hiding an inconsistency.
For N=0, upstream `ZMod 0` is the integers, not an empty finite grid. This was
checked in `mathlib/Mathlib/Data/ZMod/Defs.lean:139`, with the nonzero-dependent
finite instance at line 155. The inner product excludes that case. The other
three functions have explicitly disclosed, out-of-regime zero values. There
are no integrals, derivatives using a zero fallback, `Classical.choose` witnesses,
or assumed argument-free propositions in the definition bodies.

All hypotheses have ordinary mathematical meanings, and the setting is the
explicit periodic real grid called for by `plan.md`, section 14. These are
definitions serving named later theorems, not weak theorem targets masquerading
as the full Poincaré inequality. The only constant discussed here, the gap,
depends on N alone; no theorem witness or additional dependence on y or z is
asserted. The compact-support, scalar-duality, vector-target completeness, and
weak-L1-compactness traps are inapplicable to these finite real sums and explicit
cyclic differences.

The export was current. The read-only implementation of `mfg.py coherence` was
run against this checkout and reported 1640 notes and 0 problems. It emitted
no warning for this note. Its two task-status warnings concern
`Periodic-C1-Poincare-Sharp` and `Periodic-Grid-Discrete-Poincare`, not these
definitions; its aggregate notice lists 378 upstream declarations without notes.
The exported local closures of the four audited definitions contain only the
definitions themselves and, for the gap, a generated theorem. There is no
argument-free `Prop` definition warning to resolve. No rebuild or new kernel
check was run, and no audit record was written.

## Form check

`mfg.py audit-form` passed: "the form is right (PASS)." Only this comparison file
is changed; no source, note, specification, challenge, or review record is edited.
