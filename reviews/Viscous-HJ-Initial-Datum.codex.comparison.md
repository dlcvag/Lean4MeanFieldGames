# Fidelity comparison: Viscous-HJ-Initial-Datum

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter1-HJ.tex`, lines 229–271,
309–330, 655–675, and 1268–1310; bibliography key
`tranHamiltonJacobiEquationsTheory2021` identifies Tran's 2021 AMS book.
The source is available in the main checkout's literature directory.

The spatial domain is Euclidean R^n. The autonomous equation has a given
Hamiltonian H(p) and initial datum u0 in BUC intersect Lip. For every positive
viscosity epsilon the source assumes a unique smooth solution on nonnegative
time, with initial trace u0 and PDE ut + H(Du) = epsilon Delta u for t > 0.
There exists C > 0, independent of epsilon in (0,1), bounding |ut| + |Du|
at every spatial point and nonnegative time. The conclusion is existence of
a decreasing positive sequence tending to zero and a continuous locally uniform
limit which solves the first-order Cauchy problem in the viscosity sense.
The sequence and limit may depend on H, u0 and the approximating family.
Viscosity tests occur at interior times; the initial value is a separate condition.
BUC is explicitly bounded uniform continuity, and Lip means global Lipschitz.

The later Bernstein section permits H(x,p), assumes u0 is C^2 with finite C^2
norm, H is C^2, H and DpH are BUC on each momentum ball uniformly in x,
and a coercivity limit involving H^2/2 + DxH dot p. These assumptions imply
existence of sufficiently smooth viscous solutions with bounded gradient,
and the theorem gives a derivative bound independent of epsilon in (0,1).
Neither passage defines a globally bounded Hamiltonian bundle, an ambient
negative-time extension, or a named closed-strip solution bundle. Those would
need to be identified as project definitions or explicit restrictions, not as
verbatim source definitions.

## Source against note, then note against Lean

The source's bounded C² norm at `chapter1-HJ.tex:1283` is precisely the existence
of bounds for orders zero, one and two. The note names these bounds separately;
it does not replace a bounded derivative condition with only local regularity.
`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:71` has exactly ContDiff 2 and the three pointwise bounds.
In finite dimension the coordinate and operator-norm versions of a bounded C²
norm are equivalent; the separate numerical constants are not asserted equal to
a particular book norm. The second derivative is a continuous-linear-map-valued
first derivative of the first derivative, with the usual bilinear operator norm.

## Binder and field inventory

Constructor `.mk` arguments are exactly the parameters and individual fields listed below; there is no additional constructor premise. Quantifiers inside fields are included explicitly.

| Binder or hypothesis | Classification |
|---|---|
| n : natural number, implicit except in Eucl | standing |
| u0 : Eucl n → real | source |
| A0 : real bound for u0 | typing |
| A1 : real bound for Du0 | typing |
| A2 : real bound for D²u0 | typing |
| InitialDatum.contDiff: C² u0 | source |
| InitialDatum.bound0: every y, norm u0 y ≤ A0 | source |
| InitialDatum.bound1: every y, norm fderiv u0 y ≤ A1 | source |
| InitialDatum.bound2: every y, norm fderiv (fderiv u0) y ≤ A2 | source |

## Definition verdicts

- Body: PASS, all four defining conditions match.
- Carrier/type: PASS, real-valued functions on R^n with real upper bounds.
- Representatives: PASS, pointwise functions, no quotient or representative dependence.
- Characterization: PASS, existence of A0,A1,A2 is equivalent to finite C² norm; at fixed constants it states the advertised individual bounds.
- Arbitrary choice/junk: PASS. C² regularity protects both fderiv operations; there is no Classical.choose or fallback-dependent property.

The bounds must be nonnegative since the domain contains zero, even when n=0.
Negative prescribed bounds make that particular predicate false, not the overall
class vacuous. The zero function with all three bounds zero is a witness. For
n≥1, sin of the first coordinate gives the note's example. Bounded first derivative
implies Lipschitz continuity by integration along line segments, so this class also
supplies the BUC intersect Lip datum needed for the later limit theorem.
The quantified bounds are allowed to depend on the datum and not on viscosity.
The definition is readable and carries no disguised existence theorem.

Verdict: PASS
The note and structure both express bounded C² initial data with explicit bounds.

## Mechanical checks and scope

`mfg.py coherence` reported no argument-free Prop warning for these declarations. It reported stale book output for `book/PDEBase/HamiltonJacobi/Vanishing-Viscosity-Cauchy-Existence.tex` and `book/PDEBase/Parabolic/Viscous-HJ-Global-Solution.tex`, and a stale `docs/ledger.csv`. These are generation inconsistencies, not additional mathematical premises; none was changed. The 450 unnoted upstream declarations are a project-wide informational count. 

No other system's comparison was read. This is a source/statement audit, not a fresh kernel replay. The compact-support, L-infinity duality, arbitrary Banach target and L-one weak compactness traps do not occur: the setting is finite-dimensional Euclidean calculus, and compactness here uses equicontinuity, not an L-one bound. No integration or division is present in these definition bodies.

## Expanded internal quantifier inventory

These rows separate the evaluation binders and domain hypotheses already described in the field rows. Lambda-bound dummy variables in function expressions carry only the displayed domain types.

| Binder or hypothesis | Classification |
|---|---|
| InitialDatum.bound0: y : Eucl n, universal evaluation point | source |
| InitialDatum.bound1: y : Eucl n, universal evaluation point | source |
| InitialDatum.bound2: y : Eucl n, universal evaluation point | source |

Validation: `mfg.py audit-form` accepted the comparison form, including its verdict and binder tables.
