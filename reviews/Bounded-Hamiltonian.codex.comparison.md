# Fidelity comparison: Bounded-Hamiltonian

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

The source hypothesis at lines 1287–1293 and the static analogue at 1423–1429
are C² plus BUC of H and DpH on momentum balls. The note explicitly distinguishes
its stronger all-derivatives condition and cites the recorded C³ decision. I checked
that decision in `docs/TRAN2021_PLAN.md:498`. The title and Statement themselves
name the bounded derivatives condition. It does not purport to include coercivity.

`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:38`, :41 and :47 implement Eucl, uncurrying, and exactly the two numbered
conditions. The same C works for all x, p and j ≤ k at each R; it can depend on R,
k and H. The uniformity in x is essential and present. Negative R gives an empty
ball, R=0 gives p=0, and arbitrary positive radii make open/closed balls equivalent.
At order zero the multilinear-map norm agrees with the absolute value of H.

## Binder and field inventory

Constructor `.mk` arguments are exactly the parameters and individual fields listed below; there is no additional constructor premise. Quantifiers inside fields are included explicitly.

| Binder or hypothesis | Classification |
|---|---|
| n : natural number, implicit except in Eucl | standing |
| k : natural derivative order | typing |
| H : Eucl n → Eucl n → real | source |
| z : Eucl n × Eucl n in hamF | typing |
| contDiff: ContDiff real k (hamF H) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| bounded: for every R there exists C bounding all prescribed derivatives | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| R : real momentum radius | source |
| C : real, chosen after R | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| x : Eucl n, universally quantified | source |
| p : Eucl n, universally quantified | source |
| norm p ≤ R | source |
| j : natural derivative order | typing |
| j ≤ k | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |

## Definition verdicts

- Body: PASS. The two fields are exactly the note's definition.
- Carrier/type: PASS. Fin n with the Euclidean norm is R^n, not the coordinate sup norm; hamF preserves argument order.
- Representatives: PASS. There is no quotient representation.
- Characterization: PASS for the explicitly strengthened class, not for the book's weaker C² hypothesis. For k=3, the bound on DH gives Lipschitz continuity of H on each convex momentum cylinder, and the bound on D²H gives Lipschitz continuity of DH, hence of DpH. Thus the book's BUC requirements follow. For k=0 or 1 the note defines a class without claiming the full C² source assumptions.
- Arbitrary choice/junk: PASS. No chosen witness defines H. C and the fields are propositions. ContDiff supplies all derivatives at the bounded orders; there is no use of a zero derivative in place of an absent one.

Vacuity: H=0 works for every k and n with C=0. H(p)=norm p squared works at k=3; H(x,p)=norm x squared fails in positive dimension. The n=0 definition remains a meaningful singleton-space definition. Readability is good: the extra regularity is explicit rather than hidden in a bundle.

Verdict: PASS
The strengthened Hamiltonian class is faithfully described and its deviation from the source is explicitly ruled and justified.

## Mechanical checks and scope

`mfg.py coherence` reported no argument-free Prop warning for these declarations. It reported stale book output for `book/PDEBase/HamiltonJacobi/Vanishing-Viscosity-Cauchy-Existence.tex` and `book/PDEBase/Parabolic/Viscous-HJ-Global-Solution.tex`, and a stale `docs/ledger.csv`. These are generation inconsistencies, not additional mathematical premises; none was changed. The 450 unnoted upstream declarations are a project-wide informational count. 

No other system's comparison was read. This is a source/statement audit, not a fresh kernel replay. The compact-support, L-infinity duality, arbitrary Banach target and L-one weak compactness traps do not occur: the setting is finite-dimensional Euclidean calculus, and compactness here uses equicontinuity, not an L-one bound. No integration or division is present in these definition bodies.

Validation: `mfg.py audit-form` accepted the comparison form, including its verdict and binder tables.
