# Independent fidelity comparison (codex)

## Source reconstruction, written before reading the note or Lean

Source: `literature/books/foundations/EvansGariepy2015.pdf`, revised 2015 edition,
citekey `evansgariepy2015`. Printed page numbers below are PDF page numbers minus 16.
Read the source first, including Definitions 2.1 (pp. 81–82), 3.4 and 3.6
(pp. 111, 114), and the standing dimension inequalities in §§3.3–3.4.
The spaces are Euclidean with their Euclidean norms. Lebesgue measurability
includes completion. Hausdorff measure is normalized by
alpha(s) = pi^(s/2)/Gamma(s/2+1), using alpha(s)(diameter/2)^s in covers;
H^0 counts points. Jf is defined almost everywhere using the derivative;
Rademacher supplies differentiability for Lipschitz maps. For n <= m,
Jf = sqrt(det(Df* Df)); for n >= m, Jf = sqrt(det(Df Df*)).
No injectivity, noncriticality, bounded domain or finite measure is implicit
in the area/coarea formula itself. All quantifiers below are universal unless
explicitly existential. These are source premises, not hypotheses inferred
from the formalization.

Theorem 3.8, p. 119: for dimensions n <= m, every globally Lipschitz
f : R^n -> R^m and every Lebesgue-measurable A subset R^n,
integral_A Jf = integral_{R^m} H^0(A intersect f^{-1}{y}) dH^n(y).
Both integrals are nonnegative extended integrals. Lemma 3.2, p. 115,
provides measurability of the image and multiplicity, with bound
Lip(f)^n L^n(A). There are no extra witnesses or free constants.

## Verdict and comparisons

Verdict: PASS

The source, the note's Statement, and the production theorem agree: this is
Theorem 3.8 for arbitrary Lebesgue-measurable sets and globally Lipschitz
maps, including multiplicity. Neither injectivity nor positive Jacobian is
assumed. The source's preliminary reductions to finite measure and points
of differentiability have not become premises of the theorem.

Compared `lean/AnalysisBase/GeometricMeasure/AreaFormulaMultiplicity.lean:219`
with `Challenges/AnalysisBase/GeometricMeasure/AreaFormulaMultiplicity.lean:29`
and `vault/AnalysisBase/GeometricMeasure/Area-Formula-Multiplicity.md`.
The current exported elaborated statement digests agree; the stored challenge
check passes this target. I did not rebuild or record an audit.

## Binder table

The last two rows also account for bound integration variables; there are
no project-defined bundles or additional implicit section hypotheses.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `n : ℕ` | ruled (plan.md, section 14) | Source domain dimension, with the harmless zero-dimensional extension proved below. |
| `m : ℕ` | ruled (plan.md, section 14) | Source target dimension, including zero as below. |
| `hnm : n ≤ m` | source | Theorem 3.8 and the standing assumption on p. 114. |
| `f : ℝⁿ → ℝᵐ` | source | The universally quantified map. |
| `K : ℝ≥0` | standing | A finite nonnegative Lipschitz constant; naming any witness does not restrict Lipschitz maps. |
| `hf : LipschitzWith K f` | source | Global Lipschitz continuity. |
| `A : Set ℝⁿ` | source | Arbitrary set being measured. |
| `hA : NullMeasurableSet A volume` | source | Lebesgue measurability, including completion, not just Borel measurability. |
| Integration variable `x : ℝⁿ`, restricted to `A` | source | Source integration domain. |
| Integration variable `y : ℝᵐ` | source | Entire target, measured by Hⁿ, not by m-dimensional volume. |

The zero-dimensional extension stays in the explicit Euclidean setting of
section 14 and is useful for uniform dimension-indexed formulas. My proof:
R⁰ is a point of volume one, every map from it is differentiable, and the
zero-dimensional determinant is one. If A is that point the two sides are
one, and if A is empty both are zero. If m=0, n≤m forces this same case.

## Definitions and totalized values

Body: PASS. `normDet` is the nonnegative n-dimensional volume factor, not a
square determinant of a rectangular matrix. Its body uses an orthonormal
basis of the range when it has the domain's dimension, and zero otherwise;
`Mathlib/Analysis/InnerProductSpace/NormDet.lean:69`, `:82`, and `:294`
(in `.lake/packages/mathlib/`) identify it independently of that basis with
sqrt(det(L* L)). This matches Definitions 3.4 and 3.6 of the book.

Carrier/type: PASS. `EuclideanSpace ℝ (Fin n)` has the Euclidean norm, and
`μHE[0]` is on the domain while `μHE[n]` is on the target. The definition in
`.lake/packages/mathlib/Mathlib/Geometry/Euclidean/Volume/Measure.lean:69`
scales diameter Hausdorff measure to equal volume in its own dimension;
this is exactly alpha(n)/2^n times unnormalized diameter measure, by the
book's normalization and the identification on Rⁿ. It is not a replacement
by ambient m-dimensional volume. `μHE[0]` is counting measure.

Representative independence: PASS. A change of A on a Lebesgue null set N
changes multiplicity only on the Hⁿ-null image f(N), by the Lipschitz
Hausdorff estimate. Derivatives agree with the classical derivative a.e.
Characterization: PASS. The fiber measure counts all preimages in A, not
just whether the fiber is nonempty. Choice independence: PASS. Orthonormal
basis changes have absolute determinant one; the range-basis choice in
`normDet` does not change the value. No arbitrary project choice appears.

`fderiv` is zero at nondifferentiability points. Rademacher makes this a
null set and Lipschitz maps send it to an Hⁿ-null set. `ENNReal.ofReal`
does not discard a negative Jacobian: the norm-determinant is nonnegative.
Both integrals are extended nonnegative integrals, so infinite integrals
are allowed and cannot silently become Bochner zero. Measurability of the
multiplicity follows from Lemma 3.2, also proved by the library; it is not
an extra hypothesis. Hⁿ on Rᵐ need not be sigma-finite, which neither the
statement nor the argument requires.

## Non-vacuity, strength and dependencies

For f(x)=|x|, n=m=1, A=[-1,1], the left side is 2 and the right side is
the integral of multiplicity 2 on (0,1], hence 2. This tests the genuinely
noninjective case. For the inclusion R -> R² and A=[0,1], both sides are 1;
using ambient volume would give 0 and is not what Lean does. Constant maps
with n>0 have Jacobian zero and a fiber supported at one target point,
so both sides are genuinely zero. Empty sets and infinite-measure A are
included. No constants or existential witnesses occur in the conclusion;
K disappears, as in the source.

The full nonlinear formula is the target, not an injective or linear
substitute. The hypotheses have standard mathematical meanings. The four
known traps about compact support, L-infinity duality, vector-valued
completeness and L¹ weak compactness do not occur: all integrands here are
nonnegative scalars and no compactness or duality conclusion is made.
The source typo corrections in misprint-list rows 13–15 agree with the
read pages and do not alter Theorem 3.8.

## Mechanical warnings and scope of verification

Ran `mfg.py coherence` without its write option against the current export.
It printed no zero-argument-Prop or other disguised-theorem warnings for
this statement. The export's local statement closure contains only the
requested theorem itself (for a multi-target note, this is true of each
target); there is no project-defined structure whose fields could hide
an assumption. Standard Mathlib types and predicates were checked for
the relevant mathematical meanings above.

The whole-tree command exited 1 for a stale `docs/ledger.csv`, unrecognized
citation relations in the two decomposition notes audited in this batch,
and a malformed citation locus in `Distance-Function-Gradient-Norm-One`.
These are the complete printed coherence problems, not passing gate
results. The two relevant citation findings are explained in their own
comparisons; neither supplies a mathematical counterexample to the
statements. No ledger, note, source, Lean or audit record was changed.

The existing export was checked to be current before reading its digests
and stored challenge results. This establishes the versions being compared;
it does not claim a new kernel replay. The assessment above is an independent
source/statement audit. No other system's comparison or seeded-test fixture
was read. The requested comparison form is checked with `mfg.py audit-form`.
