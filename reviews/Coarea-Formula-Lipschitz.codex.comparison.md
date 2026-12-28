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

Theorem 3.10, pp. 134–139: n >= m; every globally Lipschitz
f : R^n -> R^m and every Lebesgue-measurable A subset R^n satisfy
integral_A Jf = integral_{R^m} H^{n-m}(A intersect f^{-1}{y}) dy.
These are nonnegative extended integrals; no finiteness or full-rank
hypothesis occurs. Lemma 3.5 supplies slice measurability and a.e.
measurability of slices. No witnesses or arbitrary constants occur.

## Verdict and comparisons

Verdict: PASS

This is Theorem 3.10 with the source's hypotheses and its full nonlinear
conclusion. The source's finite-measure and differentiability reductions
have not been promoted to hypotheses. Neither surjectivity of Df nor a
strictly positive Jacobian is assumed. The note correctly distinguishes
the coarea Jacobian sqrt(det(Df Df*)) from the area norm-determinant of Df.

Compared `vault/AnalysisBase/GeometricMeasure/Coarea-Formula-Lipschitz.md`,
`lean/AnalysisBase/GeometricMeasure/Coarea.lean:138` and
`Challenges/AnalysisBase/GeometricMeasure/Coarea.lean:30`. The current
elaborated statement digests match; the stored target check passes. This
was read-only verification of the existing export, not a new build.

## Binder table

No project-defined structure, bundle or implicit section hypothesis is
used in the public statement.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `n : ℕ` | ruled (plan.md, section 14) | Source domain dimension with the zero endpoint justified below. |
| `m : ℕ` | ruled (plan.md, section 14) | Source target dimension with the zero endpoint justified below. |
| `hmn : m ≤ n` | source | Theorem 3.10 and the standing assumption of section 3.4. |
| `f : ℝⁿ → ℝᵐ` | source | The universally quantified map. |
| `K : ℝ≥0` | standing | A finite nonnegative Lipschitz bound. |
| `hf : LipschitzWith K f` | source | Global Lipschitz continuity. |
| `A : Set ℝⁿ` | source | The set on which Jf is integrated. |
| `hA : NullMeasurableSet A volume` | source | Completed Lebesgue measurability. |
| Integration variable `x : ℝⁿ`, restricted to A | source | Source integral. |
| Integration variable `y : ℝᵐ` | source | Target Lebesgue integral of slice measures. |

## Definitions and exact correspondence

Body: PASS. For L=Df, the adjoint is the Euclidean transpose, and L composed
with L* is an endomorphism of Rᵐ. Its determinant is nonnegative since it
is positive semidefinite. Its nonnegative square root is the book's
Jacobian by Theorem 3.6(ii), p. 111. `Real.sqrt` and `ENNReal.ofReal` do
not hide a negative determinant. Carrier/type: PASS; the determinant is
on the target, the slice measure is H^{n-m} on the domain, and the outer
measure is volume on the target. `hmn` prevents natural subtraction from
truncating a negative dimension.

Representative independence: PASS. Rademacher makes the undefined
classical derivative exceptional only on a Lebesgue null set; Lemma 3.5
also makes its intersection with almost every fiber H^{n-m}-null. Changes
to A on a null set therefore leave both sides unchanged. Characterization:
PASS. This is actual slice measure, not a proxy based on measurability or
rank alone. Choice independence: PASS. Determinants and adjoints are
intrinsic, and no `Classical.choose`-defined geometric object enters the
statement. `μHE` has the source's normalized diameter-measure definition,
verified using `.lake/packages/mathlib/Mathlib/Geometry/Euclidean/Volume/Measure.lean:69`
and its equality with volume at `:187`.

An important diagnostic is projection R² -> R: L L* is the identity and
Jf=1, whereas `normDet L` would be zero. The formal theorem uses the former.
For A=[0,1]² both sides are 1. For constant f and m>0 the right side is
supported on a singleton of target measure zero; the left is zero, so
this is genuine critical-set behavior. It does not rely on a signed
integral defaulting to zero: both integrals are extended nonnegative
integrals. The slice function is a.e. measurable by Lemma 3.5, and the
Jacobian is measurable, so the displayed lower integrals are the source's
nonnegative Lebesgue integrals. Unbounded A and infinite values are retained.

My proof of the section 14 zero-dimensional extension: if m=0 the target
is a point of volume one, the determinant on R⁰ is one, and the unique
fiber is the entire domain. The formula is Lⁿ(A)=Hⁿ(A), true for every
Lebesgue-measurable A with these normalizations. If n=0, m≤n forces m=0,
and both sides are the measure of a subset of a point. This preserves
concrete Euclidean geometry and uniform dimension-indexed uses.

## Hidden theorem check, constants and strength

There is a proof-internal zero-argument proposition `HausdorffSliceBound`
at `lean/AnalysisBase/GeometricMeasure/CoareaCase2.lean:39`. Its body is the
universally quantified Hausdorff majorant inequality, so assuming it
without discharge would indeed be a theorem in disguise. The earlier
helper `coarea_formula_of_hausdorffSliceBound` takes that hypothesis, but
it is NOT the target audited here. The proof at
`lean/AnalysisBase/GeometricMeasure/Coarea.lean:146` explicitly supplies
`fun hf A => exists_measurable_slice_bound_hausdorff hf A`. The exported
public statement has neither this proposition nor any other project
definition in its statement closure. Thus no field or premise has been
hidden behind that proof organization.

No free constants or existential witnesses remain; K does not occur in
the conclusion. The theorem is the full coarea formula, not its linear
case or a version assuming the formula as an axiom. The notation has
ordinary Euclidean meanings. No compact-support, L-infinity-duality,
Banach-target or L¹-weak-compactness issue arises. Misprint-list row 9's
references to Lemma 3 instead of Lemma 3.6 were verified in the source;
they do not change the target. The exponent correction in the Remark on
p. 132 is disclosed and examined separately in the Hausdorff-bound audit.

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
