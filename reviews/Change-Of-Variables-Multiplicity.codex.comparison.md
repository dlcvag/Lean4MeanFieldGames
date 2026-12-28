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

Theorem 3.9, pp. 122–123: n <= m; f : R^n -> R^m is globally
Lipschitz; g : R^n -> R is Lebesgue summable. Then integral g Jf equals
the H^n integral of the sum of g(x) over x in f^{-1}{y}. The source
uses the nonnegative case and monotone convergence before subtracting
the positive and negative parts. Absolute summability on almost every
fiber and integrability of the outer fiber sum follow by applying the
nonnegative formula to |g| and using Jf <= Lip(f)^n. No injectivity is
assumed. The nonnegative formula extends to measurable [0,infinity]-valued
g by monotone approximation, without finiteness of the integral.

## Verdict and comparisons

Verdict: PASS

Both targets faithfully give the change of variables with multiplicity.
The real integrable target is Theorem 3.9, with absolute fiber summability
and the necessary integrability assertions made explicit as conclusions.
The nonnegative target is the disclosed extension of its proof to extended
nonnegative measurable functions, justified by monotone approximation.
It does not assume injectivity, finite fibers or integrability of gJf as
an extra premise.

Compared `vault/AnalysisBase/GeometricMeasure/Change-Of-Variables-Multiplicity.md`,
`lean/AnalysisBase/GeometricMeasure/AreaChangeOfVariables.lean:132` and `:152`,
and `Challenges/AnalysisBase/GeometricMeasure/AreaChangeOfVariables.lean:25`
and `:41`. Both current elaborated statement digests agree with their
challenge counterparts; both stored target checks pass. No fresh build
or audit recording was performed.

## Binder table

Shared rows apply separately to each of the two theorems. There is no
project-defined structure or hidden section assumption in either statement.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `n : ℕ`, both targets | ruled (plan.md, section 14) | Source domain dimension, including the zero-dimensional case proved below. |
| `m : ℕ`, both targets | ruled (plan.md, section 14) | Source target dimension, with the same harmless endpoint extension. |
| `hnm : n ≤ m`, both targets | source | Theorem 3.9's dimension inequality. |
| `f : ℝⁿ → ℝᵐ`, both targets | source | The map whose fibers are summed over. |
| `K : ℝ≥0`, both targets | standing | A finite nonnegative witness for Lipschitz continuity. |
| `hf : LipschitzWith K f`, both targets | source | Global Lipschitz continuity. |
| `g : ℝⁿ → ℝ≥0∞`, nonnegative target | ruled (plan.md, section 14) | Extended measurable version of the source's nonnegative case; proof below. |
| `hg : AEMeasurable g volume`, nonnegative target | ruled (plan.md, section 14) | Lebesgue measurability suffices, with no finiteness requirement. |
| `g : ℝⁿ → ℝ`, integrable target | source | The real-valued weight. |
| `hg : Integrable g volume`, integrable target | source | The source's Lebesgue summability. |
| Integration variable `x : ℝⁿ`, both targets | source | Whole domain, carrying the gJf integral. |
| `y : ℝᵐ`, in measurability, integration and a.e. summability | source | Whole target measured by Hⁿ. |
| Fiber index `x : f ⁻¹' {y}`, both targets | source | Exactly the points with f(x)=y; the subtype stores this equality, not an additional premise. |

## Source and note correspondence

The sum is indexed by the entire fiber, as on p. 122, not by a selected
preimage or by an arbitrarily chosen enumeration. The signed statement
asserts `Summable` on almost every fiber, then integrability of gJf and
of the fiber sum, then the identity. All four clauses match the note.
For real families `Summable` means unconditional, hence absolute,
summability. The exceptional-fiber zero value of real `tsum` is harmless
because those fibers form an Hⁿ-null set. It is not used to replace a
missing assertion of summability.

My proof of the section 14 nonnegative extension: prove the identity and
measurability for indicator functions by Theorem 3.8 and Lemma 3.2, extend
to nonnegative simple functions by addition, and to arbitrary measurable
extended g by an increasing sequence of simple functions. Monotone
convergence applies to the counting sums and both integrals and requires
no sigma-finiteness of Hⁿ on Rᵐ. For a merely Lebesgue-measurable g choose
a Borel version. Its exceptional set N is Lebesgue null, f(N) is Hⁿ-null,
and the fiber sums agree outside f(N). This proves the asserted
AEMeasurability and identity. It is useful for weighted geometric formulas
and stays within section 14's general measure-theory policy.

For the signed target apply the nonnegative formula to |g|. The bound
0<=Jf<=K^n gives a finite integral, so the fiber absolute sum is finite
a.e. and its outer integral is finite. The two signed sides are integrable;
subtract the positive and negative formulas. This proves the stronger
conclusions from precisely the source premises.

## Definition and junk-value checks

Body: PASS; the Jacobian is `normDet Df`, nonnegative and equal to
sqrt(det(Df* Df)). Carrier/type: PASS; both integrals and sums have their
correct scalar codomains, and the outer measure is Hⁿ, not volume on Rᵐ.
Representative independence: PASS; the preceding null-image argument
handles changes to g on Lebesgue null sets. Characterization: PASS; the
fiber subtype and `tsum` implement a genuine multiplicity sum.
Choice independence: PASS; orthonormal-basis choices cancel in normDet,
while a summable real family has a unique sum. No chosen preimage is used.
The normalization of `μHE` was checked at
`.lake/packages/mathlib/Mathlib/Geometry/Euclidean/Volume/Measure.lean:69`;
`normDet` and its basis-independence at
`.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/NormDet.lean:69`
and `:82`.

Rademacher removes the zero fallback of `fderiv` on a null set. In the
nonnegative target infinity times zero is zero, consistently with
monotone approximation. The area formula applied to {Jf=0} shows that
this set contributes no fiber mass a.e., even if g is infinite there.
The signed integrals cannot be junk: their integrability is concluded,
and the fiber sums are summable a.e. Finite K gives a finite Jacobian
bound. No assumption of sigma-finiteness of ambient Hⁿ is introduced.

My proof for zero dimensions: n=0 leaves a point of measure one and
Jf=1; the fiber sum is g(point) at the image point and zero elsewhere,
so both forms are identities for that value. If m=0 then n=0 as well.
Empty fibers contribute zero; no enumeration or choice of representatives
can affect the sum.

## Non-vacuity, constants and strength

For f(x)=|x| and g=(x+2) times the indicator of [-1,1], both sides equal
4; the two preimages are genuinely used. For the same f and
 g=x times that indicator, both sides vanish by cancellation of integrable
terms, not by failed summability. For the inclusion R -> R² and the unit
interval indicator, both sides are 1, testing the Hausdorff normalization.
No existential constants occur; K is absent from the conclusion.

The target includes signed weights and noninjective maps, rather than
just the injective formula. All premises are standard and concrete. None
of the known compact-support, L-infinity-duality, vector-integral or
L¹-weak-compactness traps applies. The source's wrong initial summation
index on p. 123 is already recorded in misprint-list row 16 and has not
entered the statement.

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
