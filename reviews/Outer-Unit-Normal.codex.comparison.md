# Fidelity audit: Outer-Unit-Normal

## Source reconstruction (written before reading the Lean)

Evans-Gariepy, revised edition (2015),
`literature/books/foundations/EvansGariepy2015.pdf`, Section 5.8,
Theorem 5.16, printed p. 236: E ⊆ R^d has locally finite perimeter.
For H^{d-1}-almost every point on its measure-theoretic boundary there is a
unique measure-theoretic unit outer normal ν_E, and for EVERY
φ ∈ C_c¹(R^d;R^d), ∫E div φ = ∫∂*E φ·ν_E dH^{d-1}.
The perimeter measure is H^{d-1} on that boundary and is finite on compact sets.
The remark explicitly includes open sets with Lipschitz boundary.
Section 2.1 defines H^s with the normalization α(s)/2^s multiplying diameter^s.
For Lipschitz domains the topological and measure-theoretic boundaries agree
up to surface measure zero. Divergence is the trace Σᵢ∂ᵢφᵢ, in orthonormal
coordinates; the normal is characterized only almost everywhere on the boundary,
not by a preferred ambient representative. The field φ is smooth and compactly
supported, but is not required to have support inside E.

Only source locators were taken from the note before this reconstruction;
no Lean, challenge or other auditor's comparison was opened.

Verdict: PASS

The divergence-theorem characterization agrees with the cited theorem on its
intended Lipschitz domains. The note and
`lean/AnalysisBase/Spec/Domains/OuterNormal.lean:33` agree on the divergence
formula, and line 41 agrees on the normal predicate, including the explicit
boundary integrability condition. It is a predicate on arbitrary sets, not an
existence assertion for arbitrary sets or a replacement for the reduced-boundary
definition on all finite-perimeter sets. That distinction is essential to this pass.
The normalization in `lean/AnalysisBase/Spec/Sobolev/LipschitzTrace.lean:38`
was checked against Evans-Gariepy Definition 2.1 and Theorem 5.16. The latter
page was also inspected visually. The bibliography key resolves to the revised
2015 edition in `bibliography/mfgv10_nn.bib`.


## Binder and hypothesis table

This includes every field of the local predicates and bundles, and the variables
inside their tests and conclusion clauses.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` in `IsOuterUnitNormal`, giving dimension n+1 | standing |
| Domain `Ω : Set (Ambient (n+1))` | source |
| Normal field `ν : E (n+1) → E (n+1)` | source |
| `IsOuterUnitNormal` ambient Borel measurability of `ν` | typing |
| Boundary-a.e. point `x` in the unit condition | typing |
| Unit norm condition `‖ν x‖ = 1` | source |
| Universally quantified normal test field `ψ` | source |
| Normal test `ContDiff ℝ 1 ψ` | source |
| Normal test `HasCompactSupport ψ` | source |
| Boundary integrability of the normal test pairing | source |
| Divergence identity for every normal test | source |
| Integration point `x` in the divergence identity | typing |
| `euclidDiv` dimension `d : ℕ` | standing |
| `euclidDiv` vector field argument | source |
| `euclidDiv` evaluation point `x` | typing |
| `euclidDiv` summation index `i : Fin d` | typing |
| `euclidDiv` scalar component evaluation variable `y` | typing |
| `boundaryMeasure` domain parameter `Ω` | source |
| `surfaceHausdorff` dimension parameter `n` | standing |

## Source against note and exact characterization

For a Lipschitz open Ω the measure-theoretic boundary agrees with the topological
boundary up to H^n-null sets, so using `frontier Ω` loses no surface term.
The factor volume(B_R^n(0,1))/2^n converts Mathlib's diameter-gauge Hausdorff
measure to the source's normalized H^n. It is finite and positive, including
n=0, when both factors equal one and H⁰ is counting measure. The sign is
outward: on (0,1), ν(0)=-1 and ν(1)=1 gives ∫φ′=φ(1)-φ(0).

Conversely, on a Lipschitz domain, compare a field satisfying the predicate
with the classical a.e. normal ν₀. The divergence identities imply
∫ψ·(ν-ν₀)dσ=0 for every compactly supported smooth vector field. Both vector
measures are locally finite (unit norm and local surface finiteness).
Smooth tests determine Radon measures, so (ν-ν₀)σ=0 and ν=ν₀ σ-a.e.
Thus the predicate characterizes the normal rather than merely imposing a
condition that the correct normal happens to satisfy. No uniqueness of the
ambient pointwise representative is intended or possible.

The set binder intentionally has no Lipschitz/open premise: one may define this
predicate even when it has no witnesses. It must not be cited as a normal-existence
theorem on arbitrary finite-perimeter sets. For example a disk with an interior
line segment removed has an extra topological boundary of positive H¹ measure;
the source's measure-theoretic boundary omits that slit. The current note's
Fidelity paragraph correctly limits the identification to Lipschitz domains.
A source reference to §4.2 in the Lean module's introductory prose is ancillary;
§5.8, Theorem 5.16 is the precise checked normal theorem.

## Separate definition verdicts

- **Body: PASS.** `euclidDiv` is the sum of the diagonal component Fréchet
  derivatives, giving classical divergence on the C¹ fields used here.
  `IsOuterUnitNormal` combines Borel measurability, unit length a.e., genuine
  integrability and the correct Gauss-Green equality.
- **Carrier/type: PASS.** The ambient space is Euclidean R^{n+1}, the scalar
  field is real, and the vector target has the same dimension. Whole-space
  representatives encode boundary fields; they do not require a normal at
  interior points in a geometric sense. `euclidDiv` itself also permits d=0,
  where the empty sum is zero.
- **Independence of representatives: PASS on admissible measurable fields.**
  Two ambient Borel fields equal σ-a.e. have the same predicate. Values off
  the boundary are immaterial provided the field stays Borel. Arbitrarily
  introducing a non-Borel modification outside the boundary is not an admissible
  measurable representative. Every source boundary normal has a Borel version
  and a Borel zero extension, so the choice of carrier loses no normal class.
- **Characterization: PASS in the Lipschitz setting.** The Radon-measure
  separation argument above proves this, and explains the necessary scope.
- **Arbitrary-choice dependence: PASS.** Neither body chooses a chart or a
  normal using `Classical.choose`. The noncomputable surface measure and
  Fréchet derivative are canonical. Choices of a Borel representative disappear
  from the integral identity and the a.e. unit condition.

## Junk values, vacuity, readability and known traps

`euclidDiv` is totalized by Mathlib's `fderiv`; it is not a definition of a
weak divergence for nonsmooth fields. For example φ(x,y)=(x+|y|,0) at the origin
has a classical x-partial equal to one but its first component is not Fréchet
differentiable there, so this helper returns zero. That value is never used in
the normal predicate: every test is globally C¹. This is a checked scope limit,
not an undetected zero fallback in the theorem's uses.

The derivative of a C¹ compactly supported field is continuous and compactly
supported, hence its restriction to Ω has an integrable divergence even for an
unbounded Ω. The boundary integral is explicitly required to be integrable,
preventing a spurious equality of junk zero integrals. There is no division
by zero in the normalization. The interval example above supplies a nonempty
witness; an empty set has zero boundary measure and presents no inconsistency.

Tests must cross the boundary; no condition `tsupport ψ ⊆ Ω` has accidentally
been imposed here. There is no L∞ duality claim or vector-valued compactness
claim. The universal flux identity is the substantive source characterization,
not just the weak condition of unit length. All hypotheses have standard
mathematical readings.

## Mechanical checks

`mfg.py coherence` completed with 1088 notes and zero problems. Neither of these
two declarations produced a warning or an argument-free Prop warning; their
exported local closures contain no additional hidden assumption. Other printed
warnings concern unrelated task status. No theorem was proved or rebuilt for
this definition audit, no other comparison was read, and no record was written.

Form validation: `mfg.py audit-form` accepted this comparison, including its
verdict line and binder table.
