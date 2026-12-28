# Fidelity comparison: Unimodal-Function-On-Circle

## Premises recorded before reading the statement or Lean

The front matter has `sources: []` and the `project-lemma` tag. The Fidelity
section explicitly calls this a project definition, with no printed source
in this form. There is consequently no cited passage in `literature/` and no
source standing assumptions to import. Only the front matter and Fidelity
section were read before this record. The project-definition convention is
assessed directly, without attributing it to a particular Kneser–Radó–Choquet
theorem.

The intended predicate applies to real-valued functions on a subset of a
topological space. It asserts that the set is homeomorphic to a circle and
that the restricted function is nonconstant and, in some circular
parametrization, weakly increases on one arc and weakly decreases on the
complementary arc. Both the starting point and orientation may vary. The
parametrization and transition angle are existential, depending on the set
and function. Plateaus are allowed. No continuity of the function itself is
stated in the available description; any such condition in a using theorem
must be explicit. This records the intended project meaning, not printed
source premises.

## Verdict and correspondence

Verdict: PASS

This is a faithful, explicit project definition, not a transcription of a
printed source. The Statement and `lean/PDEBase/Spec/Elliptic/Unimodal.lean:27`
agree clause by clause. The introduction of this specification is logged in
`docs/SPEC_CHANGES.md`, entry dated 19 December 2026; that entry explicitly
records no approval. Acceptance here rests on the present audit, not that log.
There is no challenge for this definition, as expected.

## Binder and hypothesis table

There is no printed source, so substantive choices are classified under the
project-item rule of plan.md section 7, rather than mislabeled `source`.
Here h(t) abbreviates g(γ(Circle.exp t)). Rows for the existential witnesses
are requirements inside the predicate, not extra assumptions on a caller.

| Binder or hypothesis | Classification | Meaning and scope |
| --- | --- | --- |
| Universe level of X | typing | Allows the carrier type. |
| X : Type* | ruled (plan.md section 7, project items) | Arbitrary ambient topological carrier stated in the note. |
| [TopologicalSpace X] | ruled (plan.md section 7, project items) | Supplies the topology used for the circle parametrization. |
| g : X → ℝ | ruled (plan.md section 7, project items) | Universally supplied real function. |
| S : Set X | ruled (plan.md section 7, project items) | Universally supplied domain subset. |
| ∃ p : X | ruled (plan.md section 7, project items) | First nonconstancy witness. |
| p ∈ S | ruled (plan.md section 7, project items) | First witness lies on the domain. |
| ∃ q : X | ruled (plan.md section 7, project items) | Second nonconstancy witness. |
| q ∈ S | ruled (plan.md section 7, project items) | Second witness lies on the domain. |
| g p ≠ g q | ruled (plan.md section 7, project items) | Excludes constant boundary values. |
| ∃ γ : Circle ≃ₜ S | ruled (plan.md section 7, project items) | A homeomorphism onto the entire subtype S. |
| γ.toFun : Circle → S | typing | Forward map of the Mathlib homeomorphism bundle. |
| γ.invFun : S → Circle | typing | Inverse map of that bundle. |
| γ.left_inv | ruled (plan.md section 7, project items) | For every circle point the inverse recovers it. |
| γ.right_inv | ruled (plan.md section 7, project items) | For every point of S the forward map recovers it. |
| γ.continuous_toFun | ruled (plan.md section 7, project items) | Continuous parametrization, as required by homeomorphism. |
| γ.continuous_invFun | ruled (plan.md section 7, project items) | Continuous inverse, not merely a surjection. |
| ∃ θ₀ : ℝ | ruled (plan.md section 7, project items) | Transition angle, chosen with γ. |
| 0 < θ₀ | ruled (plan.md section 7, project items) | First arc has positive angular length. |
| θ₀ < 2 * Real.pi | ruled (plan.md section 7, project items) | Complementary arc also has positive length. |
| t : ℝ in h(t) | typing | Real parameter of the circular trace. |
| MonotoneOn h (Icc 0 θ₀) | ruled (plan.md section 7, project items) | Weak increase including both endpoints. |
| a : ℝ in MonotoneOn | typing | Universally quantified real parameter. |
| b : ℝ in MonotoneOn | typing | Universally quantified real parameter. |
| a ∈ Icc 0 θ₀ in MonotoneOn | ruled (plan.md section 7, project items) | First parameter lies in the stated closed arc. |
| b ∈ Icc 0 θ₀ in MonotoneOn | ruled (plan.md section 7, project items) | Second parameter lies in the stated closed arc. |
| a ≤ b in MonotoneOn | ruled (plan.md section 7, project items) | Ordered parameters for the monotonicity implication. |
| AntitoneOn h (Icc θ₀ (2 * Real.pi)) | ruled (plan.md section 7, project items) | Weak decrease including both endpoints. |
| a : ℝ in AntitoneOn | typing | Universally quantified real parameter. |
| b : ℝ in AntitoneOn | typing | Universally quantified real parameter. |
| a ∈ Icc θ₀ (2 * Real.pi) in AntitoneOn | ruled (plan.md section 7, project items) | First parameter lies in the stated closed arc. |
| b ∈ Icc θ₀ (2 * Real.pi) in AntitoneOn | ruled (plan.md section 7, project items) | Second parameter lies in the stated closed arc. |
| a ≤ b in AntitoneOn | ruled (plan.md section 7, project items) | Ordered parameters for the monotonicity implication. |
| Coercion of γ(Circle.exp t) from S to X | typing | Uses its underlying point; membership is retained by the subtype. |

`IsUnimodalOn` is a predicate, not a structure with additional hidden fields.
The table expands all its clauses and, for completeness, the upstream
`Homeomorph` fields. The standard induced topology on S and standard circle
and real topologies are typing conventions, not extra analytic assumptions.

## Separate definition checks

**Body — PASS.** The conjunction is exactly nonconstancy together with one
weakly increasing and one weakly decreasing traversal. `MonotoneOn` and
`AntitoneOn` have the intended order directions. The shared peak belongs to
both intervals. `Circle.exp 0 = Circle.exp (2π) = 1`, so the beginning and
end agree and form a minimum. The peak is a maximum. Nonconstancy makes
these extreme values distinct. Neither constant functions nor an empty S
can satisfy the predicate.

**Carrier/type — PASS.** This is a proposition about a real-valued ambient
function and a topological subspace. The existential homeomorphism forces
S itself to be a topological circle; no ambient Hausdorff or dimension
assumption is needed. This abstraction has an identified use: the complex
unit circle in the audited theorem and transfer to the Euclidean planar
circle in `lean/PDEBase/Elliptic/HarmonicUnimodal/Unimodal.lean:62`.
It is not a claim about arbitrary noncircular domains.

**Independence of representatives — PASS.** Circle is the genuine unit-circle
subtype, not a chosen argument interval. `Circle.exp` is periodic, and the
composition uses the actual circle point. Subtype membership proofs do not
alter g's value. Replacing g by any function agreeing on S preserves every
clause; its values outside S are irrelevant.

**Characterization — PASS.** In one direction γ maps the two parameter arcs
onto complementary arcs of S, meeting at their two endpoints. The inequalities
say exactly that g rises along the first and falls along the second. Conversely,
for such a decomposition into two arcs with distinct minimum and maximum
endpoints, parametrize the arcs by [0,π] and [π,2π] with their common endpoints
identified. These arc parametrizations combine into a circle homeomorphism;
the two given monotonicity conditions yield the predicate with θ₀ = π.
This proves equivalence to the stated circular rise-and-fall condition, not
just compatibility with an example. Composing γ with a homeomorphism of S
also proves invariance of the definition. This supplies the direct justification
of the abstract carrier under plan.md section 14; no stronger printed result
is being claimed.

Continuity of g is deliberately absent from both note and definition. For
example a jump at the maximum is permitted by weak monotonicity. The theorem
using the definition separately requires `ContinuousOn u (closedBall 0 1)`.
The definition must not be read as silently including continuity or strict
monotonicity. Arbitrary γ permits either orientation and any starting minimum.

**Arbitrary choice — PASS.** γ, θ₀, p and q are existential witnesses inside
Prop, depending only on the supplied g and S. No chosen representative,
`Classical.choose`, arg branch, zero fallback, derivative or integral enters
the body. Truth does not depend on which successful witnesses are supplied.

## Nonvacuity, endpoints, readability and traps

Take X = ℂ, S the unit sphere, and g(z) = Re z. Use γ(w) = −w and θ₀ = π.
Then h(t) = −cos t, increasing on [0,π] and decreasing on [π,2π]. The points
−1 and 1 give unequal values. These are explicit mathematical witnesses;
no new Lean witness was compiled in this audit. The existing planar-coordinate
witness cited above is also consistent with this construction.

Plateaus satisfy weak monotonicity. Excluding θ₀ = 0 or 2π loses no nonconstant
case: if an entire period were weakly monotone with equal endpoint values,
it would be constant. There is no missing exponent endpoint or zero-dimensional
analytic case. All clauses have ordinary topological/order meanings. The
predicate captures the full advertised definition rather than a convenient
sufficient condition. The compact-support, L∞ duality, vector-target and L¹
weak-compactness traps do not occur.

## Mechanical checks and scope

`mfg.py coherence` printed no statement-specific warning for this definition
and no argument-free-Prop warning for either audited declaration. Inspection
of the existing export finds `IsUnimodalOn` and its generated proof helper
`IsUnimodalOn._proof_1` in its local closure; the predicate has arguments and
the helper is a theorem, not an assumed nullary proposition.

The coherence run did fail because `docs/ledger.csv` is stale, and warned
that the other audited theorem is proved while its task is still claimed.
These are record-state issues, not counterexamples to this definition; they
were left unchanged. Its aggregate upstream-note warning reports 398 missing
upstream notes. For this definition the exported upstream entries without
notes are `Real.pi`, `Set.Elem`, `Circle.exp`, `TopologicalSpace`, `Circle`
and `Homeomorph`. These are standard constants/types, not unproved
hypotheses; the circle periodicity and homeomorphism fields were inspected
in the pinned dependency files.

No other system's comparison or seeded-test expectation was read. This is a
statement/definition audit, not a new kernel replay. The completed file was
checked with `mfg.py audit-form`.
