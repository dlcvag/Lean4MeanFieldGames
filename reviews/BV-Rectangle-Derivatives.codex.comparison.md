# Fidelity comparison: BV-Rectangle-Derivatives

## Source premises (recorded first)

Source premises reconstructed before reading the note body, its Lean or challenge. Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, with bibliography key `almadehRankingMeanFieldPlanning2026` checked in `bibliography/mfgv10_nn.bib`. Standing conventions at lines 898–900: U is bounded and open in real Euclidean space; for traces its boundary is Lipschitz, surface measure is Hausdorff measure, and normals point outward. Functions and traces are identified almost everywhere. BV means L¹ with finite distributional derivative measure, not pointwise variation. The application has Ω=(0,T)×(0,1), T>0.

Definition 3.4, lines 901–909: for every f∈L¹(U) in BV there is a finite vector Radon measure Df; for every coordinate i and every φ∈C∞_c(U), ∫f∂ᵢφ=−∫φ dDᵢf. Uniqueness is distributional uniqueness on U. In two coordinates this gives D_t f,D_x f. Extending measures by zero outside U is a representation convention needed if uniqueness is stated on the ambient plane.

## Verdict and scope

Verdict: PASS

The note states the rectangle case and explains the C¹/C∞ test change, coordinate transport, and empty-domain case. It does not pretend to prove existence on arbitrary domains. The challenge and solution preserve the two separate components, individual variation bounds, and the quantifier order ∃μ_t μ_x ∀ζ. References: `lean/AnalysisBase/BoundedVariation/RectangleDerivative.lean:53` and `:135`; `Challenges/AnalysisBase/BoundedVariation/RectangleDerivative.lean:33` and `:66`.

## Source → note → Lean; independent proof sketch

Apply the BV representation theorem to the variational definition, project onto the two coordinate directions, and extend by zero outside Ω. Each projection has operator norm one, so each scalar total variation is at most V(f,Ω), without an extra dimension factor. Smooth approximation extends the identities from C∞_c to C¹_c. For uniqueness subtract the two formulas, approximate continuous compact tests by smooth ones, then use uniqueness of finite Radon measures on Ω and concentration to conclude equality on the whole plane. This also justifies the harmless generalization of uniqueness to arbitrary f: the same bulk expression cancels, so integrability of f need not be used in that algebraic comparison.

The witnesses depend only on Ω and the a.e. class of f, not on ζ or a measurable set A. There is no asserted choice of a density when the derivative is singular. If either endpoint pair is reversed or equal, Ω is empty, MemBV holds on the zero restricted measure, and concentration forces both measures to zero. This is a legitimate empty-set case, not the only way to satisfy the premises.

## Vacuity, junk values, readability and weak-target tests

On the unit square, f(t,x)=t has μ_t=Lebesgue restricted to Ω and μ_x=0; for f=1_{x>1/2}, μ_x is the nonzero line measure on the interior jump and μ_t=0. Thus the theorem covers genuine singular derivatives. Existence explicitly concludes integrability of both bulk products and all four Jordan integrals. The uniqueness theorem alone permits junk bulk integrals for arbitrary f, but both pairs see the identical real number for each test; subtracting eliminates it. The remaining measure pairings are honest because the tests are bounded and the Jordan parts finite. This cannot manufacture nonunique derivatives or an existence claim for such f.

The hypotheses all translate to standard BV terminology. `tsupport ζ ⊆ Ω` prevents boundary-supported tests from entering the distributional formula. There is no L∞-dual identification, no weak L¹ subsequence claim, and no hidden vector-space assumption. This is a genuine existence-and-uniqueness target, with the disclosed domain restriction permitted by plan.md section 7.

## Binder and hypothesis classification

Rows for shared binders apply to each declaration in this note; rows qualified by existence, uniqueness, side or conclusion apply only in that scope. Dummy integral/lambda variables z, x, t are real or planar integration variables (typing), not additional premises. All nested substantive test, set and sequence quantifiers are expanded below.

| Binder or hypothesis | Classification | Meaning / justification |
|---|---|---|
| z in integrals and function lambdas | typing | Planar dummy integration/evaluation variable; repeated occurrences have their own local scope. |
| x in coordinate maps or side integrals | typing | Euclidean coordinate argument or real tangential variable as specified by its local type. |
| t in side or normal integrals | typing | Real dummy integration variable. |
| a : ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) | Endpoint of the disclosed planar rectangle specialization. |
| b : ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) | Endpoint of the disclosed planar rectangle specialization. |
| c : ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) | Endpoint of the disclosed planar rectangle specialization. |
| d : ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) | Endpoint of the disclosed planar rectangle specialization. |
| f : ℝ × ℝ → ℝ | source | Arbitrary function; BV assumed for existence only. |
| hf (existence) | source | MemBV on the coordinate preimage of Ω. |
| μ_t (existential witness) | source | Finite signed derivative measure, chosen before any test. |
| μ_t concentration (existence) | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| μ_t concentration (existence): A | source | Every measurable ambient set. |
| μ_t concentration (existence): MeasurableSet A | standing | Borel sets are the signed measure domain. |
| μ_t concentration (existence): Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| μ_x (existential witness) | source | Finite signed derivative measure, chosen before any test. |
| μ_x concentration (existence) | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| μ_x concentration (existence): A | source | Every measurable ambient set. |
| μ_x concentration (existence): MeasurableSet A | standing | Borel sets are the signed measure domain. |
| μ_x concentration (existence): Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| existence conclusion: test family | source | Distributional integration by parts in the indicated coordinate(s). |
| existence conclusion: test family: ζ | source | All scalar test functions. |
| existence conclusion: test family: ContDiff ℝ 1 ζ | ruled (docs/SPEC_CHANGES.md, 3 November 2026, D1–D4) | C¹ test; its derivative has no zero fallback here. |
| existence conclusion: test family: HasCompactSupport ζ | source | Compact ambient support. |
| existence conclusion: test family: tsupport ζ ⊆ Ω | source | Support lies inside the domain, not merely on a restricted measure. |
| μ_t (uniqueness) | source | Arbitrary competing finite signed derivative measure. |
| hμ_t_disj (uniqueness) | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hμ_t_disj (uniqueness): A | source | Every measurable ambient set. |
| hμ_t_disj (uniqueness): MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hμ_t_disj (uniqueness): Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| μ_x (uniqueness) | source | Arbitrary competing finite signed derivative measure. |
| hμ_x_disj (uniqueness) | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hμ_x_disj (uniqueness): A | source | Every measurable ambient set. |
| hμ_x_disj (uniqueness): MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hμ_x_disj (uniqueness): Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| μ_t' (uniqueness) | source | Arbitrary competing finite signed derivative measure. |
| hμ_t'_disj (uniqueness) | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hμ_t'_disj (uniqueness): A | source | Every measurable ambient set. |
| hμ_t'_disj (uniqueness): MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hμ_t'_disj (uniqueness): Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| μ_x' (uniqueness) | source | Arbitrary competing finite signed derivative measure. |
| hμ_x'_disj (uniqueness) | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hμ_x'_disj (uniqueness): A | source | Every measurable ambient set. |
| hμ_x'_disj (uniqueness): MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hμ_x'_disj (uniqueness): Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| hμ_ibp | source | Distributional integration by parts in the indicated coordinate(s). |
| hμ_ibp: ζ | source | All scalar test functions. |
| hμ_ibp: ContDiff ℝ 1 ζ | ruled (docs/SPEC_CHANGES.md, 3 November 2026, D1–D4) | C¹ test; its derivative has no zero fallback here. |
| hμ_ibp: HasCompactSupport ζ | source | Compact ambient support. |
| hμ_ibp: tsupport ζ ⊆ Ω | source | Support lies inside the domain, not merely on a restricted measure. |
| hμ'_ibp | source | Distributional integration by parts in the indicated coordinate(s). |
| hμ'_ibp: ζ | source | All scalar test functions. |
| hμ'_ibp: ContDiff ℝ 1 ζ | ruled (docs/SPEC_CHANGES.md, 3 November 2026, D1–D4) | C¹ test; its derivative has no zero fallback here. |
| hμ'_ibp: HasCompactSupport ζ | source | Compact ambient support. |
| hμ'_ibp: tsupport ζ ⊆ Ω | source | Support lies inside the domain, not merely on a restricted measure. |
| E: dimension d (instantiated at 2) | typing | EuclideanSpace ℝ (Fin d); fixed plane in these statements. |
| MemBV: domain Ω | source | Open domain, here the coordinate preimage of the rectangle. |
| MemBV: function u | source | Real-valued function on the ambient Euclidean space. |
| MemBV: Integrable u (volume.restrict Ω) | source | L¹ premise; includes a.e. strong measurability. |
| MemBV: variation Ω u < ∞ | source | Finite total variation. |
| variation: φ : UnitField d Ω | source | Supremum over all admissible vector tests, not an assumed derivative witness. |
| UnitField.val | source | Vector field E d → E d. |
| UnitField.regular | ruled (docs/SPEC_CHANGES.md, 3 November 2026, D1–D4) | C¹ test field, as in Evans–Gariepy Definition 5.1. |
| UnitField.compact | source | Compact support in ambient Euclidean space. |
| UnitField.inside | source | Topological support is contained in Ω, hence separated from its boundary. |
| UnitField.bound | source | Euclidean pointwise norm at most one. |
| UnitField.bound: x | source | Every ambient point, including points outside Ω where the field is zero. |
| div: φ | typing | The field whose coordinate derivatives are summed. |
| div: x | typing | Point where divergence is evaluated. |
| coordDeriv: scalar f | typing | A coordinate of the C¹ field. |
| coordDeriv: i : Fin d | typing | Each Euclidean basis direction in the divergence sum. |
| coordDeriv: x | typing | Derivative evaluation point. |

The additional project definitions in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean:24`–`57` were expanded. **Body: PASS:** `MemBV` is integrability AND finite isotropic divergence supremum. `ENNReal.ofReal` does not discard negative information, since the test family is symmetric under negation and contains zero. **Carrier: PASS:** E 2 has the Euclidean norm; the coordinate map to the product plane preserves volume, even though the product type’s standard norm is a different equivalent norm. **Representatives: PASS:** every pairing is an integrable function times a bounded smooth derivative and is unchanged a.e. **Characterization: PASS:** Evans–Gariepy Definition 5.1 and Theorem 5.1, printed pp.194–195, identify this supremum with the distributional measure variation; this is the definition adopted by `docs/SPEC_CHANGES.md`, 3 November 2026. **Choice: PASS:** `coordDeriv` only differentiates C¹ fields in the supremum. All five `UnitField` fields are exposed in the table; none assumes the result to be proved. `ScalarTest` and `HasBVGradient` are not in these target types’ definitional closure; they are proof infrastructure, not extra hypotheses.

## Definitions and semantic checks

These are theorem audits; the following separate checks concern definitions in their statements.

- **Body: PASS.** Restricted volume is Lebesgue measure on the open rectangle. A signed integral is the positive Jordan integral minus the negative Jordan integral. Zero on every measurable set disjoint from Ω implies both Jordan parts vanish off Ω; mere cancellation of the total mass outside Ω would not suffice, but that weaker condition is not used.
- **Carrier/type: PASS.** `SignedMeasure (ℝ × ℝ)` is a real-valued countably additive measure, with finite Jordan parts. On Euclidean Borel space those parts are Radon. The product-coordinate representation changes no Lebesgue normalization. All target spaces here are real and finite dimensional.
- **Representatives: PASS.** Interior integrals and distributional derivatives depend only on the a.e. class of f. Boundary conclusions are a.e. on each open side, never claims about arbitrary corner values. Evans–Gariepy Definition 5.1 itself retains actual representatives; this does not change the invariance of these conclusions.
- **Characterization: PASS.** Compactly supported C¹ tests characterize the distributional derivatives: smooth mollification on an interior compact neighborhood gives the equivalent C∞ formulation. Gauss–Green with all globally C¹ tests characterizes each side trace; a product test with a normal factor separating the opposite sides isolates it.
- **Choice: PASS.** No target assumes a chosen solution or a theorem encoded as a zero-argument proposition. Jordan decomposition is canonical as a measure. Existence of representatives does not impose pointwise uniqueness on null sets. Choices inside proofs do not strengthen the statement.

## Mechanical checks and audit limits

`mfg.py coherence` printed no statement-closure warning for these targets and no zero-argument-Prop warning. It exited 1 only because the built book and built status editions are out of date; it also reported 475 upstream declarations without notes. These global publication findings do not add hypotheses to the statements. No generated file was changed.

The actual source signatures and the independent challenge signatures were compared, ignoring whitespace: they agree exactly. This was a source-level fidelity audit, not a fresh kernel replay or challenge build. No other system’s comparison was read; no audit/approval record or git write was made. `mfg.py audit-form` passed for this comparison and all seven companions.
