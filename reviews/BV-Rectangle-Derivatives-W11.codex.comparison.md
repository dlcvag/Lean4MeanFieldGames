# Fidelity comparison: BV-Rectangle-Derivatives-W11

## Source premises (recorded first)

Source premises reconstructed before reading the note body, its Lean or challenge. Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, with bibliography key `almadehRankingMeanFieldPlanning2026` checked in `bibliography/mfgv10_nn.bib`. Standing conventions at lines 898–900: U is bounded and open in real Euclidean space; for traces its boundary is Lipschitz, surface measure is Hausdorff measure, and normals point outward. Functions and traces are identified almost everywhere. BV means L¹ with finite distributional derivative measure, not pointwise variation. The application has Ω=(0,T)×(0,1), T>0.

Definition 3.4, lines 901–909, universally tests each coordinate derivative against every smooth test compactly supported inside U. Corollary 3.20 uses W¹,¹⊂BV. For any integrable f with integrable weak partials g_i, integration by parts identifies D_i f=g_i dx, a finite signed measure. No zero boundary condition is necessary for this identification; W¹,¹_0 is the application, not the definition of the embedding.

## Verdict and scope

Verdict: PASS

The note accurately expands the paper’s W¹,¹⊂BV step into weak partials, a component-sum variation estimate, density identities and uniqueness. It explicitly discloses the nonsharp ℓ¹ bound and removal of the application’s zero-trace requirement. References: `lean/AnalysisBase/BoundedVariation/RectangleDerivative.lean:661`; `Challenges/AnalysisBase/BoundedVariation/RectangleDerivative.lean:208`.

## Source → note → Lean; independent proof sketch

For any unit Euclidean test field, integration by parts gives the negative pairing of (f_t,f_x) with its components. Each component has absolute value at most one, hence V(f,Ω)≤∫Ω|f_t|+∫Ω|f_x|. These two integrals are finite by hft,hfx. The density measures have exactly the stated evaluations and pairings; testing their difference from any competing derivative measure gives zero on C¹_c(Ω), hence the measures agree. This proves the general W¹,¹ statement independently of zero traces: boundary data never enter compact interior tests. It also proves the disclosed inequality without claiming the sharper equality with the Euclidean gradient norm.

The two density measures depend on Ω and the a.e. classes of the corresponding weak partials. Their definitions precede every A and ζ, so there is one measure valid for all tests. The estimate has the universal coefficient one; no concealed constant depends on f or the rectangle.

## Vacuity, junk values, readability and weak-target tests

For f(t,x)=tx on the unit square, f_t=x and f_x=t give a nonzero example and the stated upper bound one. Constant functions are allowed regardless of their nonzero boundary values. Empty rectangles reduce to zero integrals and zero measures. `withDensityᵥ` has a zero fallback when its density is not integrable (`Mathlib/MeasureTheory/VectorMeasure/WithDensity.lean:45` in the pinned dependency); hft,hfx explicitly rule that out. Weak-derivative tests have globally continuous derivatives, bounded on the compact closure, so all bulk products exist. Continuous compact tests are bounded, and every asserted density/Jordan pairing is integrable. ENNReal integrals of norms in the bound are honest and finite.

This is a source-grounded expansion of the printed embedding step and distributional definition, with an independent derivation above, not a claimed exact printed formula for the ℓ¹ bound. Restricting the domain is disclosed. It proves the required embedding and measure identification, not only a smooth substitute. All support and a.e. conventions are explicit; no forbidden L∞ duality or L¹ compactness inference occurs.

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
| f | source | The Sobolev function. |
| f_t | source | Its weak time partial. |
| f_x | source | Its weak spatial partial. |
| hf | source | f is integrable on Ω. |
| hft | source | f_t is integrable on Ω. |
| hfx | source | f_x is integrable on Ω. |
| hibp_t | source | Distributional integration by parts in the indicated coordinate(s). |
| hibp_t: ζ | source | All scalar test functions. |
| hibp_t: ContDiff ℝ 1 ζ | ruled (docs/SPEC_CHANGES.md, 3 November 2026, D1–D4) | C¹ test; its derivative has no zero fallback here. |
| hibp_t: HasCompactSupport ζ | source | Compact ambient support. |
| hibp_t: tsupport ζ ⊆ Ω | source | Support lies inside the domain, not merely on a restricted measure. |
| hibp_x | source | Distributional integration by parts in the indicated coordinate(s). |
| hibp_x: ζ | source | All scalar test functions. |
| hibp_x: ContDiff ℝ 1 ζ | ruled (docs/SPEC_CHANGES.md, 3 November 2026, D1–D4) | C¹ test; its derivative has no zero fallback here. |
| hibp_x: HasCompactSupport ζ | source | Compact ambient support. |
| hibp_x: tsupport ζ ⊆ Ω | source | Support lies inside the domain, not merely on a restricted measure. |
| μ_t₀ let binding | typing | The signed measure with the corresponding integrable density; not a free hypothesis. |
| μ_x₀ let binding | typing | The signed measure with the corresponding integrable density; not a free hypothesis. |
| density evaluation μ_t₀: A | source | Every ambient set at which the density identity is asserted. |
| density evaluation μ_t₀: MeasurableSet A | standing | Set integration and Borel measure evaluation. |
| density evaluation μ_x₀: A | source | Every ambient set at which the density identity is asserted. |
| density evaluation μ_x₀: MeasurableSet A | standing | Set integration and Borel measure evaluation. |
| conclusion: density concentration | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| conclusion: density concentration: A | source | Every measurable ambient set. |
| conclusion: density concentration: MeasurableSet A | standing | Borel sets are the signed measure domain. |
| conclusion: density concentration: Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| conclusion: ζ | source | Every continuous compactly supported ambient scalar test. |
| conclusion: Continuous ζ | source | Ensures measurability and boundedness on support. |
| conclusion: HasCompactSupport ζ | source | No interior-support requirement for this density identity. |
| uniqueness: μ_t | source | Arbitrary competing derivative measure. |
| uniqueness: μ_x | source | Arbitrary competing derivative measure. |
| uniqueness: concentration | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| uniqueness: concentration: A | source | Every measurable ambient set. |
| uniqueness: concentration: MeasurableSet A | standing | Borel sets are the signed measure domain. |
| uniqueness: concentration: Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| uniqueness: paired integration-by-parts assumption | source | Distributional integration by parts in the indicated coordinate(s). |
| uniqueness: paired integration-by-parts assumption: ζ | source | All scalar test functions. |
| uniqueness: paired integration-by-parts assumption: ContDiff ℝ 1 ζ | ruled (docs/SPEC_CHANGES.md, 3 November 2026, D1–D4) | C¹ test; its derivative has no zero fallback here. |
| uniqueness: paired integration-by-parts assumption: HasCompactSupport ζ | source | Compact ambient support. |
| uniqueness: paired integration-by-parts assumption: tsupport ζ ⊆ Ω | source | Support lies inside the domain, not merely on a restricted measure. |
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
