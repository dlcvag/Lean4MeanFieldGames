# Fidelity comparison: BV-Rectangle-Traces-Gauss-Green

## Source premises (recorded first)

Source premises reconstructed before reading the note body, its Lean or challenge. Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, with bibliography key `almadehRankingMeanFieldPlanning2026` checked in `bibliography/mfgv10_nn.bib`. Standing conventions at lines 898–900: U is bounded and open in real Euclidean space; for traces its boundary is Lipschitz, surface measure is Hausdorff measure, and normals point outward. Functions and traces are identified almost everywhere. BV means L¹ with finite distributional derivative measure, not pointwise variation. The application has Ω=(0,T)×(0,1), T>0.

Theorem 3.5 and Definition 3.6, lines 910–927: on every bounded open Lipschitz U there exists a unique bounded linear map tr:BV(U)→L¹(∂U;Hⁿ⁻¹), such that for all f∈BV(U), all φ∈C¹(Rⁿ), and each coordinate i, ∫f∂ᵢφ=−∫φ dDᵢf+∫∂U φνᵢ tr f. For a rectangle the outward normal signs are minus on left/lower sides and plus on right/upper sides; corners have zero surface measure. This asserts boundedness and linearity as well as pointwise existence and a.e. uniqueness.

## Verdict and scope

Verdict: PASS

The note’s Statement and title explicitly concern a rectangle and existence/a.e. uniqueness of four traces. Its Fidelity section expressly omits boundedness and linearity of the full trace operator, and says the derivative measures are supplied. This is an admissible restricted result under plan.md section 7, not full coverage of the source’s bounded linear mapping theorem. The informal “Theorem 3.5 on a rectangle” wording in Why it matters must be read with that explicit scope limitation. References: `lean/AnalysisBase/BoundedVariation/RectangleTrace/Traces.lean:168` and `:222`; `Challenges/AnalysisBase/BoundedVariation/RectangleTrace.lean:35` and `:79`.

## Source → note → Lean; independent proof sketch

Apply the source trace theorem on the rectangle and split its boundary into four sides. The normal components are −1 at a,c and +1 at b,d; transverse sides have zero normal component in the corresponding identity. Corners are H¹-null. The derivative measures from the supplied IBP identities equal the source’s measures by interior uniqueness. This yields the four witnesses and the displayed signs. Equivalently, construct normal strip averages, control their Cauchy differences by variation in shrinking collars, and derive the Green formula using smooth cutoffs.

For uniqueness, subtract the two Green formulas with the same f,μ_t,μ_x. Choose ζ(t,x)=(b−t)/(b−a)·η(x) to isolate side a, and the complementary linear normal factor for side b; do the same in x for c,d. Vanishing pairings against smooth compact tangential η imply equality a.e. of the integrable traces. Thus the uniqueness theorem need not assume BV, concentration, or integrability of the common f again. It is a stronger cancellation lemma, not an existence theorem for arbitrary f.

Trace witnesses depend only on Ω and the a.e. BV class of f (derivative measures are unique), and are fixed before every ζ. No norm bound or linear-operator constant is asserted. The endpoints must be distinct because the separation factors divide by b−a or d−c; hab,hcd enforce this.

## Vacuity, junk values, readability and weak-target tests

Take f(t,x)=t on the unit square, μ_t=volume restricted to Ω, μ_x=0, and traces (0,1,t,t). All premises are realized and the boundary terms have the classical signs. Existence explicitly returns integrability of both bulk expressions, four Jordan terms, and both boundary interval integrands for every global C¹ test. Such tests need not have compact support, but are bounded with bounded derivatives on the compact closure; the measures are concentrated there and the traces are L¹. Interval endpoints have zero Lebesgue measure, so Ioo side hypotheses suffice for interval integrals.

In uniqueness, arbitrary common bulk/Jordan expressions can individually be junk outside the natural BV situation. Both equations use exactly those same values, so their cancellation leaves honest integrable boundary pairings. No false boundary uniqueness or false existence results. The note explicitly explains this and does not use the cancellation theorem to define traces of nonintegrable functions.

The target has the disclosed weaker scope, but it does establish genuine BV trace existence and uniqueness rather than only smooth traces. The existence witnesses are not assumed in a bundle. Compact interior tests are used for derivative representation; all global C¹ tests are used for traces, avoiding confusion between the two. No L∞-dual or L¹ weak-compactness trap applies.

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
| hab : a < b | standing | Nonempty time interval; two distinct sides. |
| hcd : c < d | standing | Nonempty space interval; two distinct sides. |
| f | source | BV function for existence; arbitrary common function for the uniqueness comparison. |
| hf (existence) | source | MemBV on Ω in Euclidean coordinates. |
| μ_t | source | Time derivative measure, common to both trace families in uniqueness. |
| μ_x | source | Spatial derivative measure, common to both trace families in uniqueness. |
| hμ_t_disj (existence) | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hμ_t_disj (existence): A | source | Every measurable ambient set. |
| hμ_t_disj (existence): MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hμ_t_disj (existence): Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| hμ_x_disj (existence) | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hμ_x_disj (existence): A | source | Every measurable ambient set. |
| hμ_x_disj (existence): MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hμ_x_disj (existence): Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| hμ_ibp (existence) | source | Distributional integration by parts in the indicated coordinate(s). |
| hμ_ibp (existence): ζ | source | All scalar test functions. |
| hμ_ibp (existence): ContDiff ℝ 1 ζ | ruled (docs/SPEC_CHANGES.md, 3 November 2026, D1–D4) | C¹ test; its derivative has no zero fallback here. |
| hμ_ibp (existence): HasCompactSupport ζ | source | Compact ambient support. |
| hμ_ibp (existence): tsupport ζ ⊆ Ω | source | Support lies inside the domain, not merely on a restricted measure. |
| existence: f_a | source | One integrable trace witness on side a, chosen before ζ. |
| existence: f_b | source | One integrable trace witness on side b, chosen before ζ. |
| existence: f_c | source | One integrable trace witness on side c, chosen before ζ. |
| existence: f_d | source | One integrable trace witness on side d, chosen before ζ. |
| existence conclusion: all global tests | source | Distributional integration by parts in the indicated coordinate(s). |
| existence conclusion: all global tests: ζ | source | All scalar test functions. |
| existence conclusion: all global tests: ContDiff ℝ 1 ζ | source | C¹ test; its derivative has no zero fallback here. |
| f_a : ℝ → ℝ | source | Trace representative on side a. |
| f_a' : ℝ → ℝ | source | Competing trace on side a. |
| f_b : ℝ → ℝ | source | Trace representative on side b. |
| f_b' : ℝ → ℝ | source | Competing trace on side b. |
| f_c : ℝ → ℝ | source | Trace representative on side c. |
| f_c' : ℝ → ℝ | source | Competing trace on side c. |
| f_d : ℝ → ℝ | source | Trace representative on side d. |
| f_d' : ℝ → ℝ | source | Competing trace on side d. |
| hfa | source | Integrable on (c,d). |
| hfa' | source | Integrability of the competing trace on the same side. |
| hfb | source | Integrable on (c,d). |
| hfb' | source | Integrability of the competing trace on the same side. |
| hfc | source | Integrable on (a,b). |
| hfc' | source | Integrability of the competing trace on the same side. |
| hfd | source | Integrable on (a,b). |
| hfd' | source | Integrability of the competing trace on the same side. |
| hgreen (uniqueness) | source | Distributional integration by parts in the indicated coordinate(s). |
| hgreen (uniqueness): ζ | source | All scalar test functions. |
| hgreen (uniqueness): ContDiff ℝ 1 ζ | source | C¹ test; its derivative has no zero fallback here. |
| hgreen' (uniqueness) | source | Distributional integration by parts in the indicated coordinate(s). |
| hgreen' (uniqueness): ζ | source | All scalar test functions. |
| hgreen' (uniqueness): ContDiff ℝ 1 ζ | source | C¹ test; its derivative has no zero fallback here. |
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
