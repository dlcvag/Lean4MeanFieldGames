# Fidelity comparison: BV-Rectangle-Derivatives-Weak-Convergence

## Source premises (recorded first)

Source premises reconstructed before reading the note body, its Lean or challenge. Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, with bibliography key `almadehRankingMeanFieldPlanning2026` checked in `bibliography/mfgv10_nn.bib`. Standing conventions at lines 898–900: U is bounded and open in real Euclidean space; for traces its boundary is Lipschitz, surface measure is Hausdorff measure, and normals point outward. Functions and traces are identified almost everywhere. BV means L¹ with finite distributional derivative measure, not pointwise variation. The application has Ω=(0,T)×(0,1), T>0.

Theorem 3.7, lines 928–941: for every BV sequence with uniformly bounded L¹ norm and derivative total variation, there exist a subsequence and a BV limit, with strong L¹ convergence and weak-* convergence of derivative measures. Corollary 3.20 applies this. Once strong L¹ convergence to a BV limit is supplied, the entire sequence of derivatives converges on compactly supported continuous tests inside U, by distributional integration by parts and a uniform variation bound. Tests touching the boundary are not covered: Appendix A, lines 1502–1536, explicitly contains a boundary correction for zero-trace approximants.

## Verdict and scope

Verdict: PASS

The note correctly separates derivative convergence from subsequence extraction and supplies the limit measures as hypotheses. The actual theorem proves BV membership of the limit as well as both weak-* limits and the Jordan integrability claims. References: `lean/AnalysisBase/BoundedVariation/RectangleDerivative.lean:421`; `Challenges/AnalysisBase/BoundedVariation/RectangleDerivative.lean:100`.

## Source → note → Lean; independent proof sketch

Strong L¹ convergence and one integrable approximant make f_lim integrable. For each unit C¹ field, the divergence pairing converges, giving V(f_lim)≤sup_k V(f_k)<∞ by taking the supremum. Distributional integration by parts gives convergence of each derivative pairing for C¹_c(Ω). For ζ∈C_c(Ω), mollify within a compact interior neighborhood. The error is bounded by the uniform total variations times the uniform test error, uniformly in k; the limit measure is finite too. An ε/3 argument gives the two claimed limits. This justifies the whole-sequence derivative conclusion without any subsequence theorem for L¹-bounded sequences.

The premise list does not separately bound the L¹ norms: strong L¹ convergence bounds them eventually, and the finitely many early terms are integrable, so the full source BV bound follows. Conversely, the target does not claim to extract strong L¹ convergence from hvar alone. The planar restriction and given-limit formulation are explicitly admitted by plan.md section 7. Arbitrary endpoints include the harmless empty domain.

## Vacuity, junk values, readability and weak-target tests

Crucial pinned-definition check: `Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:92` sets eLpNorm to ∞ when the function is not a.e. strongly measurable. Thus hL1 eventually gives eLpNorm(f_k−f_lim)<1, hence an integrable difference, and f_lim=f_k−(f_k−f_lim) is integrable. This is also the argument in `RectangleDerivative.lean:168`. There is no unmeasurable-limit loophole and no toReal(∞)=0 conversion. All smooth bulk pairings are consequently integrable; all continuous compact tests are integrable for finite Jordan parts.

For example f_k(t,x)=t+sin((k+1)t)/(k+1)² on the unit square converges strongly with uniformly bounded variation; the time densities converge against every required test. The witnesses ν_t,ν_x are fixed before ζ and uniquely determined by the a.e. limit and domain. No convergence rate or universal constant is asserted. The test restriction matters: boundary-concentrating derivatives need not converge against arbitrary continuous tests on the closed rectangle, as the paper’s Appendix A explains. This theorem uses actual interior topological support. It makes no false weak compactness assertion for bounded L¹ sets and no duality claim about L∞.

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
| f : ℕ → ℝ × ℝ → ℝ | source | Whole sequence, starting at zero is a harmless index convention. |
| f_lim | source | Given strong L¹ limit. |
| μ_t | source | Derivative measure sequence or limit measure in the indicated coordinate. |
| μ_x | source | Derivative measure sequence or limit measure in the indicated coordinate. |
| ν_t | source | Derivative measure sequence or limit measure in the indicated coordinate. |
| ν_x | source | Derivative measure sequence or limit measure in the indicated coordinate. |
| hf | source | Every approximant is BV. |
| hf: k | source | All natural indices. |
| hvar | source | Uniform variation bound; its supremum is finite. |
| hvar: k | source | Supremum over all indices. |
| hL1 | ruled (plan.md section 7, Restricted statements and project lemmas) | The L¹ convergence portion of the source compactness conclusion is supplied, explicitly disclosed. |
| hL1: k | source | Whole-sequence convergence atTop. |
| hμ_t_disj | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hμ_t_disj: k : ℕ | source | Every sequence member. |
| hμ_t_disj: A | source | Every measurable ambient set. |
| hμ_t_disj: MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hμ_t_disj: Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| hμ_x_disj | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hμ_x_disj: k : ℕ | source | Every sequence member. |
| hμ_x_disj: A | source | Every measurable ambient set. |
| hμ_x_disj: MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hμ_x_disj: Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| hμ_ibp | source | Distributional integration by parts in the indicated coordinate(s). |
| hμ_ibp: k : ℕ | source | All approximants. |
| hμ_ibp: ζ | source | All scalar test functions. |
| hμ_ibp: ContDiff ℝ 1 ζ | ruled (docs/SPEC_CHANGES.md, 3 November 2026, D1–D4) | C¹ test; its derivative has no zero fallback here. |
| hμ_ibp: HasCompactSupport ζ | source | Compact ambient support. |
| hμ_ibp: tsupport ζ ⊆ Ω | source | Support lies inside the domain, not merely on a restricted measure. |
| hν_t_disj | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hν_t_disj: A | source | Every measurable ambient set. |
| hν_t_disj: MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hν_t_disj: Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| hν_x_disj | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hν_x_disj: A | source | Every measurable ambient set. |
| hν_x_disj: MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hν_x_disj: Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| hν_ibp | source | Distributional integration by parts in the indicated coordinate(s). |
| hν_ibp: ζ | source | All scalar test functions. |
| hν_ibp: ContDiff ℝ 1 ζ | ruled (docs/SPEC_CHANGES.md, 3 November 2026, D1–D4) | C¹ test; its derivative has no zero fallback here. |
| hν_ibp: HasCompactSupport ζ | source | Compact ambient support. |
| hν_ibp: tsupport ζ ⊆ Ω | source | Support lies inside the domain, not merely on a restricted measure. |
| ζ | source | Fixed arbitrary continuous compact interior test. |
| hζ | source | Continuous ζ. |
| hζc | source | HasCompactSupport ζ. |
| hζs | source | tsupport ζ ⊆ Ω. |
| conclusion: k | source | Integrability for every member and convergence along the entire sequence. |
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
