# Fidelity comparison: BV-Rectangle-Traces-C1

## Source premises (recorded first)

Source premises reconstructed before reading the note body, its Lean or challenge. Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, with bibliography key `almadehRankingMeanFieldPlanning2026` checked in `bibliography/mfgv10_nn.bib`. Standing conventions at lines 898–900: U is bounded and open in real Euclidean space; for traces its boundary is Lipschitz, surface measure is Hausdorff measure, and normals point outward. Functions and traces are identified almost everywhere. BV means L¹ with finite distributional derivative measure, not pointwise variation. The application has Ω=(0,T)×(0,1), T>0.

Theorem 3.5 and Definition 3.6, lines 910–927: every BV function on a bounded Lipschitz domain has an L¹ boundary trace characterized by Gauss–Green for every globally C¹ test. Evans–Gariepy §5.3, Theorem 5.7 and its remark, printed p.208, say that for f∈BV(U)∩C(Ū), Tf=f restricted to the boundary almost everywhere. Thus every C¹ function on the closed rectangle has its ordinary side values as traces. Those values depend only on f on the closure, not its arbitrary extension outside.

## Verdict and scope

Verdict: PASS

The paper uses the trace of its smooth reference potential implicitly; the note says that it does not print this separate statement. The cited trace source does print the stronger identification for continuous BV functions: Evans–Gariepy Theorem 5.7 and its remark, p.208. Thus this is a disclosed C¹ rectangle corollary of a printed source result, with a direct independent derivation below, not an unsupported attribution of a new theorem to the paper. References: `lean/AnalysisBase/BoundedVariation/RectangleTrace/Traces.lean:369`; `Challenges/AnalysisBase/BoundedVariation/RectangleTrace.lean:118`.

## Source → note → Lean; independent proof sketch

A nondegenerate closed rectangle has unique differentiability within it, including at its sides and corners. C¹ regularity on K gives continuous f and continuous fderivWithin on K; compactness makes f and both partials integrable on Ω. Coordinatewise classical integration by parts identifies the density measures and the usual side values, and the W¹,¹ variation estimate yields BV membership. Any alternative Green representation restricts on interior-supported tests to the same derivative measures; derivative uniqueness and then trace uniqueness give the four a.e. boundary identities.

No extension of f outside K is required by the note or Lean. Values of f outside K do not determine its within derivative. The restriction to C¹ is explicit in the title and Statement; it does not claim all continuous-BV functions have classical derivatives. The density witnesses are defined from f and K before the test ζ and before competing measures/traces are quantified. There is no arbitrary choice of boundary values or universal constant.

## Vacuity, junk values, definitions and weak-target tests

For f(t,x)=tx on the unit square, the canonical traces are (0,x,0,t), and both alternative-representation premises and the Green formulas are genuinely satisfiable. hab,hcd rule out a degenerate K where within derivatives would be ambiguous. `UniqueDiffOn` plus hf eliminates the junk/choice ambiguity of `fderivWithin`. The resulting partials are continuous on K and integrable on Ω, so both density measures use the genuine withDensityᵥ branch, not its zero fallback. These facts are also visible in the proof at `RectangleTrace/Traces.lean:424`.

Although the target’s canonical Green identities do not separately return integrability, compact continuity of f, its partials and every C¹ test gives every bulk, density and boundary integral. Alternative Jordan terms are integrable because their measures are finite and concentrated on Ω, and all trace factors are L¹ on their sides. A.e. identification is the correct conclusion; arbitrary corner representatives are not equated. This theorem is the advertised smooth identification, not a substitute for BV trace existence. No compact-support confusion or endpoint-exponent omission occurs.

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
| f | source | Function on the plane, regularity required only on K. |
| hf : ContDiffOn ℝ 1 f K | ruled (plan.md section 7, Restricted statements and project lemmas) | Disclosed C¹ case of the continuous-BV trace identification printed in Evans–Gariepy. |
| Ω let binding | typing | Open rectangle. |
| K let binding | typing | Closed rectangle. |
| f_t let binding | typing | Time derivative within K. |
| f_x let binding | typing | Space derivative within K. |
| μ_t₀ let binding | typing | Integrable time-density measure. |
| μ_x₀ let binding | typing | Integrable space-density measure. |
| canonical Green conclusion | source | Distributional integration by parts in the indicated coordinate(s). |
| canonical Green conclusion: ζ | source | All scalar test functions. |
| canonical Green conclusion: ContDiff ℝ 1 ζ | source | C¹ test; its derivative has no zero fallback here. |
| identification: μ_t | source | Any alternative derivative measure in a Green formula. |
| identification: μ_x | source | Any alternative derivative measure in a Green formula. |
| f_a : ℝ → ℝ | source | Trace representative on side a. |
| f_b : ℝ → ℝ | source | Trace representative on side b. |
| f_c : ℝ → ℝ | source | Trace representative on side c. |
| f_d : ℝ → ℝ | source | Trace representative on side d. |
| hfa | source | Integrable on (c,d). |
| hfb | source | Integrable on (c,d). |
| hfc | source | Integrable on (a,b). |
| hfd | source | Integrable on (a,b). |
| identification: paired concentration | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| identification: paired concentration: A | source | Every measurable ambient set. |
| identification: paired concentration: MeasurableSet A | standing | Borel sets are the signed measure domain. |
| identification: paired concentration: Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| identification: Green premise | source | Distributional integration by parts in the indicated coordinate(s). |
| identification: Green premise: ζ | source | All scalar test functions. |
| identification: Green premise: ContDiff ℝ 1 ζ | source | C¹ test; its derivative has no zero fallback here. |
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
