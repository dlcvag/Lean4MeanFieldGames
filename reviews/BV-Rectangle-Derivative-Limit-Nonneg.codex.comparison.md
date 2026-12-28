# Fidelity comparison: BV-Rectangle-Derivative-Limit-Nonneg

## Source premises (recorded first)

Source premises reconstructed before reading the note body, its Lean or challenge. Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, with bibliography key `almadehRankingMeanFieldPlanning2026` checked in `bibliography/mfgv10_nn.bib`. Standing conventions at lines 898–900: U is bounded and open in real Euclidean space; for traces its boundary is Lipschitz, surface measure is Hausdorff measure, and normals point outward. Functions and traces are identified almost everywhere. BV means L¹ with finite distributional derivative measure, not pointwise variation. The application has Ω=(0,T)×(0,1), T>0.

Corollary 3.20, lines 1305–1312: under the paper’s structural assumptions and exponent relation, approximate variational solutions have a BV subsequential limit ψ, strong L¹ convergence and weak-* derivative convergence. Every approximant satisfies ψ_x^ε+φ_x^0≥0 a.e.; the fixed background density φ_x^0 is integrable. For every nonnegative compactly supported continuous test, positivity passes through the measure limit, yielding D_xψ+φ_x^0 dx≥0. The positivity step itself needs neither the variational equation nor zero traces once those convergence and positivity premises are supplied. No uniform positivity margin is asserted.

## Verdict and scope

Verdict: PASS

The note isolates exactly the positivity-passage step in Corollary 3.20 and discloses its general background density and measure-valued approximants. It states both setwise positivity and test positivity, which Lean proves with the requisite integrability. References: `lean/AnalysisBase/BoundedVariation/RectangleDerivative.lean:562`; `Challenges/AnalysisBase/BoundedVariation/RectangleDerivative.lean:161`.

## Source → note → Lean; independent proof sketch

For a nonnegative ζ∈C_c(Ω), weak convergence of spatial derivative pairings and the fixed finite term ∫ζg pass μ_x^k+g dx≥0 to ν_x+g dx≥0 on tests. A finite signed Radon measure positive on every nonnegative compact interior test has zero negative part inside Ω, by regularity and continuous approximation to a compact set of negative mass. Concentration of both ν_x and g dx supplies zero mass outside Ω, so positivity holds on every Borel set A. Restricting an integrable density to A∩Ω preserves integrability.

This proof works for arbitrary g∈L¹ and arbitrary BV approximants: it never uses the Hamiltonian assumptions, the variational equation, zero trace, or a sign of g. These paper hypotheses produce the supplied convergence/positivity premises, and are not lost assumptions of this isolated measure lemma. This is the general-measure extension permitted by plan.md section 14, with the paper application as its identified use. Taking g=φ_x⁰ and using the W¹,¹ density identification recovers the printed step.

## Vacuity, junk values, readability and weak-target tests

On the unit square, f_k=f_lim=x, μ_x^k=ν_x=volume restricted to Ω and g=−1 satisfy the shifted-measure inequality with equality; hence g is not inadvertently required to be nonnegative. Zero functions and nonnegative integrable g give another witness. The pinned eLpNorm is ∞ on non-a.e.-measurable functions, so hL1 and one BV approximant force f_lim∈L¹. The limit distributional identity therefore uses genuine integrals. The density’s withDensityᵥ fallback is excluded by hg. Every conclusion explicitly includes its integral’s existence, including signed Jordan tests. No division occurs.

All measures and the density are fixed before the universally quantified A and ζ; no test-dependent witness or positivity constant is introduced. Empty Ω forces the measures and density restriction to zero. This is the positivity component of the source, not a replacement for its compactness/existence theorem. Interior tsupport is required, and neither L∞ duality nor weak compactness of bounded L¹ sets is used.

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
| f : ℕ → ℝ × ℝ → ℝ | source | BV approximating sequence. |
| f_lim | source | Given L¹ limit. |
| g | ruled (plan.md section 14, The setting; proof sketch below) | Any fixed integrable background density, generalizing the paper’s φ_x⁰. |
| μ_x | source | Sequence of spatial derivative measures. |
| ν_x | source | Spatial derivative measure of the limit. |
| hf | source | BV membership of every f_k. |
| hf: k | source | Every approximant. |
| hvar | source | Finite supremum of variations. |
| hvar: k | source | Every index in the supremum. |
| hL1 | ruled (plan.md section 7, Restricted statements and project lemmas) | Given strong L¹ convergence; extraction is expressly out of scope. |
| hL1: k | source | Whole-sequence limit. |
| hg | ruled (plan.md section 14, The setting; proof sketch below) | Integrable background replaces the application’s smooth fixed density. |
| hμ_x_disj | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hμ_x_disj: k : ℕ | source | Every sequence member. |
| hμ_x_disj: A | source | Every measurable ambient set. |
| hμ_x_disj: MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hμ_x_disj: Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| hμ_x_ibp | source | Distributional integration by parts in the indicated coordinate(s). |
| hμ_x_ibp: k : ℕ | source | All approximants. |
| hμ_x_ibp: ζ | source | All scalar test functions. |
| hμ_x_ibp: ContDiff ℝ 1 ζ | ruled (docs/SPEC_CHANGES.md, 3 November 2026, D1–D4) | C¹ test; its derivative has no zero fallback here. |
| hμ_x_ibp: HasCompactSupport ζ | source | Compact ambient support. |
| hμ_x_ibp: tsupport ζ ⊆ Ω | source | Support lies inside the domain, not merely on a restricted measure. |
| hν_x_disj | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hν_x_disj: A | source | Every measurable ambient set. |
| hν_x_disj: MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hν_x_disj: Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| hν_x_ibp | source | Distributional integration by parts in the indicated coordinate(s). |
| hν_x_ibp: ζ | source | All scalar test functions. |
| hν_x_ibp: ContDiff ℝ 1 ζ | ruled (docs/SPEC_CHANGES.md, 3 November 2026, D1–D4) | C¹ test; its derivative has no zero fallback here. |
| hν_x_ibp: HasCompactSupport ζ | source | Compact ambient support. |
| hν_x_ibp: tsupport ζ ⊆ Ω | source | Support lies inside the domain, not merely on a restricted measure. |
| hnonneg | source | Every shifted approximating derivative is a nonnegative measure. |
| hnonneg: k | source | All approximants. |
| hnonneg: A | source | Every ambient Borel set. |
| hnonneg: MeasurableSet A | standing | The setwise measure formulation. |
| conclusion: A | source | All ambient Borel sets, not only Ω. |
| conclusion: MeasurableSet A | standing | Domain of genuine measure evaluation. |
| conclusion: ζ | source | All continuous compactly supported interior tests. |
| conclusion: Continuous ζ | source | Continuous test. |
| conclusion: HasCompactSupport ζ | source | Compact test. |
| conclusion: tsupport ζ ⊆ Ω | source | Interior support. |
| conclusion: ∀z, 0 ≤ ζ z | source | Nonnegative test for positivity. |
| conclusion: z in nonnegativity premise | source | Every ambient point; outside support the test is zero. |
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
