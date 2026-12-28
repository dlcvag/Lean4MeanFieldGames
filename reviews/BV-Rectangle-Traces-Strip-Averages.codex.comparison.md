# Fidelity comparison: BV-Rectangle-Traces-Strip-Averages

## Source premises (recorded first)

Source premises reconstructed before reading the note body, its Lean or challenge. Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, with bibliography key `almadehRankingMeanFieldPlanning2026` checked in `bibliography/mfgv10_nn.bib`. Standing conventions at lines 898–900: U is bounded and open in real Euclidean space; for traces its boundary is Lipschitz, surface measure is Hausdorff measure, and normals point outward. Functions and traces are identified almost everywhere. BV means L¹ with finite distributional derivative measure, not pointwise variation. The application has Ω=(0,T)×(0,1), T>0.

Proposition 3.21, lines 1318–1332, takes the spatial trace as an interior limit; it does not print a four-side strip-average theorem. Evans–Gariepy §5.3, Theorem 5.6 proof, printed pp.207–208, defines normal averages ε⁻¹∫₀^ε f(y′,γ(y′)+t)dt and controls their L¹ distance to Tf by variation in a shrinking collar. For each fixed BV function on a rectangle, this yields L¹ convergence of each side’s strip averages as positive widths decrease to zero. The averaging width is positive and eventually smaller than the relevant side length; this is not convergence of arbitrary individual exceptional slices.

## Verdict and scope

Verdict: PASS

The note expressly distinguishes the characterization from the application’s brief trace-limit step. Evans–Gariepy §5.3, proof of Theorem 5.6, pp.207–208, supplies the normal averages and shrinking-collar estimate. The formal statement gives all four L¹ limits, with correct left/right orientation and side measures. References: `lean/AnalysisBase/BoundedVariation/RectangleTraceSlices.lean:355`; `Challenges/AnalysisBase/BoundedVariation/RectangleTraceSlices.lean:30`.

## Source → note → Lean; independent proof sketch

Given L¹ f, finite concentrated measures, and the Green identities, restrict tests to C¹_c(Ω). The boundary terms vanish, yielding the actual distributional derivative measures, hence f is BV by the representation characterization. Thus replacing a BV hypothesis with these data is an equivalent formulation, not an extra structural restriction. The traces are identified by the global Green formula.

For side a let A_h(x)=h⁻¹∫_a^{a+h}f(t,x)dt, with 0<h<b−a. Testing Green with smooth approximations to a normal ramp times a tangential compact smooth test gives the bound of the L¹ trace error by the time derivative’s variation on a shrinking interior collar (one may enlarge the collar slightly for smoothing). Supremizing over such tangential tests gives the L¹ error: this uses the norm of an integrable function detected by bounded tests, not an identification of (L∞)*. The finite measure of these collars tends to zero because their intersection in Ω is empty and there is no boundary mass. Reflection gives side b, and interchanging coordinates gives c,d. This is also the flat-boundary specialization of the cited book proof.

The four fixed traces depend on Ω and the a.e. class of f, not on h. There is no asserted convergence rate or uniformity across all BV functions. h can eventually be restricted below both positive side lengths. This theorem does not assert that every exceptional slice converges or is integrable.

## Vacuity, junk values, definitions and weak-target tests

On the unit square with f(t,x)=t, the a and b averages are h/2 and 1−h/2, while the c and d averages equal t. All four assertions have their expected traces. For each sufficiently small positive h, Fubini applied to the integrable strip restriction makes the inner integral genuine for a.e. tangential point and makes A_h integrable. Exceptional slices may receive Lean’s zero value, but form a null set and cannot alter eLpNorm. Any values of f outside Ω affect only widths irrelevant to the limit, and boundary slices are null for these integrals.

Division at h=0 is excluded by 𝓝[>]0, so 1/0=0 is not used. The filter is nontrivial. The extended L¹ norm has no ∞→0 coercion and is infinite for a non-a.e.-measurable function in the pinned Mathlib definition. Changing f on a planar null set changes each average only on a tangential null set by Fubini, giving representative independence. The Green hypotheses are ordinary mathematics: f and traces are L¹, tests and derivatives bounded on the compact closure, and concentrated finite Jordan parts integrate all such tests. There are no project-defined bundles or hidden fields in this statement (its challenge imports only Mathlib).

This proves the advertised normal-average characterization, with all four sides. It is not weak convergence of traces under BV weak-* convergence, which the paper correctly warns is false.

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
| f | source | Integrable interior function. |
| μ_t | source | Finite time derivative measure. |
| μ_x | source | Finite spatial derivative measure. |
| hf | source | L¹(Ω), including a.e. measurability. |
| hμ_t_disj | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hμ_t_disj: A | source | Every measurable ambient set. |
| hμ_t_disj: MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hμ_t_disj: Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| hμ_x_disj | standing | Zero extension of an interior derivative measure to the plane; forbids arbitrary boundary/exterior mass. |
| hμ_x_disj: A | source | Every measurable ambient set. |
| hμ_x_disj: MeasurableSet A | standing | Borel sets are the signed measure domain. |
| hμ_x_disj: Disjoint A Ω | standing | Condition identifying sets outside the open domain. |
| f_a : ℝ → ℝ | source | Trace representative on side a. |
| f_b : ℝ → ℝ | source | Trace representative on side b. |
| f_c : ℝ → ℝ | source | Trace representative on side c. |
| f_d : ℝ → ℝ | source | Trace representative on side d. |
| hfa | source | Integrable on (c,d). |
| hfb | source | Integrable on (c,d). |
| hfc | source | Integrable on (a,b). |
| hfd | source | Integrable on (a,b). |
| hgreen | source | Distributional integration by parts in the indicated coordinate(s). |
| hgreen: ζ | source | All scalar test functions. |
| hgreen: ContDiff ℝ 1 ζ | source | C¹ test; its derivative has no zero fallback here. |
| side a: h : ℝ | source | Normal averaging width; limit through positive h. |
| side a: limit filter 𝓝[>] 0 | source | Excludes zero and negative widths and is nontrivial. |
| side b: h : ℝ | source | Normal averaging width; limit through positive h. |
| side b: limit filter 𝓝[>] 0 | source | Excludes zero and negative widths and is nontrivial. |
| side c: h : ℝ | source | Normal averaging width; limit through positive h. |
| side c: limit filter 𝓝[>] 0 | source | Excludes zero and negative widths and is nontrivial. |
| side d: h : ℝ | source | Normal averaging width; limit through positive h. |
| side d: limit filter 𝓝[>] 0 | source | Excludes zero and negative widths and is nontrivial. |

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
