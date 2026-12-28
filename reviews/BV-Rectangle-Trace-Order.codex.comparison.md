# Fidelity comparison: BV-Rectangle-Trace-Order

## Source premises (recorded first)

Source premises reconstructed before reading the note body, its Lean or challenge. Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, with bibliography key `almadehRankingMeanFieldPlanning2026` checked in `bibliography/mfgv10_nn.bib`. Standing conventions at lines 898–900: U is bounded and open in real Euclidean space; for traces its boundary is Lipschitz, surface measure is Hausdorff measure, and normals point outward. Functions and traces are identified almost everywhere. BV means L¹ with finite distributional derivative measure, not pointwise variation. The application has Ω=(0,T)×(0,1), T>0.

Proposition 3.21, lines 1318–1332: the approximate solutions and their BV limit satisfy spatial trace inequalities; its proof derives ψ(t,x)≥−Cx a.e. and takes the trace at x=0, with the symmetric upper bound at x=1. This invokes order preservation of BV traces. Evans–Gariepy §5.3, Theorem 5.7, printed p.208, identifies the trace almost everywhere by interior averaged absolute error. Consequently an a.e. lower or upper bound in an interior collar passes to the adjacent trace. The paper does not print a general four-side constant-collar theorem.

## Verdict and scope

Verdict: PASS

The note and both Lean declarations give four separate implications: a bound near one side gives the bound on that side. They do not require inequalities at all four sides simultaneously. The positive collar may vary from side to side. The continuous comparison function generalizes the paper’s affine barrier −Cx; that generalization is disclosed and justified below under plan.md section 14. References: `lean/AnalysisBase/BoundedVariation/RectangleTraceSlices.lean:691` and `:854`; `Challenges/AnalysisBase/BoundedVariation/RectangleTraceSlices.lean:63` and `:95`.

## Source → note → Lean; independent proof sketch

The source-premise discussion above first singled out constant bounds. For the actual continuous g, uniformly continuous restriction to the compact rectangle gives uniform convergence of its normal strip averages to its boundary values. This extends the same source trace argument to the note’s comparison functions, and covers the application g(t,x)=−Cx.

Fix a side and one width δ witnessing its collar inequality. For 0<h<min(δ, side length), Fubini makes the a.e. inequality of f and g an a.e. inequality of their normal averages. The averages of f converge in L¹ to the given trace, by the strip-average characterization; those of g converge uniformly to its side restriction. The positive cone of L¹ is closed (or take an a.e.-convergent subsequence of the strong L¹ limits), so the boundary inequality holds a.e. For upper bounds reverse the inequality, or apply the lower argument to −f and −g. Reflection and coordinate interchange give all four sides. These arguments require no differentiability of g, and supply the proof of the generalization rather than assuming the application’s variational equation.

The actual min/max collars lie inside Ω and are nonempty because hab,hcd and δ>0 are strict. Clipping allows δ larger than the side length and does not impose an extra smallness hypothesis. The lower/upper targets agree with the note on each inequality sign and evaluation point. No common width, convergence rate, positive margin or universal bound is asserted; any width witnessing that side’s premise suffices. The trace is already fixed before δ is chosen.

## Vacuity, junk values, definitions and weak-target tests

For f(t,x)=x on the unit square, g=0 yields the sharp lower spatial trace at c, and g=1 yields the sharp upper trace at d. Taking g=f for any smooth f gives equality on every side. Thus the result is not merely an implication with an impossible Green premise. All Green integrals are genuine: L¹ f and traces multiply bounded C¹ tests and derivatives, while finite concentrated Jordan parts see bounded tests on the closure. g is bounded/integrable on K. The auxiliary averaging argument only divides by positive widths, and Fubini handles exceptional slices without pointwise assumptions.

A.e. boundary conclusions cannot be strengthened to all points: changing a trace representative at a single point preserves all hypotheses. The theorem correctly avoids that trap. No project bundle appears in these target types; the challenge imports only Mathlib. The support, scalar-duality and L¹-compactness traps do not arise: the proof only takes a subsequence of a sequence already converging strongly in L¹. This proves precisely a general order-preservation component used by Proposition 3.21, not the paper’s entire trace-attainment result or its temporal boundary conditions.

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
| f | source | Integrable function with its trace representation. |
| g | ruled (plan.md section 14, The setting; proof sketch below) | Continuous comparison function generalizing the affine barrier in the printed proof. |
| μ_t | source | Time derivative measure. |
| μ_x | source | Spatial derivative measure. |
| hf | source | Integrable f on Ω. |
| hg : ContinuousOn g K | ruled (plan.md section 14, The setting; proof sketch below) | Compact uniform continuity is sufficient; no derivatives of g are required. |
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
| lower side a: δ | ruled (plan.md section 14, The setting; proof sketch below) | Existential collar width; may differ for every side and bound. |
| lower side a: δ > 0 | standing | A real interior neighborhood, not the empty zero-width collar. |
| lower side a: a.e. collar inequality | ruled (plan.md section 14, The setting; proof sketch below) | g≤f for lower, f≤g for upper, on the min/max-clipped collar. |
| lower side a: z | source | Almost every point under restricted planar volume. |
| lower side a: tangential point | source | Almost every x or t on that side in the conclusion. |
| lower side b: δ | ruled (plan.md section 14, The setting; proof sketch below) | Existential collar width; may differ for every side and bound. |
| lower side b: δ > 0 | standing | A real interior neighborhood, not the empty zero-width collar. |
| lower side b: a.e. collar inequality | ruled (plan.md section 14, The setting; proof sketch below) | g≤f for lower, f≤g for upper, on the min/max-clipped collar. |
| lower side b: z | source | Almost every point under restricted planar volume. |
| lower side b: tangential point | source | Almost every x or t on that side in the conclusion. |
| lower side c: δ | ruled (plan.md section 14, The setting; proof sketch below) | Existential collar width; may differ for every side and bound. |
| lower side c: δ > 0 | standing | A real interior neighborhood, not the empty zero-width collar. |
| lower side c: a.e. collar inequality | ruled (plan.md section 14, The setting; proof sketch below) | g≤f for lower, f≤g for upper, on the min/max-clipped collar. |
| lower side c: z | source | Almost every point under restricted planar volume. |
| lower side c: tangential point | source | Almost every x or t on that side in the conclusion. |
| lower side d: δ | ruled (plan.md section 14, The setting; proof sketch below) | Existential collar width; may differ for every side and bound. |
| lower side d: δ > 0 | standing | A real interior neighborhood, not the empty zero-width collar. |
| lower side d: a.e. collar inequality | ruled (plan.md section 14, The setting; proof sketch below) | g≤f for lower, f≤g for upper, on the min/max-clipped collar. |
| lower side d: z | source | Almost every point under restricted planar volume. |
| lower side d: tangential point | source | Almost every x or t on that side in the conclusion. |
| upper side a: δ | ruled (plan.md section 14, The setting; proof sketch below) | Existential collar width; may differ for every side and bound. |
| upper side a: δ > 0 | standing | A real interior neighborhood, not the empty zero-width collar. |
| upper side a: a.e. collar inequality | ruled (plan.md section 14, The setting; proof sketch below) | g≤f for lower, f≤g for upper, on the min/max-clipped collar. |
| upper side a: z | source | Almost every point under restricted planar volume. |
| upper side a: tangential point | source | Almost every x or t on that side in the conclusion. |
| upper side b: δ | ruled (plan.md section 14, The setting; proof sketch below) | Existential collar width; may differ for every side and bound. |
| upper side b: δ > 0 | standing | A real interior neighborhood, not the empty zero-width collar. |
| upper side b: a.e. collar inequality | ruled (plan.md section 14, The setting; proof sketch below) | g≤f for lower, f≤g for upper, on the min/max-clipped collar. |
| upper side b: z | source | Almost every point under restricted planar volume. |
| upper side b: tangential point | source | Almost every x or t on that side in the conclusion. |
| upper side c: δ | ruled (plan.md section 14, The setting; proof sketch below) | Existential collar width; may differ for every side and bound. |
| upper side c: δ > 0 | standing | A real interior neighborhood, not the empty zero-width collar. |
| upper side c: a.e. collar inequality | ruled (plan.md section 14, The setting; proof sketch below) | g≤f for lower, f≤g for upper, on the min/max-clipped collar. |
| upper side c: z | source | Almost every point under restricted planar volume. |
| upper side c: tangential point | source | Almost every x or t on that side in the conclusion. |
| upper side d: δ | ruled (plan.md section 14, The setting; proof sketch below) | Existential collar width; may differ for every side and bound. |
| upper side d: δ > 0 | standing | A real interior neighborhood, not the empty zero-width collar. |
| upper side d: a.e. collar inequality | ruled (plan.md section 14, The setting; proof sketch below) | g≤f for lower, f≤g for upper, on the min/max-clipped collar. |
| upper side d: z | source | Almost every point under restricted planar volume. |
| upper side d: tangential point | source | Almost every x or t on that side in the conclusion. |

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
