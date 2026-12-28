# Fidelity comparison: Scalar-Conservation-Law-Integral-Solution

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

Evans, literature/books/foundations/Evans2010.pdf, §3.4: real scalar conservation law u_t+(F(u))_x=0 on R×(0,infinity), initial datum g on R at t=0. The test identity (4), p.136, is ∫_0^∞∫_R [u v_t+F(u)v_x] dx dt + ∫_R g(x)v(x,0) dx=0 for every smooth compactly supported test function on the CLOSED half-plane. The solution is in L∞, hence measurable and essentially bounded; integrals have their usual Lebesgue meaning, and the initial condition is weak, not pointwise evaluation of u at t=0. Functions differing on null sets represent the same weak solution. Definition on p.136 is exactly the L∞ weak identity above. Smoothness of F in the surrounding classical theory makes F(u) locally integrable for bounded u. Tests must reach the initial boundary; support contained only in the open positive-time half-plane would lose g. Compact support without integrability/measurability of u and g does not by itself make the displayed integrals genuine.

## Comparison and verdict

Verdict: PASS — The definition is the genuine L∞ weak formulation with the correct initial pairing, usable boundary tests, and explicit integrability guards.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Source correspondence / justification |
|---|---|---|
| F : ℝ → ℝ | source | Scalar flux. |
| g : ℝ → ℝ | source | Initial datum. |
| u : ℝ → ℝ → ℝ | source | Candidate solution. |
| IsIntegralSolution.MemLp … ⊤ | source | Measurable and essentially bounded on the open positive-time half-plane. |
| IsIntegralSolution.v : ℝ×ℝ → ℝ | source | Every test function; its off-half-plane values do not enter the identity. |
| IsIntegralSolution.ContDiffOn ℝ 1 v {t≥0} | ruled | plan.md section 14: equivalent C¹ test class by extension and mollification; proof in the semantic checks. |
| IsIntegralSolution.IsCompact (closure {t≥0 ∧ v≠0}) | source | Compact support on the CLOSED half-plane, allowing tests at the initial boundary. |
| IsIntegralSolution.IntegrableOn (u v_t+F(u) v_x) {t>0} | source | The source Lebesgue integral must exist; explicitly prevents junk zero. |
| IsIntegralSolution.Integrable (g v(·,0)) | source | The initial pairing must also exist. |
| IsIntegralSolution.p : ℝ×ℝ in space-time integral | source | Integration over t>0 with product Lebesgue measure. |
| IsIntegralSolution.s : ℝ in time derivative | typing | Dummy argument defining the partial derivative v_t. |
| IsIntegralSolution.y : ℝ in space derivative | typing | Dummy argument defining the partial derivative v_x. |
| IsIntegralSolution.x : ℝ in initial integral | source | All spatial points at time zero. |
| IsIntegralSolution.p in support, domain and MemLp functions | typing | Dummy product coordinate; the sets are exactly the indicated half-planes. |

## Source against note; note against Lean

The body in lean/PDEBase/Spec/Hyperbolic/ConservationLaw.lean was read, not inferred from the generated type-only listing. It is the conjunction of `MemLp` at exponent infinity and the two integrability clauses and integral identity for every admissible v. These are exactly the Statement's clauses. The sign of the initial term is positive, the two partial derivatives apply to the test rather than u, the bulk region is t>0, and the trace is v(x,0). The phrase initial condition is a weak initial condition; no assertion evaluates u(x,0) or requires it pointwise equal g.

## Test-class equivalence and integrability

The source uses smooth tests up to the closed boundary. A compactly supported C¹ function on that half-plane has a C¹ extension across t=0 (for example the standard linear combination of reflected values matching its first normal derivative), then compactly supported smooth approximations converge in C¹ on a common compact set. For the source's continuous flux, u∈L∞ makes F(u) locally integrable, and g has locally integrable initial pairings. Uniform convergence of tests and first derivatives therefore passes the weak identity to the C¹ test class. Conversely, smooth tests are C¹. This justifies the section 14 equivalent test formulation; it neither removes boundary tests nor enlarges the weak solutions.

The definition also makes sense for arbitrary F whenever its test pairings are integrable, as explicitly required. It does not infer integrability from an arbitrary flux. The individual integrability clauses are substantive parts of the solution predicate, not hypotheses that assume the PDE in disguise. For pathological F, requiring smooth pairings already forces local integrability of F(u): choose a smooth compact test locally equal to the spatial coordinate (v_x=1,v_t=0), and use u∈L∞ for the other term. Likewise tests equal to one near a boundary compact set force local integrability of g. Thus the density argument is not relying on Lean's default integrals for unsupported cases.

## Separate definition verdicts

- Body: PASS. It encodes exactly bounded weak solution plus meaningful pairings, with the correct sign and initial boundary term.
- Carrier/type: PASS. Actual functions represent L∞ elements through `MemLp` on restricted product volume; essential rather than pointwise boundedness is correct. The curried notation matches u(x,t).
- Independence of representatives: PASS. If u is changed on a bulk null set and g on a spatial null set, MemLp, both integrability assertions and the identities are unchanged; F(u) changes only where u changes, regardless of regularity of F. Values at t≤0 are not observed by the solution predicate.
- Characterization: PASS. It quantifies over every admissible test and includes tests nonzero at t=0, so it characterizes the weak equation WITH its weak initial datum. It is not merely compatible with the PDE, and does not include an entropy condition by accident.
- Arbitrary choice: PASS. No Classical.choose or arbitrary inverse occurs. Both integrals are protected by integrability. At each bulk point t>0, the closed half-plane is a neighborhood, so ContDiffOn gives ordinary differentiability there and both `deriv`s are genuine. No derivative at the potentially ill-behaved t=0 extension is used.

Nonvacuity: F=g=u=0 satisfies the definition. More generally constant states with the matching constant initial data satisfy it by integration by parts. Compact closure of the nonzero support on the closed half-plane gives the intended boundary-test class; merely restricting ambient measure would not do this, but that is not what this definition does. There are no project structures or additional bundle fields. Its full body, including these clauses, is expanded in the inventory. No division, dual representation or weak-convergence claim occurs.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.
