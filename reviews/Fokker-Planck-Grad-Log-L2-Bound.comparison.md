# Fidelity comparison — Fokker-Planck-Grad-Log-L2-Bound

Auditor: codex (OpenAI), 2026-11-24.

## Source reconstruction (written before reading the note body, Lean or challenge)

Citation checked: `GPV` in `bibliography/mfgv10_nn.bib` is Gomes–Pimentel–Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016). The local source is `literature/books/GomesPimentelVoskanyan2016.pdf`. Chapter 4, pp. 35–37, sets the spatial domain to the standard unit torus R^d/Z^d with its unit-volume Lebesgue measure. Time is [0,T]; b(x,t) is a smooth periodic vector field and m is a smooth solution of m_t + div(bm) = Δm, with m(x,0)=m₀(x). The chapter initially assumes smooth nonnegative probability initial density, and (except when proving positivity) positive smooth solutions. All spatial and temporal variables are universally quantified on this cylinder.

Source: Corollary 4.6, p. 37, formula (4.10). Universally quantify smooth positive m solving (4.2), smooth b, initial data m₀=m(·,0) of mass one, and γ>0 with m₀(x)>γ for every x. There are C>0 universal and Cγ>0 depending only on γ such that ∫₀ᵀ∫|D log m|² ≤ C∫₀ᵀ∫|b|² + Cγ. The constants do not depend on the solution, drift, final time, or dimension. The proof integrates (4.8), uses log m₀≥log γ and Jensen at T. Neither space-time integrability nor the differential inequality is an independent mathematical assumption: smoothness and positivity on the compact cylinder give integrability, and Proposition 4.5 gives the inequality.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `γ : ℝ` | source | Lower bound parameter in Corollary 4.6. |
| `hγ : 0 < γ` | source | Strictly positive initial lower bound. |
| Existential `C : ℝ`, placed after γ | ruled | the decision of 22 November 2026 in plan.md section 7, “Restricted statements and project lemmas”: the Statement explicitly permits gamma-dependence and Fidelity explicitly contrasts the source's universal C. This is only the disclosed parameterwise version. |
| `0 < C` | source | Positive multiplicative constant. |
| Existential `Cγ : ℝ`, placed after γ | source | The additive constant may depend on γ. |
| `0 < Cγ` | source | Positive additive constant in the source. |
| `d : ℕ` | ruled | plan.md section 14: explicit Euclidean/periodic setting; d=0 is harmless as checked below. |
| `T : ℝ` | standing | Fixed finite time horizon in Chapter 4. |
| `0 < T` | standing | Nondegenerate time interval; unique endpoint within-derivatives. |
| `m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | standing | The scalar density, with irrelevant total extension away from the cylinder. |
| `b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)` | standing | The concrete finite-dimensional drift of (4.2). |
| `m₀ : EuclideanSpace ℝ (Fin d) → ℝ` | source | Initial density from (4.3). |
| Joint `ContDiffOn ℝ 1 m (univ ×ˢ Icc 0 T)` | ruled | plan.md section 14; the sufficient concrete-calculus regularity is checked by the proof sketch below. |
| `∀ t ∈ Icc 0 T, ContDiff ℝ 2 (m(·,t))` | ruled | plan.md section 14; two spatial derivatives suffice for the entropy identity. |
| `∀ t ∈ Icc 0 T, IsPeriodic (m(·,t))` | standing | The density is defined on the standard unit torus. |
| `∀ x, ∀ t ∈ Icc 0 T, 0<m(x,t)` | source | Explicit positivity in Corollary 4.6. |
| Joint `ContDiffOn ℝ 1 b (univ ×ˢ Icc 0 T)` | ruled | plan.md section 14; first derivatives suffice, as checked below. |
| `∀ t ∈ Icc 0 T, IsPeriodic (b(·,t))` | standing | The drift is a torus vector field. |
| `∀ x, ∀ t ∈ Icc 0 T`, the displayed FP equation | source | Precisely (4.2) with diffusion coefficient one and the correct drift sign. |
| `∀ x, m(x,0)=m₀(x)` | source | Initial condition (4.3). |
| `∫ x in euclideanCell d, m₀(x)=1` | source | Unit initial mass, essential for the Jensen bound at T. |
| `∀ x, γ<m₀(x)` | source | The strict lower bound printed in Corollary 4.6. |
| Spatial point `x` in pointwise hypotheses | source | Every spatial point, not merely almost every point. |
| Time `t : ℝ` in the hypotheses | source | Every time in the source cylinder. |
| Membership `t ∈ Icc 0 T` | source | Restricts the universally quantified time to the full closed interval. |
| `t` in the two time integrals | typing | Dummy integration variable in the source space-time integrals. |
| Coordinate `i : Fin d` | typing | Standard finite-coordinate divergence/Laplacian representation. |
| `s : ℝ` in derivative and entropy-functional lambdas | typing | Bound time argument; it adds no mathematical hypothesis. |
| `y : EuclideanSpace ℝ (Fin d)` in spatial derivative lambdas | typing | Bound spatial derivative argument; it adds no mathematical hypothesis. |
| `IsPeriodic`: integer-vector binder `k : Fin d → ℤ` | standing | Periodicity under every lattice translation. |
| `IsPeriodic`: evaluation binder `x` | standing | Lattice invariance holds everywhere. |
| `IsPeriodic`: implicit dimension `d : ℕ` | typing | The dimension already supplied to the theorem; no extra assumption. |
| `IsPeriodic`: universe parameter for its codomain | typing | Allows either the scalar or vector codomain; no mathematical restriction. |
| `IsPeriodic`: implicit codomain type `E` | typing | Instantiated by ℝ or EuclideanSpace ℝ (Fin d), as appropriate. |
| `IsPeriodic`: function argument `f : EuclideanSpace ℝ (Fin d) → E` | typing | The scalar or vector slice already listed; there are no proof fields. |
| `IsPeriodic`: coordinate binder `i : Fin d` in the lattice-vector embedding | typing | Converts the ith integer coordinate to a real coordinate. |
| `partialDeriv`: implicit dimension `d : ℕ` | typing | The theorem’s existing Euclidean dimension. |
| `partialDeriv`: index `i : Fin d` | typing | Selects the corresponding unit coordinate vector. |
| `partialDeriv`: function `f : EuclideanSpace ℝ (Fin d) → ℝ` | typing | The function whose derivative is evaluated; hm/hmx/hb supply its needed differentiability. |
| `partialDeriv`: point `x : EuclideanSpace ℝ (Fin d)` | typing | Evaluation point in `fderiv ℝ f x (EuclideanSpace.single i 1)`. |
| `euclideanCell`: dimension `d : ℕ` | typing | The theorem’s existing dimension fixes the unit fundamental cell. |
| `euclideanCell`: point binder `x : EuclideanSpace ℝ (Fin d)` | typing | A point in the set comprehension defining the half-open cell. |
| `euclideanCell`: coordinate binder `i : Fin d` | typing | Requires 0<xᵢ≤1 for every coordinate. |

No project-defined hypothesis bundle is used. `SmoothPeriodic` is not an argument of this theorem; its smoothness field is therefore not an implicit premise. The project definitions actually present are `IsPeriodic`, `partialDeriv` and `euclideanCell`, whose meanings are examined below.

## Source versus note and note versus Lean

The note's Statement, challenge `Challenges/PDEBase/FokkerPlanck/EntropyDissipation.lean:131`, and production declaration `lean/PDEBase/FokkerPlanck/EntropyDissipation.lean:1054` agree on every PDE hypothesis, strict positivity, unit mass, lower bound, norm, power and integral. The resulting estimate is global in time; there is no missing supremum or unquantified solution. The interval integral 0..T has the positive orientation because T>0.

There is one real loss of source uniformity, explicitly disclosed. GPV distinguishes a universal C from Cγ. The formal and human Statements quantify γ before both constants, so both witnesses may depend on γ; neither may depend on d,T,m,b,m₀. The Fidelity section expressly says that the source's C is independent of γ. I accept this as the explicitly restricted parameterwise version under plan.md §7: the Statement itself names the permitted dependence, the Statement is true, and Fidelity explains precisely how it proves less. This pass does **not** certify the full uniform-in-γ version of Corollary 4.6 or make it count as full source coverage. To expose the full theorem in a future statement, move `∃ C > 0` before the universal γ binder. A stronger value inside the proof alone does not change the audited signature.

The loss is logically substantive: the numerical family Eγ(R)=R/γ, B(R)=R for 0<γ<1 satisfies Eγ(R)≤C(γ)B(R)+D(γ) with C(γ)=1/γ and D(γ)=1, but no fixed finite C works for every γ and R with any finite D(γ). Choose γ with 1/γ>C and then arbitrarily large R. This is a countermodel to interchange of the quantifiers, not a counterexample to the true FP estimate.

## Independent proof sketch and constants

The entropy identity is valid at the stated lower regularity: φ(m) has continuous within-time derivative on the compact cylinder, spatial integration by parts only requires C² m slices and C¹ b, and periodic boundary faces cancel. For φ=log, it gives F′=∫|D log m|²−∫b·D log m. Young's inequality implies F′≥(1/2)G−(1/2)B, where G=∫|D log m|² and B=∫|b|². All three functions of time are genuinely integrable. The mass-conservation calculation yields ∫m(T)=1. Since log z≤z−1, F(T)≤0; and m₀>γ gives F(0)≥log γ. Integrating yields ∫G≤∫B−2log γ. Thus, for example, C=2 and Cγ=2(|log γ|+1) satisfy the stated inequality. This also independently validates the concrete C¹/C² generalization under plan.md §14 and shows that no derivative, entropy estimate or Jensen conclusion is an assumed hypothesis. The chosen C can actually be universal, while the audited conclusion only requires parameterwise existence.

## Definitions, vacuity, junk values, and readability

`IsPeriodic` is exactly f(x+k)=f(x) for all integer vectors and all points, not an approximation or a theorem packaged as a premise. Its carrier is ordinary scalar/vector Euclidean functions; no equivalence class or chosen representative is involved. `partialDeriv` applies `fderiv` to the corresponding unit vector and therefore characterizes the ordinary coordinate derivative under the explicit C¹/C² assumptions. `euclideanCell` has coordinates in (0,1], ordinary Euclidean Lebesgue measure, and volume one. Its integral agrees with the torus integral for the periodic lifts, independently of the fundamental-cell representative. These definitions use no arbitrary chosen inverse, fallback witness or unproved fixed `Prop`.

The closed cell × [0,T] is compact. Joint C¹ regularity makes m, b and Dm continuous there, and strict positivity gives a positive minimum for m. Thus D log m=Dm/m is a genuine gradient and its squared norm is continuous and bounded on the whole compact cylinder. All spatial and time integrals are finite and genuinely integrable. T>0 makes the within-time derivatives unique at both endpoints. No differentiation fallback, log-zero value, zero denominator or nonintegrable Bochner integral is used. m₀ inherits continuity and periodicity from the initial equality, so no separate integrability hypothesis is missing.

For every 0<γ<1 the constant solution m=m₀=1, b=0 satisfies the hypotheses. For γ≥1 they are inconsistent with unit mass, exactly as in the printed source; this harmless branch is explicit, not the reason the meaningful range succeeds. In dimension zero spatial gradients and the drift vanish, the PDE is m_t=0, and the result holds. All quantities have their ordinary scalar PDE meanings. None of the compact-support, L∞ duality or weak L¹ subsequence traps applies; the vector drift lives in a specified finite-dimensional Euclidean space.

## Mechanical warnings and scope

The read-only `python3 tools/mfg.py coherence` run on 2026-11-24 emitted no target-specific warning and no zero-argument `Prop` warning for this statement. It failed on stale generated book/status editions and warned about unrelated GPSM task states; its remaining upstream-note count is project-wide. No other comparison was read before this comparison was written. This audit did not rebuild Lean or record an approval.

Verdict: PASS — The disclosed parameterwise version satisfies plan.md §7's restricted-statement rule, and its note and Lean agree. This is not a pass for the source's stronger gamma-independent multiplicative constant; the full source inventory must remain open for that uniformity.
