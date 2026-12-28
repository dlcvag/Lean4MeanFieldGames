# Fidelity comparison: Subsolution-Integral-Identity

Auditor: codex. Date: 2026-12-12.

## Source premises and quantifiers

Source reconstructed before opening the target Lean or challenge: `literature/books/GomesPimentelVoskanyan2016.pdf`, (3.27), p. 27, and Lemma 3.17, p. 30. Space is the unit torus, u≥0 is a classical subsolution −u_t+|Du|^γ/γ+V≤Δu, and φ is any increasing C² real function. For each time the printed inequality is −d/dt∫φ(u)+∫[φ′(u)|Du|^γ+φ″(u)|Du|²]≤∫|V|φ′(u). No convexity of φ is required. Multiplication of (3.27) by nonnegative φ′ and periodic integration by parts instead gives coefficient 1/γ on the first gradient term. The printed coefficient is therefore suspect independently of the formalization. No existential constant or terminal-data bound enters this identity.

## Comparison and verdict

Verdict: PASS

The note accurately states the corrected inequality and a refutation of the printed coefficient. The correction is recorded in `paper_registry/misprints/GomesPimentelVoskanyan2016.md`, row 3, and finding `GPV-3-17-FACTOR` in `paper_registry/GomesPimentelVoskanyan2016.toml`. The `GPV` bibliography entry matches the inspected local book. Both the printed hypothesis (3.27) and Lemma 3.17 were checked, including the short proof and the use of a coefficient c_γ in the following proposition. Nothing in the source absorbs 1/γ into the definition of the gradient norm.

The handwritten Statement and the current Lean agree: `lean/PDEBase/HamiltonJacobi/SubsolutionIntegralIdentity.lean:223` proves both derivative existence and the inequality, and line 468 refutes the printed inequality under the full time-interval hypotheses. These signatures agree with `Challenges/PDEBase/HamiltonJacobi/SubsolutionIntegralIdentity.lean:36` and line 73. The changed refutation is documented in `docs/SPEC_CHANGES.md`, 12 December 2026. I checked the actual negated quantified statement, not just its docstring or its name.

## Binder and hypothesis table

Rows marked “both” apply to the corrected theorem and independently to the quantified formula inside the refutation. The refutation fixes d=1 rather than quantifying over d. No project structure bundles hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| corrected theorem `d : ℕ` | standing |
| refutation's fixed dimension 1 | ruled (plan.md section 14, concrete counterexample; independently checked below) |
| `T : ℝ`, both | standing |
| `γ : ℝ`, both | standing |
| `hT : 0 < T`, or the corresponding arrow in the refutation | standing |
| corrected theorem `hγ : 0 < γ` | ruled (plan.md section 14, extension below the superlinear range; proof below) |
| refutation hypothesis `1 < γ` | standing |
| `φ : ℝ → ℝ`, both | source |
| `hφ : ContDiff ℝ 2 φ`, or corresponding arrow | source |
| `hφ_mono : Monotone φ`, or corresponding arrow | source |
| `u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ`, both | source |
| `hu : ContDiff ℝ 2 u`, or corresponding arrow, on ambient space | ruled (plan.md section 7, Restricted statements and project lemmas; ambient C² formulation disclosed) |
| `hu_per`, periodicity of spatial slices, both | standing |
| its time binder and membership in [0,T], both | standing |
| `hu_nonneg`, u≥0 on the slab, both | source |
| its time binder and membership in [0,T], both | source |
| its universal spatial binder x, both | source |
| `V`, real space-time potential, both | source |
| `hV_cont`, continuity on [0,T]×R^d, both | standing |
| `hsub`, the differential inequality with coefficient 1/γ, both | source |
| its time binder and membership in (0,T), both | source |
| its universal spatial binder x, both | source |
| Laplacian coordinate summation binder i, both | typing |
| evaluation time `t : ℝ`, both | source |
| `ht : t ∈ Ioo 0 T`, or corresponding membership arrow | source |
| `IsPeriodic` dimension and target type parameters | typing |
| `IsPeriodic` function parameter | standing |
| expanded periodicity: lattice vector k | standing |
| expanded periodicity: x and f(x+k)=f(x) | standing |
| `partialDeriv` dimension parameter | typing |
| `partialDeriv` coordinate index i, function f and evaluation x | typing |
| `euclideanCell` dimension parameter | typing |
| expanded cell: x, coordinate i and 0<x_i≤1 | standing |
| integral and derivative dummy variables s,x,y | typing |

The lemma's classical interpretation supplies the regularity of u and V; the project does not claim a result for arbitrary merely measurable potentials. The note explicitly states its ambient C² convention, the larger range γ>0, and the interior-time interpretation. The monotone reading of “increasing” is harmless: the proof requires only φ′≥0, and the counterexample uses the strictly increasing identity function anyway.

## Independent proof and counterexample

Fix t∈(0,T). On a compact time neighborhood of t and the closed fundamental cell, the derivatives of φ(u) are continuous and bounded. Differentiation under the integral yields

`d/dt ∫φ(u)=∫φ′(u)u_t`.

Because φ′≥0, multiplying the subsolution inequality preserves its direction. Periodic integration by parts gives

`∫φ′(u)Δu = −∫φ″(u)|Du|²`.

Move this term to the left and use −Vφ′(u)≤abs(V)φ′(u). The result has exactly 1/γ multiplying φ′(u)|Du|^γ. This proof requires no convexity of φ and never needs φ″≥0. It works for every γ>0: the Hamiltonian factor is well defined and continuous, and no derivative of the power of |Du| is taken. Thus the extension from the book's superlinear context is justified under `plan.md` §14 in the same concrete PDE setting. Allowing V(t,x) agrees with the lemma's own right side, even though (3.27) abbreviates it as V(x). Spatial periodicity of V is unnecessary because integration by parts differentiates u and φ′(u), not V. The result covers in particular the periodic source case.

The refutation has the form `¬ ∀ T γ φ u V, hypotheses → ∀ t∈(0,T), printed_inequality`. Its hypotheses include the subsolution inequality for every point and every interior time. Take

- T=1, γ=2, φ(r)=r;
- u(t,x)=6+5sin(2πx), independent of t;
- V(t,x)=−20π²sin(2πx)−50π²cos²(2πx).

Then u≥1, u and V are smooth and periodic, u_t=0, u_x=10πcos(2πx), and u_xx=−20π²sin(2πx). Consequently `(1/2)|u_x|²+V=u_xx` at every time, including the entire required interval. At t=1/2 the time derivative of ∫u is zero, φ′=1 and φ″=0. The printed left side is 100π²∫_0^1cos²(2πx)dx=50π², whereas

`∫abs(V) ≤ 20π²+50π²∫cos²(2πx) = 45π²`.

Thus the printed inequality is false with all source premises satisfied. This independently verifies the witness now used in the Lean proof, including the essential whole-interval requirement. No arbitrary constant or witness dependence occurs in the corrected conclusion. The refutation uses a single fully specified witness, so it establishes a genuine negation, not a request to assume the printed assertion false.

## Definitions and failure-mode checks

Definition bodies: PASS. `partialDeriv` in `lean/AnalysisBase/Spec/Domains/Torus.lean:31` is the ordinary coordinate derivative through `fderiv`; its double sum here is the coordinate Laplacian. `IsPeriodic` at line 27 and `euclideanCell` at line 43 mean full integer-periodicity and (0,1]^d. Carrier/type: PASS. Space-time arguments are consistently time-first, and the operator norm of the scalar differential is the Euclidean gradient norm. Representative independence: PASS; these are genuine C² functions, and periodic lifts give the same torus integrals. Characterization: PASS; the subsolution premise is the source PDE itself, not an assumed version of the desired integrated inequality. Arbitrary choice: PASS; no chosen representative or default derivative is used to obtain a conclusion.

Vacuity: u≡a≥0 and V≡0 satisfy the hypotheses for every allowed γ and increasing C² φ; the conclusion is 0≤0. The sine witness gives a nonconstant, strictly positive example satisfying the PDE with equality. For d=0 the Laplacian and gradient terms vanish and the corrected result is the ordinary scalar chain rule, so that included case introduces no contradiction.

Junk values: u and φ are C², making all first and second derivatives genuine. The theorem explicitly concludes `HasDerivAt` for the integrated function before asserting the derivative inequality. Every integrand is continuous on the compact cell closure, including the real power for γ>0, so its Bochner integral is finite. γ>0 excludes division by zero. No convexity assumption is hidden in the φ″ term, and no endpoint derivative at a singleton or non-open time interval is asserted.

Readability: all conditions have direct classical PDE meanings. The note is explicit that this is the corrected lemma, and that its counterexample refutes the printed formula. The target retains the integrated gradient terms and derivative existence; it is not a weak lemma substituted for the advertised result. The disclosed ambient C² model is acceptable under the restricted-statements rule in `plan.md` §7. Known traps: no unsupported compact-support boundary condition, no L∞ duality assertion, no unspecified vector target, and no inference of weak compactness from an L¹ bound.

Mechanical check: the read-only `disguised_theorems` detector in `tools/coherence.py` reports no warning for either declaration in the existing export. Their current source closures contain only `IsPeriodic`, its proved helper, `partialDeriv` and `euclideanCell`, besides the target itself. The closed proposition `gpv_lemma_3_17_printed_false` is a proved theorem, not a zero-argument Prop definition being assumed. No build, record mutation, or fresh kernel replay was performed.

Validation: `mfg.py audit-form` accepts this comparison. No other system's comparison was read, no expected-verdict fixture was opened, and no audit record was written.
