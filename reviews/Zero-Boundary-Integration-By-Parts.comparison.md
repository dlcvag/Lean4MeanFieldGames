# Fidelity comparison: Zero-Boundary-Integration-By-Parts

Audit by codex, 3 December 2026. Independent comparison; no other comparison was read.

## Source premises recorded before inspecting Lean or the challenge

Process disclosure: citation discovery displayed source-key metadata and matching citation lines from this note before the premises were written. The full note and all Lean/challenge declarations were read only after writing the source premises. Thus the requested strict source-before-any-note-text sequence was not completely preserved; this report does not claim otherwise.

Source files were read in `literature/books/foundations/` (this worktree has no `literature/`). Bibliography keys were checked in `bibliography/mfgv10_nn.bib`. Evans PDF extraction was normalized from full-width characters; the exponent convention on printed p. 271 and trace theorem on p. 272 were checked visually.

Evans (2010), Appendix C.2, Theorems 2–3, p. 712: on a bounded sufficiently regular open U, for real u,v ∈ C¹(cl U), each coordinate i satisfies ∫U (∂ᵢu)v = −∫U u∂ᵢv + ∫∂U uvνᵢ. For C² functions Green's first identity is ∫U Du·Dv = −∫U uΔv + ∫∂U u∂νv. Zero boundary values eliminate the boundary term. The functions are universally quantified and there are no free constants. These printed formulas are classical, not formulas for arbitrary junk values of a total derivative or a nonintegrable integral. Gilbarg–Trudinger §7.3, pp. 149–150, defines weak derivatives by this identity for every compactly supported smooth test function; derivatives are locally integrable and determined almost everywhere. Extension to a W₀¹,¹ function and a bounded Lipschitz multiplier on a bounded domain needs a density and integrability argument, not an extra boundary term.

## Binder and bundle inventory

The ambient rows apply to all three targets. Item labels distinguish binders that occur in only one target; no bound on Omega is present in items 1 or 3.

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| E : Type* | ruled | docs/SPEC_CHANGES.md, 25 November 2026 owner decision on the setting of the TauCeti Sobolev spaces. |
| [MeasurableSpace E] | typing | BorelSpace below fixes its measurable sets. |
| [NormedAddCommGroup E] | ruled | docs/SPEC_CHANGES.md, 25 November 2026 owner decision on the setting of the TauCeti Sobolev spaces. |
| [InnerProductSpace ℝ E] | ruled | docs/SPEC_CHANGES.md, 25 November 2026 owner decision on the setting of the TauCeti Sobolev spaces. |
| [FiniteDimensional ℝ E] | ruled | docs/SPEC_CHANGES.md, 25 November 2026 owner decision on the setting of the TauCeti Sobolev spaces. |
| [BorelSpace E] | typing | Compatibility of the measurable structure with the topology. |
| mu : Measure E | ruled | docs/SPEC_CHANGES.md, 25 November 2026 owner decision on the setting of the TauCeti Sobolev spaces. |
| [mu.IsAddHaarMeasure] | ruled | docs/SPEC_CHANGES.md, 25 November 2026 owner decision on the setting of the TauCeti Sobolev spaces. Nonzero, translation invariant and finite on compact sets; not an arbitrary weight. |
| Omega : Opens E | source | Arbitrary open domain. |
| Omega.isOpen | source | The bundled openness proof. |
| v : W1p mu Omega 1 (items 1–2) | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. Real W¹,¹ function. |
| hv : v ∈ w1p0Submodule mu Omega 1 (item 1) | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. Zero boundary condition in the norm-closure sense. |
| g : E → ℝ (items 1–2) | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. Globally defined multiplier. |
| K : NNReal (items 1–2) | typing | Witness of the finite Lipschitz bound. |
| hg : LipschitzWith K g (items 1–2) | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. Gives a genuine directional derivative a.e. and its uniform bound. |
| M : ℝ (items 1–2) | typing | Witness of boundedness; hgM implies M≥0. |
| hgM : ∀ x, abs(g x) ≤ M (items 1–2) | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. Globally bounded multiplier. |
| e : E (items 1–2) | source | Arbitrary direction; coordinates in the classical formula extend by linearity. |
| hb : IsBounded Omega (item 2 only) | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. Boundedness for the continuous-zero-boundary membership argument. |
| f : E → ℝ (item 2) | typing | Ambient representative; only values on the closure matter. |
| hf : ContinuousOn f (closure Omega) (item 2) | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. Continuity on the closure, with no differentiability assumption on f. |
| hf0 : ∀ x∈frontier Omega, f x=0 (item 2) | source | Classical zero boundary values. |
| hvf : value v =ᵐ[mu.restrict Omega] f (item 2) | typing | f actually represents the given Sobolev class. |
| u : Wkp mu Omega 2 2 (item 3) | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. First 2 is p; second 2 is order k. |
| hu : firstOrder 1 u ∈ w1p0Submodule mu Omega 2 (item 3) | source | The function, not its gradient, has the zero Dirichlet condition. |
| Fact (1≤1), including out (items 1–2) | typing | Fixed exponent lower-bound instance. |
| Fact (1≤2), including out (item 3) | typing | Fixed exponent lower-bound instance. |
| W1p jet value in Lp | standing | Real-valued almost-everywhere class on mu restricted to Omega. |
| W1p jet gradient in Lp | standing | E-valued weak gradient; finite-dimensional complete target. |
| W1p membership: weak derivative identities | standing | Every test function and every direction, not an arbitrary gradient. |
| Weak derivative: completeness of target | typing | ℝ and the finite-dimensional derivative spaces are complete. |
| Weak derivative: locally integrable value | standing | Follows from Lp on each compact set. |
| Weak derivative: locally integrable derivative | standing | Follows from gradient Lp on each compact set. |
| Weak derivative: arbitrary direction | standing | Directional distributional derivative in every direction. |
| Weak derivative: arbitrary test φ | standing | The integration identity holds for all C_c∞ tests inside Omega. |
| TestFunction.toFun | typing | Scalar function underlying a test. |
| TestFunction.contDiff' | standing | Smoothness. |
| TestFunction.hasCompactSupport' | standing | Compact ambient support. |
| TestFunction.tsupport_subset' | standing | Topological support is contained in Omega. |
| w1p0Submodule carrier | standing | A closed subspace of W1p. |
| w1p0Submodule membership | standing | Closure in the full Sobolev norm of the range of C_c∞(Omega) jets. |
| Wkp order-two field: lower-order W1p value | standing | Value and first derivative, each L². |
| Wkp order-two field: derivative of the gradient | standing | An L² field of continuous linear maps E→E. |
| Wkp order-two membership: weak derivative graph | standing | The added field is the distributional derivative of the gradient, tested in every direction. |
| SobolevStage.Space | typing | Deterministically constructed carrier at each order, not an arbitrary external hypothesis. |
| SobolevStage.normedAddCommGroup | typing | Induced normed group instance. |
| SobolevStage.normedSpace | typing | Induced real normed-space instance. |
| SobolevStage.completeSpace | typing | Completeness of the closed derivative graph. |
| SobolevStage.iteratedGradientL | typing | The continuous projection to the constructed highest derivative, not a freely chosen map. |

### Point quantifiers

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| hgM: point x | typing | The global bound holds at every point of E. |
| hf0: point x | source | Each boundary point; no a.e. relaxation of continuous zero values. |
| hf0: x∈frontier Omega | source | Restricts the zero-value assertion to the boundary. |
| hvf: point x | standing | The representative identity holds mu-almost-everywhere inside Omega. |
| Integral variables x (all three conclusions) | typing | Bound integration variables over Omega, not extra function parameters. |

## Source against note; note against Lean

Evans's formula is classical and has a boundary term on a regular domain. The note correctly identifies items 1–2 as project consequences, explicitly removes regularity of Omega, and uses zero boundary membership in place of a surface integral. It does not claim those two items are a verbatim Evans theorem. Its reference to Ladyzhenskaya–Ural'tseva is expressly unverified and not used as source evidence. Item 3 is a weak Green identity; the note ultimately calls it a derivation from the weak Hessian, not a quote from a numbered Gilbarg–Trudinger result. The broad Chapter 8 reference is contextual, not evidence of a particular theorem number. The `project-lemma` tag is appropriate for all three.

All three full signatures in `lean/AnalysisBase/Sobolev/ZeroBoundaryParts.lean` agree with `Challenges/AnalysisBase/Sobolev/ZeroBoundaryParts.lean` and the three numbered Statement items. The multiplier is globally Lipschitz and bounded in items 1–2. Only item 2 assumes bounded Omega. Item 3 uses p=2 and order=2, and `firstOrder 1 u` is the W¹,² projection of u, not a first derivative assigned a zero boundary condition. `iteratedGradient 1 u` is its weak Hessian; `LinearMap.trace ℝ E` is the finite-dimensional trace. Every integral is over mu restricted to Omega, with the expected minus sign. No constant or witness appears in a conclusion; the input bounds K,M can be arbitrary valid bounds for g and impose no extra dependence on v or u.

## Independent proofs and integrability checks

1. For fixed e, Rademacher gives differentiability of g a.e. for mu=c dx, with |∂ₑg|≤K‖e‖. On a test function φ∈C_c∞(Omega), integrate by parts in direction e on the whole ambient space; its support lies strictly inside Omega so there is no boundary term. The two functionals extend continuously in the W¹,¹ norm: their absolute values are bounded by K‖e‖‖v‖₁ and M‖e‖‖∇v‖₁. Density in W₀¹,¹ gives the identity. This argument works on unbounded Omega as well. Both integrands are measurable and absolutely integrable, so Lean's integral-zero convention cannot make the identity spuriously true.

2. If f is continuous on cl Omega and zero on the frontier, bounded Omega makes cl Omega compact. The sets {|f|≥ε} in Omega are compact and stay inside Omega. Truncate v towards zero, v_ε=(v−ε)⁺−(−v−ε)⁺. It has compact support inside Omega and belongs to W₀¹,¹ by interior mollification. The values converge in L¹; the gradient error is supported where |v|≤ε and tends to zero, since ∇v=0 a.e. on {v=0}. Thus v_ε→v in W¹,¹ and v∈W₀¹,¹. Apply item 1. No smoothness of the frontier is needed, and the compactness argument explains exactly the boundedness binder.

3. The weak Hessian identity for a test φ gives ∫⟨∇φ,∇u⟩=−∫φ tr(D²u). Here ∇u∈L² and tr(D²u)∈L²: trace is a bounded linear map on the finite-dimensional matrix space. Approximate the W¹,² projection of u by tests in W¹,² and pass to the limit on both sides by Cauchy–Schwarz. The left limit is ∫‖∇u‖²; the right limit is −∫uΔu. Both are absolutely integrable, without any finite-volume assumption on Omega. This does not assume C² differentiability of a representative of u. It applies in dimension zero too, where the zero-dimensional derivative and trace are genuinely zero.

The owner-approved Haar setting preserves these proofs: an orthonormal identification sends mu to c dx, c>0 finite. Both sides of each identity acquire the same factor c, and the Lp topology and null sets are unchanged. This provides the mathematical justification as well as the recorded ruling.

## Definition checks, vacuity, and known traps

**Bodies: PASS.** `W1p` is the weak derivative graph in Lp jets; `w1p0Submodule` is exactly the norm closure of test-function jets. `Wkp ... 2 2` is built by adjoining to a W¹,² element an L² weak derivative of its gradient, not a list of unconstrained derivatives. Inspection of `Wkp/Basic.lean` confirms `firstOrder 1` retains the original function and `iteratedGradient 1` is the Hessian. **Carriers/types: PASS.** Real scalars and finite-dimensional complete derivative spaces match the formulation. **Representative independence: PASS.** All weak derivatives and values are Lp classes and all integrals respect a.e. equality. **Characterization: PASS.** The weak graph identities and true interior test closure characterize the advertised Sobolev classes; zero trace on an irregular boundary is not silently substituted for membership. **Choice independence: PASS.** The data are classes fixed by weak derivative uniqueness; choosing an Lp representative does not change the identities.

The note explicitly discloses `lineDeriv`'s zero value where the directional derivative fails to exist. For Lipschitz g the exceptional set is mu-null for every fixed e, so this fallback does not affect the integral. This is not a claim that an arbitrary `fderiv` gives a weak derivative. The bounded derivative estimates and L¹/L² membership above rule out nonintegrable junk integrals. No reciprocal can vanish here. No L∞-duality identification or L¹ weak-compactness argument is used. TestFunction has the `tsupport_subset'` field in addition to compact support, as required.

Nonzero test bumps on an interval witness W₀¹,¹ and W²,²∩W₀¹,²; g(x)=sin x is a nonconstant globally bounded Lipschitz multiplier. For item 2 take a smooth interior bump as f and its Sobolev class as v. Item 3 on a nonconstant bump has positive energy, so it is not merely a zero=zero assertion. Empty Omega and e=0 are legitimate degenerate cases, not the only cases admitted by the hypotheses. The exact exponents 1 and 2 serve the L¹–L∞ and L²–L² pairings; these are explicitly scoped project identities rather than a claim to cover every Hölder-conjugate variant.

All hypotheses are readable as ordinary Sobolev, measure, and multiplier conditions. The targets are the three identities claimed in the note, including their nonsmooth and irregular-domain cases, not merely preliminary test-function formulas.

## Mechanical warnings and verification boundary

`python3 tools/mfg.py coherence` was attempted but failed before warning generation: the sandbox denied opening `~/WorkLocal/lean4mfg/memory.lock`. I did not bypass the lock or load the compiled export outside it. Thus no clean compiled-warning result is claimed. The directly inspected project definitions in the statement closure are thin Sobolev interface abbreviations; the expanded upstream spaces are parameterized weak-derivative graph spaces and closures. There is no inspected zero-argument Prop premise hiding a theorem. All relevant integrability is accounted for below. This is a source/signature fidelity audit, not a fresh build or kernel replay. No other comparison was read.

Verification of report format: the repository’s pure comparison-table and verdict validators accepted this file. A read-only whitespace-normalized comparison confirmed all 17 requested production/challenge signatures; `mfg.py preflight` found no problems. These checks do not replace the unavailable coherence run.

Verdict: PASS
All three weak integration-by-parts statements match the note, with sufficient integrability and genuine weak derivatives; the project-lemma scope and approved ambient generalization are explicit.
