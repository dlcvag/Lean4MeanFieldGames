# Fidelity comparison: W1p0-Domination

Audit by codex, 3 December 2026. Independent comparison; no other comparison was read.

## Source premises recorded before inspecting Lean or the challenge

Process disclosure: citation discovery displayed source-key metadata and matching citation lines from this note before the premises were written. The full note and all Lean/challenge declarations were read only after writing the source premises. Thus the requested strict source-before-any-note-text sequence was not completely preserved; this report does not claim otherwise.

Source files were read in `literature/books/foundations/` (this worktree has no `literature/`). Bibliography keys were checked in `bibliography/mfgv10_nn.bib`. Evans PDF extraction was normalized from full-width characters; the exponent convention on printed p. 271 and trace theorem on p. 272 were checked visually.

Kinderlehrer–Stampacchia, Chapter II, §5, pp. 35–37, assumes a bounded connected open domain and real H¹ functions. Definition 5.1 defines nonnegativity on E by H¹ approximation by W^{1,∞} functions nonnegative on E; this is a capacitary notion, not surface-almost-everywhere order for every arbitrary E. Proposition 5.2(ii) passes interior almost-everywhere nonnegativity to this Sobolev order; Proposition 5.3 concerns positive parts above a boundary supremum. Gilbarg–Trudinger (2001 printing), §8.1 p. 179, defines u≤0 on ∂Ω by u⁺∈W₀^{1,2}(Ω). Section 8.10 p. 202 defines inequality on a subset T using approximation away from T. Neither text directly prints the local trace equivalence in the requested generality. Any project corollary must distinguish these definitions and justify its own exponents and localization.

The printed boundary-order definition is not itself the order-ideal theorem: for arbitrary open Ω, u∈W¹,p and v∈W₀¹,p with |u|≤v a.e. should imply u∈W₀¹,p for finite p. A source-independent proof and honest project-lemma labeling are needed. No boundary smoothness or boundedness should be smuggled in. The endpoint p=∞ requires separate scrutiny because smooth functions are not norm dense in W¹,∞.

## Binder and bundle inventory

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
| p : ℝ≥0∞ | typing | Extended exponent encoding. |
| [Fact (1 ≤ p)] | standing | Banach Sobolev range, including 1. |
| Fact.out : 1 ≤ p | standing | Only field of that bundle. |
| hp : p ≠ ⊤ | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. Endpoint fails, as proved below and explained in the note. |
| u : W1p mu Omega p | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. Arbitrary function to be dominated. |
| v : W1p mu Omega p | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. Dominating Sobolev element. |
| hv : v ∈ w1p0Submodule mu Omega p | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. Majorant has zero boundary values in the closure sense. |
| huv : abs(value u) ≤ value v, mu-a.e. in Omega | ruled | Owner decision of 22 November 2026, plan.md §7, project lemmas; independent proof below. Full absolute-value domination, so v is nonnegative a.e. |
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

### Point quantifiers

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| huv: point x | standing | All points outside a mu.restrict Omega null set. |

## Source against note; note against Lean

Gilbarg–Trudinger §8.1 uses the positive-part boundary condition but does not print this full order-ideal theorem. The note accurately labels it a `project-lemma` and says so. Its unverified citation to Heinonen–Kilpeläinen–Martio is explicitly not relied on; I likewise do not treat it as checked evidence. The note and Lean both allow arbitrary open Omega, with no boundedness, boundary regularity, or connectedness. The finite-dimensional/Haar generalization is an actual owner's recorded ruling, not an inference from a comment.

The target in `lean/AnalysisBase/Sobolev/BoundaryInequality.lean` and `Challenges/AnalysisBase/Sobolev/BoundaryInequality.lean` has precisely these binders and conclusion. Its hv is membership in a fixed independently defined closure, not a hidden assertion of the conclusion for all dominated functions. The inequality uses restricted mu a.e. values. It assumes neither u≥0 nor any relation between the gradients; those facts are not silently needed. The conclusion has no existential constant or witness. Approximation sequences in a proof may depend on u,v,Omega,p and mu.

## Independent proof and endpoint

First suppose 0≤u≤v. Approximate v in W¹,p by smooth compactly supported φ_j and set u_j=min(u,φ_j⁺). These are Sobolev functions with support in the compact support of φ_j, strictly inside Omega, so they can be approximated by mollifications supported inside Omega. Positive part is continuous on W¹,p for p<∞, including p=1: its gradient is 1_{u>0}∇u; strong gradient convergence, convergence in measure of values, and the fact ∇u=0 a.e. on {u=0} give strong convergence after truncation. Consequently u_j→min(u,v)=u and closure gives u∈W₀. For signed u, both u⁺ and (−u)⁺ are between 0 and v; subtract them. This uses no global finite-measure assumption, and no weakly compact subsequence in L¹.

Under an orthonormal identification E≃ℝ^d, mu=c dx with c>0 finite. Distributional identities and a.e. order are unchanged by this scalar factor, and for finite p the norm is rescaled by a fixed positive factor. Thus the argument is valid in the ruled setting. In dimension zero the derivative space is zero and the assertion reduces to elementary membership; no division by dimension or finite-dimensional trace fallback occurs.

The endpoint is genuinely false for the closure definition and the note gives the right counterexample. On (−2,2), choose nonnegative v∈C_c∞, crossing the level 1/2 with v'≠0, and set u=min(v,1/2). Then 0≤u≤v and u∈W¹,∞, but u' jumps at a crossing. Uniform essential-sup convergence of continuous derivatives on an open interval is uniform convergence (their differences are continuous); its limit must have a continuous representative. A derivative with a nonzero jump cannot be that limit. Thus u∉W₀¹,∞ while v∈W₀¹,∞. This independently checks why hp cannot be dropped.

## Definitions, vacuity, junk values, and readability

**Bodies: PASS.** `W1p` abbreviates TauCeti's Lp value-gradient jets satisfying the weak derivative identities; `w1p0Submodule` is the closure of the range of `W1p.ofTestFunctionₗ`. **Carriers/types: PASS.** These are full Sobolev classes on the correct restricted measure, not classical functions or a pre-selected approximating family. **Representative independence: PASS.** Lp values are only used a.e., weak gradients are unique a.e. on the open set, and membership is in a norm-closed subspace. **Characterization: PASS.** The closure is exactly the definition of W₀ used by the sources and note, and the order-ideal property is proved rather than built into its definition. **Choice independence: PASS.** Neither the space nor its membership depends on a selected approximation, a pointwise representative, or a Classical.choose fallback.

A nonzero nonnegative smooth bump v on an interval and u=v/2 witness the premises; u=−v/2 also checks the signed version. Empty Omega gives the zero space and causes no contradiction. Tests have both compact support and tsupport contained in Omega, not just compact support relative to a restricted measure. Weak derivative pairings are integrable because the test and its derivative are bounded with compact support and the jets are locally L¹. There is no total classical derivative used as a weak derivative, no division, no improper integral returning zero, and no L∞ duality claim. The inner product on finite-dimensional E serves the gradient representation explicitly authorized in the ruling. The target is the entire domination theorem, not merely its smooth or nonnegative case.

## Mechanical warnings and verification boundary

`python3 tools/mfg.py coherence` was attempted but failed before warning generation: the sandbox denied opening `~/WorkLocal/lean4mfg/memory.lock`. I did not bypass the lock or load the compiled export outside it. Thus no clean compiled-warning result is claimed. The directly inspected project definitions in the statement closure are thin Sobolev interface abbreviations; the expanded upstream spaces are parameterized weak-derivative graph spaces and closures. There is no inspected zero-argument Prop premise hiding a theorem. All relevant integrability is accounted for below. This is a source/signature fidelity audit, not a fresh build or kernel replay. No other comparison was read.

Verification of report format: the repository’s pure comparison-table and verdict validators accepted this file. A read-only whitespace-normalized comparison confirmed all 17 requested production/challenge signatures; `mfg.py preflight` found no problems. These checks do not replace the unavailable coherence run.

Verdict: PASS
The project lemma is accurately scoped and attributed, matches its challenge and implementation, and includes a valid reason and counterexample for excluding infinity.
