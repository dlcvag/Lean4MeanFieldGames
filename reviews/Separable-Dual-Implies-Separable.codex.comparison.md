# Fidelity comparison: Separable-Dual-Implies-Separable

Auditor: codex. Date: 2026-11-23.

## Source reconstruction, recorded before note and Lean inspection

Brezis (2011), Theorem 3.26, printed p.73: universally quantify a real Banach space E. If its continuous dual E′ is separable for the operator norm topology, then E is separable for its norm topology. Separability means existence of a countable dense subset (definition immediately before Proposition 3.25). No reflexivity or finite dimensionality is required. The proof chooses norm-nearly-maximizing vectors x_n for a countable norm-dense family f_n in E′ and proves that their rational span is dense using Hahn–Banach. Its existence witness may depend on E and the dense dual family; no universal countable set is asserted. Remark 19 explicitly denies the converse, citing L¹ and L∞.

Source checked directly in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` resolves to the 2011 book. Only citation metadata was inspected before this reconstruction; no note body, project Lean, challenge, or other comparison was read.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| Universe `u_1` | typing | Size parameter only. |
| `E : Type u_1` | source | Underlying vector space. |
| `[NormedAddCommGroup E]` | ruled | Normed rather than Banach setting, allowed by plan.md section 14; the completeness-free proof is given below. |
| `[NormedSpace ℝ E]` | standing | The source's real scalar convention. |
| `[TopologicalSpace.SeparableSpace (StrongDual ℝ E)]` | source | Norm separability of E′, the premise of Theorem 3.26. |

No project-defined structure or bundle occurs in the statement. `StrongDual` and `SeparableSpace` are upstream definitions, not local aliases hiding a hypothesis.

## Comparison and independent checks

Source against note: the note correctly cites Theorem 3.26, p.73, and plainly says that completeness is omitted. This is a valid generalization to real normed spaces under plan.md section 14 (functional analysis uses normed/Banach spaces as the argument requires). It serves the same dual-to-primal separability criterion and needs no geometry. The note does not assert the false converse, which the source explicitly rejects.

Independent proof of the generalization: choose a countable norm-dense sequence f_n in E′. For every n choose ‖x_n‖≤1 with |f_n(x_n)|≥‖f_n‖/2; for f_n=0 choose x_n=0. Let M be the closed real linear span of the x_n. If M≠E, Hahn–Banach gives a nonzero continuous f vanishing on M. Choose n with ‖f−f_n‖<‖f‖/4. Since f(x_n)=0, one has ‖f_n‖/2≤‖f−f_n‖, while ‖f‖≤‖f_n‖+‖f−f_n‖, a contradiction. Thus M=E. The rational span of the countably many x_n is countable and dense. No use of completeness occurs: separation is applied to a closed subspace of a normed space. This also handles E′={0}; Hahn–Banach then forces E={0}. The note's unit-sphere proof is another version: normalize any purported nonzero annihilating functional before applying density in the unit sphere.

Note against Lean: `lean/AnalysisBase/FunctionalAnalysis/Separability.lean:40` and `Challenges/AnalysisBase/FunctionalAnalysis/Separability.lean:21` have the same four mathematical binders and conclusion. The proof invokes the local completeness-free theorem in `ReflexiveGeneral.lean:336`, whose statement and argument were inspected. It does not import a concealed separability assumption on E. The resulting `TopologicalSpace.SeparableSpace E` is norm separability, because the norm supplies E's topology. `StrongDual ℝ E` is the continuous real dual with its operator norm topology, not the weak-star topology (which would yield a different criterion).

Definition checks: the dual's carrier consists of continuous linear scalar maps; `SeparableSpace` says there is a countable dense set. Both characterize the stated mathematical objects; neither uses representatives, a junk scalar value, or a choice-dependent carrier. Choice in selecting near-maximizing x_n is legitimate existential reasoning, not a definition of separability that presupposes its conclusion. There is no project bundle with unexamined fields.

Witness dependence: the countable dense subset of E may depend on E and a chosen dense subset of E′; nothing requires uniformity across spaces or a canonical selection. This agrees with the source. Nonvacuity is witnessed by E=ℝ, and also by the incomplete normed space c₀₀ with the ℓ² norm (its continuous dual is ℓ²). The latter tests the generalized hypothesis rather than just the Banach special case. No integral, derivative or division appears in the statement. No finite-dimensional target assumption is hidden. The result is the complete forward theorem, not a weak metrizability substitute. It makes no `(L∞)*=L¹` assertion and no unsupported L¹ weak compactness claim.

Verdict: PASS

The source-to-note generalization is disclosed and has a completeness-free proof; the note, challenge and Lean agree on norm duality and separability.

## Mechanical warnings and scope

The root auditor ran `python3 tools/mfg.py coherence` without `--write`. There was no warning for this statement and no zero-argument `Prop` warning in its closure. The command's failure was the unrelated built-book edition being out of date; its task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, and it reported an aggregate 331 upstream declarations without notes. None supplies or hides a premise here. This is a source/statement audit, not a fresh compilation or kernel replay. No other comparison was read; no audit was recorded.
