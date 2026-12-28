# Fidelity comparison: Lipschitz-Domain-Extension

Auditor: codex (OpenAI), 2026-12-03.

## Source premises recorded before reading the target note and Lean

Sources checked in the main checkout at `literature/books/foundations/` (this worktree has no literature directory). Evans2010.pdf, EvansGariepy2015.pdf and GilbargTrudinger2001.pdf are the local reading copies. Relevant Evans endpoint formulas and GT pp. 94 and 171 were also checked on rendered pages. No other auditor comparison or seeded-test fixture was read.

Evans §5.4, Theorem 1, p. 268: for every bounded open U with C¹ boundary, every 1≤p≤∞, and every bounded open V with closure U compactly contained in V, there exists a bounded linear E:W^{1,p}(U)→W^{1,p}(R^d), such that for every u, Eu=u a.e. on U and supp Eu⊂V. Its norm bound depends on p,U,V, not u. Evans–Gariepy §4.4, Theorem 4.7, pp. 158–159 replaces C¹ by locally Lipschitz graph boundary for 1≤p<∞. Ambient convention is scalar real functions on Euclidean space with Lebesgue measure. Lipschitz geometry is a local graph after rotation, not an assumed extension operator. The infinite endpoint on Lipschitz graphs requires a direct reflection/partition argument.

## Binder and hypothesis table

Shared rows apply to every target in this report; conditional rows explicitly name their target. Conclusion witnesses and nested definition binders are included.

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| n : ℕ | standing | Dimension d=n+1 is a positive Euclidean dimension; n=0 is the line. |
| Ω : Opens (Ambient (n+1)) | source | Open subset of Euclidean space; Opens carries carrier and isOpen proof. |
| Ω.carrier : Set (Ambient (n+1)) | source | The domain itself. |
| Ω.isOpen | source | Openness is not hidden regularity. |
| hb : IsBounded Ω | source | Bounded domain. |
| hΩ : HasLipschitzBoundary Ω | source | Locally rotated Lipschitz graph boundary, as in EG Definition 4.4; see source-specific qualification below. |
| HasLipschitzBoundary: x : Ambient (n+1) | source | Every boundary point, not one selected point. |
| HasLipschitzBoundary: x ∈ frontier Ω | source | Quantification restricted to the topological boundary. |
| HasLipschitzBoundary: ∃ c : LipschitzChart n | source | Existence of local graph coordinates at each point. |
| LipschitzChart.motion | source | Affine isometry onto R × R^n: rotation/translation, allowing orientation reversal. |
| LipschitzChart.graph : Ambient n → ℝ | source | Real graph height; local Lipschitz graphs extend globally without losing the local description. |
| LipschitzChart.lip : ℝ≥0 | source | Some finite nonnegative Lipschitz constant, not a fixed universal one. |
| LipschitzChart.radius : ℝ | source | Local chart radius. |
| LipschitzChart.lipschitz | source | LipschitzWith lip graph. |
| LipschitzChart.radius_pos | source | Strictly positive radius; prevents empty chart balls. |
| c.Fits Ω x | source | Exact equality of the transformed domain with the epigraph in the transformed ball; not merely a boundary inclusion. |
| Ambient and ChartSpace dimension arguments | typing | EuclideanSpace ℝ (Fin d), and WithLp 2 (ℝ × Ambient n). |
| graphRegion: parameter y | typing | Point of R × R^n; membership is graph(y.snd)<y.fst. |
| volume and canonical Euclidean/Borel instances | standing | Lebesgue measure, real scalars and the usual Euclidean topology/norm. |
| p : ℝ≥0∞ | source | Sobolev exponent; the precise range is listed below. |
| Fact (1 ≤ p) | source | The lower endpoint is included; Fact packages the inequality only. |
| W1p value-gradient jet J | standing | Lp class of (u,g) with the Euclidean norm on ℝ × E. |
| W1p jet AEStronglyMeasurable field | standing | Bochner measurable representative modulo null sets. |
| W1p jet finite eLpNorm field | standing | Both value and gradient genuinely lie in Lp, including essential boundedness for infinity. |
| W1p membership in w1pSubmodule | standing | Distributional identity for all test functions and directions; no PDE or approximation conclusion assumed. |
| Weak-derivative test φ : 𝓓(Ω,ℝ) | standing | Every smooth test function in the domain. |
| TestFunction.toFun | typing | Real-valued function on the ambient Euclidean space. |
| TestFunction smoothness field | standing | C∞ test function. |
| TestFunction compact-support field | standing | Compact closed support in the ambient space. |
| TestFunction support-subset field | standing | Closed support contained in Ω, not merely in its closure. |
| Weak-derivative direction v : E | standing | Every real direction is tested. |
| Weak-derivative integral identity | standing | Integral of (D_v φ)u + φ⟨v,g⟩ equals zero. Compactly supported tests and p≥1 make it integrable. |
| V : Set (Ambient (n+1)) | source | Prescribed ambient neighborhood. |
| hVo : IsOpen V | source | Open neighborhood. |
| hV : closure Ω ⊆ V | source | Contains the compact closure. |
| ext : W1p Ω p →L[ℝ] W1p ⊤ p, existential | source | Bounded linear extension, selected before u. |
| ext.toFun | typing | Underlying operator. |
| ext.map_add / additivity | source | Linear extension. |
| ext.map_smul / homogeneity | source | Real linearity. |
| ext.continuous | source | Boundedness, equivalently continuity for this linear map. |
| u : W1p Ω p | source | Every input for the same operator. |
| restriction inclusion le_top | typing | Ω is a subset of the whole space. |
| x in the outside-V a.e. quantifier | source | Lebesgue-a.e. ambient point. |
| x ∉ V in the conclusion | source | Conditional vanishing outside V. |

## Definitions, including hidden fields

`Ambient d` really is Euclidean R^d. `HasLipschitzBoundary` expands to an existential chart at **every** frontier point. All six chart fields and `Fits` are included in the table. The positive radius and equality of open epigraph pieces exclude degenerate charts. A globally Lipschitz graph is no extra local restriction: extend a local real Lipschitz graph, then shrink the chart. Balls versus the source's cubes do not change the local condition. Conversely, a fitting chart at a frontier point places that point on the graph. Thus this is a characterization of the local graph condition, not an assumption that an extension/embedding/trace already exists. The empty set is admitted but does not make the theorem vacuous on nonempty sets.

Definition checks for `Ambient`, `ChartSpace`, `graphRegion`, `LipschitzChart`, `Fits`, and `HasLipschitzBoundary`: **body PASS; carrier/type PASS; representative independence PASS** (these are actual sets/maps); **characterization PASS** for the local graph definition, with the GT distinction below where relevant; **arbitrary-choice dependence PASS**. Charts are existential geometric witnesses, with no zero fallback or chosen theorem hidden in a Prop.

`W1p` in `Interface/Sobolev/WholeSpace.lean` abbreviates the pinned TauCeti definition, inspected in `.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/Basic.lean`. It is the closed submodule of Lp value-gradient jets satisfying all weak integration-by-parts tests (`mem_w1pSubmodule_iff`). `value` and `gradient` are projections, not classical derivatives with a zero fallback. Their Lp fields include measurability and finite norm. In finite dimension, compact smooth tests are plentiful and weak gradients are unique. The Euclidean product norm is equivalent to the source's Sobolev norm; no numerical best constant is claimed.

Definition checks for `W1p`, its value and gradient: **body PASS; carrier/type PASS; representative independence PASS; characterization PASS; arbitrary-choice dependence PASS**. Coercing an Lp class to a function can choose a representative, but every conclusion uses a.e. equality, an integral, a norm, or a zero-set measure invariant under a.e. equality. No assertion relies on a chosen pointwise value. The weak test integrals are integrable by Hölder on compact support, so the zero value of a divergent Bochner integral cannot admit fake jets.
## Source against note; note against Lean

Checked `LipschitzExtension.lean:47` against the extension challenge. The existential witness has type **continuous linear map**, not arbitrary function, and restriction is equality of Sobolev classes. The outside condition is a.e. on ambient volume. The note accurately discloses that this is weaker than support inclusion for one fixed V. It is equivalent at the theorem level: choose bounded open V₀ with closure Ω ⊂ V₀ and closure V₀ ⊂ V and apply the universally quantified theorem to V₀. The essential closed support is then inside V. No source conclusion is lost. V need not itself be bounded; compactness of closure Ω gives such a V₀.

Evans gives C¹ boundary and includes infinity; EG gives Lipschitz boundary and finite p. The extension to Lipschitz graphs at infinity is real mathematics, not a claim that EG prints that endpoint. Proof sketch: cover the compact boundary by finitely many graph charts; use smooth cutoffs and a partition of unity, flatten each graph by a bi-Lipschitz map, reflect across the flat boundary, and push back. Lipschitz pullback and reflection preserve W¹,p for every p≥1, including infinity (chain rule a.e. with bounded Jacobian and bounded inverse distortion). Zero extension is used only for pieces vanishing near the artificial chart boundary. Multiply by one outer cutoff supported in V and sum. This produces one linear bounded operator, independent of u, for each Ω,V,p. It also proves the claimed constant can depend on dimension, Ω,V,p, never u; the finite operator norm is the required bound, even though no explicit numeric estimate appears.

`w1p_restrictL` is an abbreviation of TauCeti’s contractive restriction of both jet components, inspected in its `Restriction.lean`; it agrees with the original value/gradient a.e. on the smaller open set. Body, carrier, quotient independence, characterization and choice checks all pass. The proof of inclusion `le_top` is purely typing.

Vacuity/readability/traps: a nonempty ball and a larger ball V satisfy the hypotheses, and nonzero smooth functions or constants on Ω supply inputs. Ω=∅ is harmless. There is no impossible extension assumption, no fderiv fallback and no integral in the headline conclusion. Real scalar codomain and finite Euclidean dimension avoid vector-target and infinite-dimensional test-function traps. This is the actual extension operator, not a weaker boundedness lemma.

## Mechanical checks and audit limits

`python3 tools/mfg.py coherence` was attempted read-only. It stopped at `memory_place()` with `PermissionError: Operation not permitted` on `~/WorkLocal/lean4mfg/memory.lock`, before printing any warning. Consequently this report does **not** claim a successful coherence run or a complete mechanically enumerated closure. I inspected the local definitions used in these signatures and the upstream Sobolev definitions directly; none is an argument-free Prop concealing an assumed theorem. In particular the geometry predicates carry their domain arguments and the weak-derivative constraints quantify actual tests. `tools/coherence.py:disguised_theorems` confirms the warning being checked is precisely the argument-free Prop case. The unavailable mechanical result remains a verification limitation, not evidence that there are no warnings elsewhere in the repository.

Production statement text was compared with the named challenge; the target signatures agree (including section variables). No Lean rebuild, audit recording, approval, review command, git write, or other-auditor comparison was used. The verdict concerns mathematical fidelity, not a new kernel-check certification.

Final format checks: the repository’s `comparison_table_problems` and `comparison_verdict` functions accept this report. Read-only `mfg.py preflight` passes. A direct comparison of all 22 requested production/challenge signatures found exact agreement after whitespace normalization; section variables were checked separately. These checks do not replace the blocked coherence run.

Verdict: PASS

The uniform bounded linear right inverse and the a.e. support condition match the note. Shrinking the prescribed neighborhood recovers the printed support conclusion. The Lipschitz and infinite-exponent cases have a direct valid extension argument.
