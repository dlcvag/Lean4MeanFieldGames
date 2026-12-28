# Fidelity comparison: Lipschitz-Domain-Rellich

Auditor: codex (OpenAI), 2026-12-03.

## Source premises recorded before reading the target note and Lean

Sources checked in the main checkout at `literature/books/foundations/` (this worktree has no literature directory). Evans2010.pdf, EvansGariepy2015.pdf and GilbargTrudinger2001.pdf are the local reading copies. Relevant Evans endpoint formulas and GT pp. 94 and 171 were also checked on rendered pages. No other auditor comparison or seeded-test fixture was read.

Evans §5.7, Theorem 1, p. 286: bounded open U with C¹ boundary and 1≤p<d, W^{1,p}(U) embeds compactly into L^q(U) for 1≤q<p*. The initial text extraction of the remark on p. 289 showed the finite-p diagonal consequence; the later page rendering, recorded below, confirms the printed range is 1≤p≤∞. Evans–Gariepy §4.6, Theorem 4.11, p. 168: Lipschitz U, 1<p<d, bounded W^{1,p} sequence has a subsequence converging in every L^q, q<p*, to a W^{1,p} function. The latter extra weak-limit conclusion is not available merely from L¹ boundedness. GT Theorem 7.26 supplies further Lipschitz compactness. The diagonal p=q case is a restricted consequence, not the entire source theorem. The diagonal p=∞ case into L∞ on bounded Lipschitz U is compact by uniformly bounded equi-Lipschitz representatives; oscillating gradients do not refute compactness in this target norm.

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
| hp : p ≠ ⊤ | ruled | plan.md section 7 decision of 22 November 2026 permits the explicitly disclosed finite diagonal case; section 14 permits a different endpoint proof separately. |
| valueL input u : W1p Ω p | source | Actual value inclusion into Lp, not an existential map. |
| IsCompactOperator bounded-family quantification | source | One compact image closure for bounded sets; equivalent to subsequential norm compactness. |

## Definitions, including hidden fields

`Ambient d` really is Euclidean R^d. `HasLipschitzBoundary` expands to an existential chart at **every** frontier point. All six chart fields and `Fits` are included in the table. The positive radius and equality of open epigraph pieces exclude degenerate charts. A globally Lipschitz graph is no extra local restriction: extend a local real Lipschitz graph, then shrink the chart. Balls versus the source's cubes do not change the local condition. Conversely, a fitting chart at a frontier point places that point on the graph. Thus this is a characterization of the local graph condition, not an assumption that an extension/embedding/trace already exists. The empty set is admitted but does not make the theorem vacuous on nonempty sets.

Definition checks for `Ambient`, `ChartSpace`, `graphRegion`, `LipschitzChart`, `Fits`, and `HasLipschitzBoundary`: **body PASS; carrier/type PASS; representative independence PASS** (these are actual sets/maps); **characterization PASS** for the local graph definition, with the GT distinction below where relevant; **arbitrary-choice dependence PASS**. Charts are existential geometric witnesses, with no zero fallback or chosen theorem hidden in a Prop.

`W1p` in `Interface/Sobolev/WholeSpace.lean` abbreviates the pinned TauCeti definition, inspected in `.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/Basic.lean`. It is the closed submodule of Lp value-gradient jets satisfying all weak integration-by-parts tests (`mem_w1pSubmodule_iff`). `value` and `gradient` are projections, not classical derivatives with a zero fallback. Their Lp fields include measurability and finite norm. In finite dimension, compact smooth tests are plentiful and weak gradients are unique. The Euclidean product norm is equivalent to the source's Sobolev norm; no numerical best constant is claimed.

Definition checks for `W1p`, its value and gradient: **body PASS; carrier/type PASS; representative independence PASS; characterization PASS; arbitrary-choice dependence PASS**. Coercing an Lp class to a function can choose a representative, but every conclusion uses a.e. equality, an integral, a norm, or a zero-set measure invariant under a.e. equality. No assertion relies on a chosen pointwise value. The weak test integrals are integrable by Hölder on compact support, so the zero value of a divergent Bochner integral cannot admit fake jets.
## Source against note; note against Lean

Checked `LipschitzExtension.lean:219` and the challenge. `TauCeti.W1p.valueL` is the actual continuous linear value projection; `IsCompactOperator` therefore asserts the advertised compact inclusion. There is no free operator that could be chosen as zero. The note clearly restricts to q=p, p<∞, and disclaims the wider q<p* range. This meets the section 7 restricted-case decision; it should not be counted as the entire Rellich theorem.

Source locator correction: the cited Evans remark is on **printed p. 289 (PDF page 304)**, not p. 287. Rendering confirms it includes **1≤p≤∞**, and its p>d argument uses Morrey and Arzelà–Ascoli. The preliminary extraction’s apparent finite upper endpoint was an OCR error. This is a page-reference defect, not a change in the result. EG Theorem 4.11 is narrower (1<p<d) and also identifies a Sobolev weak limit; the note’s conclusion is only compactness of the value map and does not falsely claim weak compactness in W¹,1.

Independent proof sketch for all finite p: bounded linear extension supported in one larger ball, restriction into W¹,p_0 of a slightly larger ball, the zero-boundary compact inclusion into Lp, then continuous restriction to Ω. Equivalently, a common compact support plus the uniform translation estimate ||u(·+h)-u||_p≤|h|||∇u||_p gives Lp compactness for p≥1 by mollification and finite-dimensional approximation. This uses strong L¹ compactness from translation control, never boundedness in L¹ alone. At p=∞ the separate audited target `exists_isCompactOperator_valueTop_of_hasLipschitzBoundary` includes every positive dimension and supplies the same value map by its a.e. identity. Thus the true endpoint is not lost.

No numerical constants or u-dependent existential selections occur in the headline. Nonempty balls, finite p and nonconstant smooth functions give nontrivial examples. The source and Lean compactness quantifiers agree. Arbitrary representatives, fderiv zeros, divergent integrals, and L∞ dual identification play no part. The definition of compactness uses the norm topology on Lp and is not weak subsequential compactness.

## Mechanical checks and audit limits

`python3 tools/mfg.py coherence` was attempted read-only. It stopped at `memory_place()` with `PermissionError: Operation not permitted` on `~/WorkLocal/lean4mfg/memory.lock`, before printing any warning. Consequently this report does **not** claim a successful coherence run or a complete mechanically enumerated closure. I inspected the local definitions used in these signatures and the upstream Sobolev definitions directly; none is an argument-free Prop concealing an assumed theorem. In particular the geometry predicates carry their domain arguments and the weak-derivative constraints quantify actual tests. `tools/coherence.py:disguised_theorems` confirms the warning being checked is precisely the argument-free Prop case. The unavailable mechanical result remains a verification limitation, not evidence that there are no warnings elsewhere in the repository.

Production statement text was compared with the named challenge; the target signatures agree (including section variables). No Lean rebuild, audit recording, approval, review command, git write, or other-auditor comparison was used. The verdict concerns mathematical fidelity, not a new kernel-check certification.

Final format checks: the repository’s `comparison_table_problems` and `comparison_verdict` functions accept this report. Read-only `mfg.py preflight` passes. A direct comparison of all 22 requested production/challenge signatures found exact agreement after whitespace normalization; section variables were checked separately. These checks do not replace the blocked coherence run.

Verdict: PASS

The map is the genuine value projection. The note discloses the diagonal finite-exponent restriction, and the separate compact L∞ theorem supplies the true endpoint. The source page locator needs the minor correction identified above.
