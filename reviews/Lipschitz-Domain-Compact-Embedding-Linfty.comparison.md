# Fidelity comparison: Lipschitz-Domain-Compact-Embedding-Linfty

Auditor: codex (OpenAI), 2026-12-03.

## Source premises recorded before reading the target note and Lean

Sources checked in the main checkout at `literature/books/foundations/` (this worktree has no literature directory). Evans2010.pdf, EvansGariepy2015.pdf and GilbargTrudinger2001.pdf are the local reading copies. Relevant Evans endpoint formulas and GT pp. 94 and 171 were also checked on rendered pages. No other auditor comparison or seeded-test fixture was read.

GT Theorem 7.26(ii), p. 171: on bounded C^{0,1} domain U⊂R^d, if 0≤m<k-d/p<m+1, the W^{k,p} embedding into C^{m,α} is continuous, α=k-d/p-m, and into C^{m,β} is compact for β<α. For k=1 and finite p>d this yields compactness into C⁰ and hence L∞. It does not print the p=∞, k=1 endpoint (the strict upper inequality excludes α=1); that endpoint follows by Arzelà–Ascoli applied to bounded Lipschitz representatives. Its domain convention at §6.2 p. 94 is bi-Lipschitz flattening, not necessarily a rotated graph. Quantification is uniform over each bounded Sobolev family, with one embedding agreeing a.e. with all u. No conclusion should replace this embedding by an arbitrary compact, e.g. zero, operator.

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
| hp : d<p | source | Supercritical range; endpoint infinity is an explicitly disclosed extension of GT. |
| T : W1p Ω p →L[ℝ] Lp ℝ ⊤, existential | source | Actual value embedding, constrained by the a.e. identity. |
| T.toFun | typing | Operator function. |
| T.map_add | source | Additivity. |
| T.map_smul | source | Real homogeneity. |
| T.continuous | source | Bounded linear map. |
| IsCompactOperator T | source | Compactness of the inclusion. |
| u : W1p Ω p, universal after T | source | The same map agrees with every input. |
| x in the a.e. equality | standing | Lebesgue-a.e. on Ω. |

## Definitions, including hidden fields

`Ambient d` really is Euclidean R^d. `HasLipschitzBoundary` expands to an existential chart at **every** frontier point. All six chart fields and `Fits` are included in the table. The positive radius and equality of open epigraph pieces exclude degenerate charts. A globally Lipschitz graph is no extra local restriction: extend a local real Lipschitz graph, then shrink the chart. Balls versus the source's cubes do not change the local condition. Conversely, a fitting chart at a frontier point places that point on the graph. Thus this is a characterization of the local graph condition, not an assumption that an extension/embedding/trace already exists. The empty set is admitted but does not make the theorem vacuous on nonempty sets.

Definition checks for `Ambient`, `ChartSpace`, `graphRegion`, `LipschitzChart`, `Fits`, and `HasLipschitzBoundary`: **body PASS; carrier/type PASS; representative independence PASS** (these are actual sets/maps); **characterization PASS** for the local graph definition, with the GT distinction below where relevant; **arbitrary-choice dependence PASS**. Charts are existential geometric witnesses, with no zero fallback or chosen theorem hidden in a Prop.

`W1p` in `Interface/Sobolev/WholeSpace.lean` abbreviates the pinned TauCeti definition, inspected in `.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/Basic.lean`. It is the closed submodule of Lp value-gradient jets satisfying all weak integration-by-parts tests (`mem_w1pSubmodule_iff`). `value` and `gradient` are projections, not classical derivatives with a zero fallback. Their Lp fields include measurability and finite norm. In finite dimension, compact smooth tests are plentiful and weak gradients are unique. The Euclidean product norm is equivalent to the source's Sobolev norm; no numerical best constant is claimed.

Definition checks for `W1p`, its value and gradient: **body PASS; carrier/type PASS; representative independence PASS; characterization PASS; arbitrary-choice dependence PASS**. Coercing an Lp class to a function can choose a representative, but every conclusion uses a.e. equality, an integral, a norm, or a zero-set measure invariant under a.e. equality. No assertion relies on a chosen pointwise value. The weak test integrals are integrable by Hölder on compact support, so the zero value of a divergent Bochner integral cannot admit fake jets.
## Source against note; note against Lean

Checked `LipschitzMorreyCompact.lean:407` and its challenge. The map’s domain and codomain are explicit continuous linear Sobolev-to-L∞ spaces. The final ∀u a.e. identity rules out a vacuous zero compact operator: on a nonempty bounded domain the input u=1 must be sent to the L∞ class of 1. In fact value injectivity makes T injective, even without a separate injectivity field. Its choice is uniform in u; no numerical constant is claimed, but boundedness gives an operator norm depending only on Ω,p,d.

GT Theorem 7.26(ii) gives compactness into lower Hölder spaces for finite p>d and a broader bi-Lipschitz-flattening domain class. The note expressly identifies both its weaker codomain and its narrower local graph condition. Thus the relevant restriction is ruled by plan.md section 7’s decision of 22 November 2026, not a claim to cover all of GT’s theorem. The table’s hΩ/chart rows describe source EG’s graph geometry; relative to GT alone, those same rows are the disclosed ruled restriction. The mathematical proof below independently verifies it. The spiral illustration should be read with a disk whose boundary passes through the origin (e.g. B((1,0),1)), not a disk centered at the origin: the latter is unchanged by the spiral map. This is an imprecision in the illustration, not in the theorem.

Independent proof sketch: extension followed by finite-p whole-space Morrey takes a bounded Sobolev set into a uniformly bounded equi-Hölder family on compact closure Ω. Arzelà–Ascoli gives sup-norm precompactness, which implies L∞ precompactness under the continuous quotient map. For p=∞, bounded Ω gives a bounded inclusion into W¹,r for any fixed finite r>d; compose with the finite-r compact embedding. This proves the added endpoint without requiring smooth density in W¹,∞. GT’s strict m<k-d/p<m+1 does not itself include p=∞ at k=1, and the note correctly says so.

The threshold is substantial: on (0,1), smoothened increasing steps of width 1/j have uniformly bounded W¹,1 norm but no L∞-convergent subsequence. In higher dimension, at p=d unbounded W¹,d functions already prevent a bounded L∞ embedding. Balls with p>d and nonzero functions witness nonvacuity. The target is actual compactness, not merely a Hölder estimate. No integrals, fderiv defaults, arbitrary pointwise traces or duality assertions enter it.

## Mechanical checks and audit limits

`python3 tools/mfg.py coherence` was attempted read-only. It stopped at `memory_place()` with `PermissionError: Operation not permitted` on `~/WorkLocal/lean4mfg/memory.lock`, before printing any warning. Consequently this report does **not** claim a successful coherence run or a complete mechanically enumerated closure. I inspected the local definitions used in these signatures and the upstream Sobolev definitions directly; none is an argument-free Prop concealing an assumed theorem. In particular the geometry predicates carry their domain arguments and the weak-derivative constraints quantify actual tests. `tools/coherence.py:disguised_theorems` confirms the warning being checked is precisely the argument-free Prop case. The unavailable mechanical result remains a verification limitation, not evidence that there are no warnings elsewhere in the repository.

Production statement text was compared with the named challenge; the target signatures agree (including section variables). No Lean rebuild, audit recording, approval, review command, git write, or other-auditor comparison was used. The verdict concerns mathematical fidelity, not a new kernel-check certification.

Final format checks: the repository’s `comparison_table_problems` and `comparison_verdict` functions accept this report. Read-only `mfg.py preflight` passes. A direct comparison of all 22 requested production/challenge signatures found exact agreement after whitespace normalization; section variables were checked separately. These checks do not replace the blocked coherence run.

Verdict: PASS

The existential operator must agree a.e. with every input, so this is compactness of the inclusion. The disclosed graph-domain/output restrictions and the p=∞ argument are valid.
