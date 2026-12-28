# Fidelity comparison: Lipschitz-Domain-Morrey

Auditor: codex (OpenAI), 2026-12-03.

## Source premises recorded before reading the target note and Lean

Sources checked in the main checkout at `literature/books/foundations/` (this worktree has no literature directory). Evans2010.pdf, EvansGariepy2015.pdf and GilbargTrudinger2001.pdf are the local reading copies. Relevant Evans endpoint formulas and GT pp. 94 and 171 were also checked on rendered pages. No other auditor comparison or seeded-test fixture was read.

Evans §5.6.2, Theorem 4, p. 280 is the whole-space finite-p estimate. Theorem 5, p. 283: for every bounded open U with C¹ boundary, d<p≤∞ and u∈W^{1,p}(U), there is a version u*∈C^{0,α}(closure U), α=1-d/p, with norm ≤C(d,p,U)||u||_{W^{1,p}}. Equality of versions is a.e. and the constant precedes u. Evans–Gariepy Theorem 4.10, p. 167 gives a finite-p ball oscillation estimate and the global precise representative, and points to Theorem 4.5 for infinity. Lipschitz boundary follows using extension. In dimension one W^{1,1} embeds into L∞ by absolute continuity, though a uniform positive Hölder exponent is not asserted at p=1.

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
| hp : d<p (Hölder theorem) | source | Supercritical Morrey range; infinity included by Evans Theorem 5. |
| hp : d<p ∨ n=0 (L∞ theorem) | ruled | docs/SPEC_CHANGES.md, 25 November 2026, Morrey and Poincaré/Ehrling endpoints; proof sketch below; the one-dimensional p=1 case is justified by absolute continuity. |
| C : ℝ≥0 (Hölder theorem), before u | source | Finite nonnegative uniform constant by its type. |
| u : W1p Ω p | source | Every weak Sobolev input. |
| f : Ambient (n+1) → ℝ, after u | source | A continuous representative extended to all ambient space; proof sketch below. |
| value u =ᵐ[volume.restrict Ω] f | standing | Representative equality on Ω only. |
| x in the uniform bound | source | Every ambient point. |
| x in the Hölder bound | source | Every ambient point. |
| y in the Hölder bound | source | Every ambient point. |
| C : ℝ≥0∞ (L∞ theorem), before u | source | Uniform constant. |
| C ≠ ⊤ (L∞ theorem) | source | Finite bound. |

## Definitions, including hidden fields

`Ambient d` really is Euclidean R^d. `HasLipschitzBoundary` expands to an existential chart at **every** frontier point. All six chart fields and `Fits` are included in the table. The positive radius and equality of open epigraph pieces exclude degenerate charts. A globally Lipschitz graph is no extra local restriction: extend a local real Lipschitz graph, then shrink the chart. Balls versus the source's cubes do not change the local condition. Conversely, a fitting chart at a frontier point places that point on the graph. Thus this is a characterization of the local graph condition, not an assumption that an extension/embedding/trace already exists. The empty set is admitted but does not make the theorem vacuous on nonempty sets.

Definition checks for `Ambient`, `ChartSpace`, `graphRegion`, `LipschitzChart`, `Fits`, and `HasLipschitzBoundary`: **body PASS; carrier/type PASS; representative independence PASS** (these are actual sets/maps); **characterization PASS** for the local graph definition, with the GT distinction below where relevant; **arbitrary-choice dependence PASS**. Charts are existential geometric witnesses, with no zero fallback or chosen theorem hidden in a Prop.

`W1p` in `Interface/Sobolev/WholeSpace.lean` abbreviates the pinned TauCeti definition, inspected in `.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/Basic.lean`. It is the closed submodule of Lp value-gradient jets satisfying all weak integration-by-parts tests (`mem_w1pSubmodule_iff`). `value` and `gradient` are projections, not classical derivatives with a zero fallback. Their Lp fields include measurability and finite norm. In finite dimension, compact smooth tests are plentiful and weak gradients are unique. The Euclidean product norm is equivalent to the source's Sobolev norm; no numerical best constant is claimed.

Definition checks for `W1p`, its value and gradient: **body PASS; carrier/type PASS; representative independence PASS; characterization PASS; arbitrary-choice dependence PASS**. Coercing an Lp class to a function can choose a representative, but every conclusion uses a.e. equality, an integral, a norm, or a zero-set measure invariant under a.e. equality. No assertion relies on a chosen pointwise value. The weak test integrals are integrable by Hölder on compact support, so the zero value of a divergent Bochner integral cannot admit fake jets.
## Source against note; note against Lean

Checked `LipschitzMorrey.lean:195,244` against both challenge declarations. The first witness C is in NNReal, so finiteness is enforced by the type. The second has the explicit C≠⊤. Both are chosen before u; only the representative f follows u. Constants may depend on dimension, p and Ω, but not u,x,y. The note states exactly this order and both global estimates. Agreement on Ω does not assert a canonical value outside Ω, which is appropriate: extension there need not be unique.

Under hp, the ENNReal quantity 1-d/p is finite and strictly positive, at most 1. Its `toNNReal` conversion is therefore the true exponent, not the zero fallback. At p=∞, d/∞=0 and α=1, so the result is Lipschitz. At x=y the positive power of zero is zero. The global bounds force continuity of f independently of an explicit Continuous binder. A.e. equality then identifies the correct continuous version on closure Ω since Ω is open; no arbitrary Lp representative is evaluated as if continuous.

Independent proof sketch: use a bounded Lipschitz-domain extension E and apply whole-space Morrey for finite p>d; its sup and Hölder bounds composed with ||Eu||≤||E||||u|| yield the two requested inequalities on all R^d. At infinity, the distributional gradient is bounded; mollification gives a common global Lipschitz bound, and local uniform limits give the Lipschitz representative. Its sup norm is bounded by its essential sup, using continuity and positive volume of balls. For d=1,p=1, extend into W¹,1(R), use absolute continuity and the fundamental theorem of calculus to bound sup|Eu| by ||(Eu)'||₁; for larger p lower to p=1 on the bounded domain first. This establishes the extra one-dimensional endpoint without claiming a positive Hölder exponent at p=1.

The note openly distinguishes Lipschitz versus Evans’s C¹ boundary, whole-space representative versus closure representative, and the extra one-dimensional case. These are valid strengthenings justified above and by the recorded endpoint work, not hidden restrictions. The d=1,p=1 bound is an immediate fundamental-theorem endpoint, not falsely attributed to Evans Theorem 5. For d≥2 the critical p=d L∞ extension is false: a cutoff log log(e/|x|) is an unbounded W¹,d function. For d=1,p=1 compactness into L∞ would also be false, but only boundedness is asserted here.

Vacuity and traps: intervals with p=2 or infinity, and nonzero smooth functions, satisfy all assumptions; the zero input has f=0. Empty domains are harmless. No integral average or classical fderiv is used in the conclusion. All functions are scalar, no assertion about (L∞)* is made, and no L¹ weak compactness inference is used.

## Mechanical checks and audit limits

`python3 tools/mfg.py coherence` was attempted read-only. It stopped at `memory_place()` with `PermissionError: Operation not permitted` on `~/WorkLocal/lean4mfg/memory.lock`, before printing any warning. Consequently this report does **not** claim a successful coherence run or a complete mechanically enumerated closure. I inspected the local definitions used in these signatures and the upstream Sobolev definitions directly; none is an argument-free Prop concealing an assumed theorem. In particular the geometry predicates carry their domain arguments and the weak-derivative constraints quantify actual tests. `tools/coherence.py:disguised_theorems` confirms the warning being checked is precisely the argument-free Prop case. The unavailable mechanical result remains a verification limitation, not evidence that there are no warnings elsewhere in the repository.

Production statement text was compared with the named challenge; the target signatures agree (including section variables). No Lean rebuild, audit recording, approval, review command, git write, or other-auditor comparison was used. The verdict concerns mathematical fidelity, not a new kernel-check certification.

Final format checks: the repository’s `comparison_table_problems` and `comparison_verdict` functions accept this report. Read-only `mfg.py preflight` passes. A direct comparison of all 22 requested production/challenge signatures found exact agreement after whitespace normalization; section variables were checked separately. These checks do not replace the blocked coherence run.

Verdict: PASS

Both the global representative with its sharp Hölder exponent and the separate one-dimensional L∞ endpoint agree with the note. Finite constants and the quantifier order prevent a weak or vacuous conclusion.
