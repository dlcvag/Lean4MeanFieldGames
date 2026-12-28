# Fidelity comparison: Lipschitz-Domain-Poincare-Sobolev

Auditor: codex (OpenAI), 2026-12-03.

## Source premises recorded before reading the target note and Lean

Sources checked in the main checkout at `literature/books/foundations/` (this worktree has no literature directory). Evans2010.pdf, EvansGariepy2015.pdf and GilbargTrudinger2001.pdf are the local reading copies. Relevant Evans endpoint formulas and GT pp. 94 and 171 were also checked on rendered pages. No other auditor comparison or seeded-test fixture was read.

Evans §5.8.1, Theorem 1, p. 290: bounded connected open U⊂R^d with C¹ boundary, 1≤p≤∞; there exists C(d,p,U) such that for every u∈W^{1,p}(U), ||u-u_U||_p≤C||Du||_p, where u_U is the genuine integral average. Sobolev/Morrey embeddings give q≠p versions; these are derived consequences, not that printed theorem. GT (7.45), p. 164 uses a convex domain and an average over a set S of positive measure. A zero-set inequality needs a fixed positive lower bound a for the measure of {u=0}; its constant may depend on a but not the location of that set or u. For finite q, 1/p≤1/q+1/d is the expected range; q=∞ requires p>d, except d=1,p=1. Connectedness is essential to remove nonzero componentwise constants.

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
| hc : IsConnected Ω | source | Connected nonempty open domain as in Evans; nonemptiness is included. |
| q : ℝ≥0∞ (finite-q pair) | source | Target exponent. |
| hq1 : 1≤q (finite-q pair) | source | Banach Lq range. |
| hq : q≠⊤ (finite-q pair) | ruled | docs/SPEC_CHANGES.md, 25 November 2026, Morrey and Poincaré/Ehrling endpoints; proof sketch below; infinity uses a separate range. |
| hpq : p⁻¹≤q⁻¹+d⁻¹ (finite-q pair) | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; proof sketch below; Sobolev gain derived from the source ingredients. |
| hp : d<p ∨ n=0 (top pair) | ruled | docs/SPEC_CHANGES.md, 25 November 2026, Morrey and Poincaré/Ehrling endpoints; proof sketch below |
| θ : ℝ≥0∞ (zero-set pair) | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; proof sketch below; fixed lower measure fraction. |
| hθ : 0<θ (zero-set pair) | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; proof sketch below; positive fraction needed to eliminate constants. |
| C : ℝ≥0∞, existential before u | source | One nonnegative constant for the fixed domain and exponents. |
| C ≠ ⊤ | source | Finite constant; excludes a trivial infinite bound. |
| u : W1p volume Ω p, universally quantified | source | Every weak Sobolev function, not only smooth or zero-trace functions. |
| θ·volume Ω ≤ volume {x∈Ω : value u x=0} (zero-set pair) | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; proof sketch below; hypothesis on each u after the constant. |
| x in norm integrands | typing | Dummy ambient variable. |
| y in the average (mean pair) | typing | Dummy integration variable. |
| x in the zero set (zero-set pair) | typing | Dummy set variable, restricted to Ω. |

## Definitions, including hidden fields

`Ambient d` really is Euclidean R^d. `HasLipschitzBoundary` expands to an existential chart at **every** frontier point. All six chart fields and `Fits` are included in the table. The positive radius and equality of open epigraph pieces exclude degenerate charts. A globally Lipschitz graph is no extra local restriction: extend a local real Lipschitz graph, then shrink the chart. Balls versus the source's cubes do not change the local condition. Conversely, a fitting chart at a frontier point places that point on the graph. Thus this is a characterization of the local graph condition, not an assumption that an extension/embedding/trace already exists. The empty set is admitted but does not make the theorem vacuous on nonempty sets.

Definition checks for `Ambient`, `ChartSpace`, `graphRegion`, `LipschitzChart`, `Fits`, and `HasLipschitzBoundary`: **body PASS; carrier/type PASS; representative independence PASS** (these are actual sets/maps); **characterization PASS** for the local graph definition, with the GT distinction below where relevant; **arbitrary-choice dependence PASS**. Charts are existential geometric witnesses, with no zero fallback or chosen theorem hidden in a Prop.

`W1p` in `Interface/Sobolev/WholeSpace.lean` abbreviates the pinned TauCeti definition, inspected in `.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/Basic.lean`. It is the closed submodule of Lp value-gradient jets satisfying all weak integration-by-parts tests (`mem_w1pSubmodule_iff`). `value` and `gradient` are projections, not classical derivatives with a zero fallback. Their Lp fields include measurability and finite norm. In finite dimension, compact smooth tests are plentiful and weak gradients are unique. The Euclidean product norm is equivalent to the source's Sobolev norm; no numerical best constant is claimed.

Definition checks for `W1p`, its value and gradient: **body PASS; carrier/type PASS; representative independence PASS; characterization PASS; arbitrary-choice dependence PASS**. Coercing an Lp class to a function can choose a representative, but every conclusion uses a.e. equality, an integral, a norm, or a zero-set measure invariant under a.e. equality. No assertion relies on a chosen pointwise value. The weak test integrals are integrable by Hölder on compact support, so the zero value of a divergent Bochner integral cannot admit fake jets.
## Source against note; note against Lean

Checked `LipschitzPoincare.lean:79,130,148,249` against all four challenge targets. The finite-q pair has precisely 1≤q<∞ and 1/p≤1/q+1/d; the infinity pair has p>d or d=1. All four include p=∞ and the actual weak gradient seminorm. Each constant is finite and quantified before u; in the zero-set pair θ precedes C, while the zero-set hypothesis follows u. Thus C may depend on Ω,d,p,q,θ, never u or the location of its zero set. For q=∞ the proof even allows C independent of the positive θ, consistent with (stronger than) the note.

The note is explicitly tagged `project-lemma` and identifies the printed q=p C¹ theorem, the embedding ingredient, and the unprinted zero-set consequence. Its Ladyzhenskaya–Ural'tseva attribution is explicitly unchecked; it is not used as evidence here. The source against note comparison therefore rests on the named ingredients and the following independent proof, as section 7 permits.

Proof sketch: for finite p, normalize a hypothetical failure of mean Poincaré to mean-zero functions with Lp norm 1 and gradients tending to zero. Rellich gives a strongly Lp-convergent subsequence; gradients converge strongly to zero, so the weak distributional derivative of the limit vanishes. Connectedness makes it constant and zero mean makes it zero, a contradiction. There is no invocation of L¹ reflexivity. Apply Sobolev/Morrey to u-u_Ω to gain q in the stated ranges. In dimension one use absolute continuity for q=∞; for p=∞ first lower the exponent to a fixed finite r>d and use finite measure. On the zero set Z, |u_Ω|=|u-u_Ω|, hence |u_Ω||Ω|^{1/q}≤θ^{-1/q}||u-u_Ω||_q; the triangle inequality completes the finite-q assertion. At infinity, positive measure of Z gives |u_Ω|≤||u-u_Ω||∞ and constant 2C suffices.

Junk-value check for the average: hb gives finite volume, hc plus openness gives strictly positive volume, and p≥1 plus finite volume gives L¹ integrability of the value. Thus ⨍ is the genuine integral divided by a finite nonzero measure. It is not a totalized zero integral. The mean-subtracted function is measurable. The zero-set measure is invariant under changes on null sets, including noncanonical representatives of Lp classes; exceptional sets are null inside Ω. The finite gradient norm and finite C make every asserted bound substantive.

Vacuity: choose a ball, p=q=2 (or the line with p=q=1), and a nonconstant smooth function. For the zero-set assertions choose an interior bump and 0<θ<1 below the remaining volume fraction; u=0 works for θ≤1. θ>1, including θ=∞, admits no qualifying u because 0<|Ω|<∞; these harmless empty parameter cases do not replace the substantive 0<θ≤1 range. No hidden hypothesis makes that range empty.

Necessary boundaries: two disjoint balls with different componentwise constants refute removal of connectedness from the mean estimate, and a function 0 on one component and 1 on another refutes the corresponding zero-set estimate. At p=d≥2, a cutoff log log(e/|x|) refutes the infinity embedding; at d=1 the absolute-continuity endpoint is valid. The output is the full stated gradient-only estimate, not an estimate with an unmentioned ||u|| term. All quantifiers have standard scalar Sobolev meanings.

## Mechanical checks and audit limits

`python3 tools/mfg.py coherence` was attempted read-only. It stopped at `memory_place()` with `PermissionError: Operation not permitted` on `~/WorkLocal/lean4mfg/memory.lock`, before printing any warning. Consequently this report does **not** claim a successful coherence run or a complete mechanically enumerated closure. I inspected the local definitions used in these signatures and the upstream Sobolev definitions directly; none is an argument-free Prop concealing an assumed theorem. In particular the geometry predicates carry their domain arguments and the weak-derivative constraints quantify actual tests. `tools/coherence.py:disguised_theorems` confirms the warning being checked is precisely the argument-free Prop case. The unavailable mechanical result remains a verification limitation, not evidence that there are no warnings elsewhere in the repository.

Production statement text was compared with the named challenge; the target signatures agree (including section variables). No Lean rebuild, audit recording, approval, review command, git write, or other-auditor comparison was used. The verdict concerns mathematical fidelity, not a new kernel-check certification.

Final format checks: the repository’s `comparison_table_problems` and `comparison_verdict` functions accept this report. Read-only `mfg.py preflight` passes. A direct comparison of all 22 requested production/challenge signatures found exact agreement after whitespace normalization; section variables were checked separately. These checks do not replace the blocked coherence run.

Verdict: PASS

All four targets have the stated exponent ranges, connectedness, genuine averages and uniform constants. The zero-set condition is representative independent and the endpoint split is mathematically necessary.
