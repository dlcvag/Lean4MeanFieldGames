# Fidelity comparison: Lipschitz-Domain-Sobolev-Embedding

Auditor: codex (OpenAI), 2026-12-03.

## Source premises recorded before reading the target note and Lean

Sources checked in the main checkout at `literature/books/foundations/` (this worktree has no literature directory). Evans2010.pdf, EvansGariepy2015.pdf and GilbargTrudinger2001.pdf are the local reading copies. Relevant Evans endpoint formulas and GT pp. 94 and 171 were also checked on rendered pages. No other auditor comparison or seeded-test fixture was read.

Evans §5.6.1, Theorem 2, p. 279: bounded open U⊂R^d with C¹ boundary, 1≤p<d, every u∈W^{1,p}(U); u∈L^{p*}(U), p*=dp/(d-p), with bound C(d,p,U)||u||_{W^{1,p}}. GT Theorem 7.26(i), p. 171 gives the Lipschitz-domain version (and higher orders). GT's bounded C^{0,1} domains use local bi-Lipschitz flattenings (§6.2, p. 94), a potentially broader class than rotated graph boundaries. Finite lower q follow by finite measure; at p=d one has every finite q but generally not infinity; at p>d the infinity conclusion follows from Morrey. No constant may depend on u.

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
| pstar : ℝ≥0∞ | source | Sobolev conjugate exponent. |
| hpstar : pstar ≠ ⊤ | source | Finite conjugate, hence p<d. |
| hexp : pstar⁻¹ + d⁻¹ = p⁻¹ | source | Exact Sobolev conjugacy relation. |
| C : ℝ≥0∞, existential before u | source | One nonnegative constant for the fixed domain and exponents. |
| C ≠ ⊤ | source | Finite constant; excludes a trivial infinite bound. |
| u : W1p volume Ω p, universally quantified | source | Every weak Sobolev function, not only smooth or zero-trace functions. |

## Definitions, including hidden fields

`Ambient d` really is Euclidean R^d. `HasLipschitzBoundary` expands to an existential chart at **every** frontier point. All six chart fields and `Fits` are included in the table. The positive radius and equality of open epigraph pieces exclude degenerate charts. A globally Lipschitz graph is no extra local restriction: extend a local real Lipschitz graph, then shrink the chart. Balls versus the source's cubes do not change the local condition. Conversely, a fitting chart at a frontier point places that point on the graph. Thus this is a characterization of the local graph condition, not an assumption that an extension/embedding/trace already exists. The empty set is admitted but does not make the theorem vacuous on nonempty sets.

Definition checks for `Ambient`, `ChartSpace`, `graphRegion`, `LipschitzChart`, `Fits`, and `HasLipschitzBoundary`: **body PASS; carrier/type PASS; representative independence PASS** (these are actual sets/maps); **characterization PASS** for the local graph definition, with the GT distinction below where relevant; **arbitrary-choice dependence PASS**. Charts are existential geometric witnesses, with no zero fallback or chosen theorem hidden in a Prop.

`W1p` in `Interface/Sobolev/WholeSpace.lean` abbreviates the pinned TauCeti definition, inspected in `.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/Basic.lean`. It is the closed submodule of Lp value-gradient jets satisfying all weak integration-by-parts tests (`mem_w1pSubmodule_iff`). `value` and `gradient` are projections, not classical derivatives with a zero fallback. Their Lp fields include measurability and finite norm. In finite dimension, compact smooth tests are plentiful and weak gradients are unique. The Euclidean product norm is equivalent to the source's Sobolev norm; no numerical best constant is claimed.

Definition checks for `W1p`, its value and gradient: **body PASS; carrier/type PASS; representative independence PASS; characterization PASS; arbitrary-choice dependence PASS**. Coercing an Lp class to a function can choose a representative, but every conclusion uses a.e. equality, an integral, a norm, or a zero-set measure invariant under a.e. equality. No assertion relies on a chosen pointwise value. The weak test integrals are integrable by Hölder on compact support, so the zero value of a divergent Bochner integral cannot admit fake jets.
## Source against note; note against Lean

Checked `LipschitzExtension.lean:179` against the challenge. There is no missing positivity assumption on pstar: p≥1 makes p⁻¹ finite; pstar=0 would give infinity on the left, impossible. Since d=n+1 is positive and finite, and pstar is positive finite, its positive reciprocal implies p<d. Conversely every 1≤p<d determines pstar=dp/(d-p)>1. In particular p=∞ is impossible here by the equation, and d=1 has no admissible p in this subcritical family. This does not make the whole theorem vacuous: take d=3, p=2, pstar=6 on a ball.

Evans has C¹ boundary; the note explicitly says Lipschitz. The independent justification is extension from a Lipschitz domain followed by whole-space Gagliardo–Nirenberg–Sobolev, restriction and ||∇Eu||_p≤||Eu||_{W¹,p}. EG’s Lipschitz extension theorem, checked above, supplies the only extra geometric step. Hence this is the same subcritical estimate on the stated broader geometric class, with constant depending on Ω,p,d (pstar is determined), not u. `∃ C, C≠⊤ ∧ ∀ u` enforces that dependence and guarantees actual Lpstar membership because the value is measurable and the RHS is finite.

The separate Morrey and Poincaré–Sobolev notes cover the infinity and other regimes; this target is explicitly subcritical, not a purported complete embedding theorem. The critical p=d≥2 endpoint cannot replace this with L∞: a cutoff of log log(e/|x|) near zero lies in W¹,d on a ball and is unbounded, since its gradient has integrable d-th power r^{-d}(log(e/r))^{-d}. The d=1,p=1 L∞ case is supplied separately. ENNReal inverses here have their proper mathematical values under the verified range, not accidental zero defaults. There is no Bochner integral in the target and no classical-derivative fallback. Scalar finite-dimensional hypotheses and the full Sobolev class match the intended use.

## Mechanical checks and audit limits

`python3 tools/mfg.py coherence` was attempted read-only. It stopped at `memory_place()` with `PermissionError: Operation not permitted` on `~/WorkLocal/lean4mfg/memory.lock`, before printing any warning. Consequently this report does **not** claim a successful coherence run or a complete mechanically enumerated closure. I inspected the local definitions used in these signatures and the upstream Sobolev definitions directly; none is an argument-free Prop concealing an assumed theorem. In particular the geometry predicates carry their domain arguments and the weak-derivative constraints quantify actual tests. `tools/coherence.py:disguised_theorems` confirms the warning being checked is precisely the argument-free Prop case. The unavailable mechanical result remains a verification limitation, not evidence that there are no warnings elsewhere in the repository.

Production statement text was compared with the named challenge; the target signatures agree (including section variables). No Lean rebuild, audit recording, approval, review command, git write, or other-auditor comparison was used. The verdict concerns mathematical fidelity, not a new kernel-check certification.

Final format checks: the repository’s `comparison_table_problems` and `comparison_verdict` functions accept this report. Read-only `mfg.py preflight` passes. A direct comparison of all 22 requested production/challenge signatures found exact agreement after whitespace normalization; section variables were checked separately. These checks do not replace the blocked coherence run.

Verdict: PASS

The exponent equation forces the genuine subcritical Sobolev conjugate, and the finite uniform constant gives the full stated estimate. No zero exponent, critical infinite exponent, or infinite constant can make it vacuous.
