# Fidelity comparison: Lipschitz-Domain-Density

Auditor: codex (OpenAI), 2026-12-03.

## Source premises recorded before reading the target note and Lean

Sources checked in the main checkout at `literature/books/foundations/` (this worktree has no literature directory). Evans2010.pdf, EvansGariepy2015.pdf and GilbargTrudinger2001.pdf are the local reading copies. Relevant Evans endpoint formulas and GT pp. 94 and 171 were also checked on rendered pages. No other auditor comparison or seeded-test fixture was read.

Evans §5.3.3, Theorem 3, p. 266: U bounded open with C¹ boundary; for every integer order k and every 1≤p<∞ and u∈W^{k,p}(U), there are smooth-up-to-the-boundary approximants converging in W^{k,p}(U). Evans–Gariepy §4.2, Theorem 4.3(i), p. 151 gives order one with Lipschitz boundary; (ii) adds uniform convergence if u is continuous on closure U. Scalar Euclidean/Lebesgue conventions apply. Neither theorem asserts density of C_c^∞(U) in the full Sobolev space. Compact support of a globally smooth extension in R^d is permissible and different. At p=∞ the assertion generally fails (a corner in |x| has a discontinuous derivative).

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
| hp : p ≠ ⊤ | source | EG Theorem 4.3(i) and Evans density have finite p. |
| u in the dense subset | source | Sobolev class being approximated by smooth restrictions. |
| f : Ambient (n+1) → ℝ, existential in subset | source | Ambient representative of a smooth-up-to-boundary function; compact support obtained by cutoff/extension. |
| ContDiff ℝ ∞ f | source | Infinite differentiability. |
| HasCompactSupport f | source | Ambient compact support, not support inside Ω. |
| value u =ᵐ[volume.restrict Ω] f | standing | Equality of Sobolev function classes on Ω. |

## Definitions, including hidden fields

`Ambient d` really is Euclidean R^d. `HasLipschitzBoundary` expands to an existential chart at **every** frontier point. All six chart fields and `Fits` are included in the table. The positive radius and equality of open epigraph pieces exclude degenerate charts. A globally Lipschitz graph is no extra local restriction: extend a local real Lipschitz graph, then shrink the chart. Balls versus the source's cubes do not change the local condition. Conversely, a fitting chart at a frontier point places that point on the graph. Thus this is a characterization of the local graph condition, not an assumption that an extension/embedding/trace already exists. The empty set is admitted but does not make the theorem vacuous on nonempty sets.

Definition checks for `Ambient`, `ChartSpace`, `graphRegion`, `LipschitzChart`, `Fits`, and `HasLipschitzBoundary`: **body PASS; carrier/type PASS; representative independence PASS** (these are actual sets/maps); **characterization PASS** for the local graph definition, with the GT distinction below where relevant; **arbitrary-choice dependence PASS**. Charts are existential geometric witnesses, with no zero fallback or chosen theorem hidden in a Prop.

`W1p` in `Interface/Sobolev/WholeSpace.lean` abbreviates the pinned TauCeti definition, inspected in `.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/Basic.lean`. It is the closed submodule of Lp value-gradient jets satisfying all weak integration-by-parts tests (`mem_w1pSubmodule_iff`). `value` and `gradient` are projections, not classical derivatives with a zero fallback. Their Lp fields include measurability and finite norm. In finite dimension, compact smooth tests are plentiful and weak gradients are unique. The Euclidean product norm is equivalent to the source's Sobolev norm; no numerical best constant is claimed.

Definition checks for `W1p`, its value and gradient: **body PASS; carrier/type PASS; representative independence PASS; characterization PASS; arbitrary-choice dependence PASS**. Coercing an Lp class to a function can choose a representative, but every conclusion uses a.e. equality, an integral, a norm, or a zero-set measure invariant under a.e. equality. No assertion relies on a chosen pointwise value. The weak test integrals are integrable by Hölder on compact support, so the zero value of a divergent Bochner integral cannot admit fake jets.
## Source against note; note against Lean

Checked `LipschitzExtension.lean:144` and its challenge. `Dense` is for the **W¹,p norm topology**, and the defining subset has exactly the three properties in the note: ambient smoothness, ambient compact support, and a.e. equality on Ω. There is deliberately no `tsupport f ⊆ Ω`. Adding that condition would change the theorem to zero-boundary density and make the stated conclusion false (the constant 1 on an interval cannot be approximated in W¹,p by interior tests). Here a compact ambient cutoff equal to 1 on closure Ω represents that constant, so the trap is avoided.

Evans’s higher-order theorem is used at order one, stated plainly in the note; EG prints exactly the first-order Lipschitz-domain case. Neither the uniform convergence assertion for continuous data nor higher orders is claimed as formalized. Ambient compact support is stronger than merely smooth on closure Ω, and follows from the extension theorem and whole-space test-function density: extend u to Eu, approximate Eu in W¹,p by f_j∈C_c∞(R^d), then restrict continuously. This independent sketch also verifies the extra ambient strength rather than assuming it from source wording.

No constants are asserted. For each u and each accuracy the approximant may depend on both, and on the fixed geometric/exponent data; `Dense` has precisely those quantifiers. The exclusion p=∞ is necessary: on (-1,1), u(x)=|x| has derivative -1 and +1 on the two sides. A continuous derivative cannot be uniformly within less than 1 of both across zero. Thus smooth functions are not W¹,∞ dense. This is a genuine endpoint obstruction, not a proof convenience.

A nonempty ball, p=1, and u=1 witness the nontrivial scope. The a.e. identity is invariant under representatives. Smoothness ensures any classical derivatives in the approximants are genuine; the Sobolev topology controls weak derivatives. No integral, zero division, L∞ duality claim, reflexivity of L¹, or unspecified vector codomain occurs. This is full density as advertised, not just existence of some test functions.

## Mechanical checks and audit limits

`python3 tools/mfg.py coherence` was attempted read-only. It stopped at `memory_place()` with `PermissionError: Operation not permitted` on `~/WorkLocal/lean4mfg/memory.lock`, before printing any warning. Consequently this report does **not** claim a successful coherence run or a complete mechanically enumerated closure. I inspected the local definitions used in these signatures and the upstream Sobolev definitions directly; none is an argument-free Prop concealing an assumed theorem. In particular the geometry predicates carry their domain arguments and the weak-derivative constraints quantify actual tests. `tools/coherence.py:disguised_theorems` confirms the warning being checked is precisely the argument-free Prop case. The unavailable mechanical result remains a verification limitation, not evidence that there are no warnings elsewhere in the repository.

Production statement text was compared with the named challenge; the target signatures agree (including section variables). No Lean rebuild, audit recording, approval, review command, git write, or other-auditor comparison was used. The verdict concerns mathematical fidelity, not a new kernel-check certification.

Final format checks: the repository’s `comparison_table_problems` and `comparison_verdict` functions accept this report. Read-only `mfg.py preflight` passes. A direct comparison of all 22 requested production/challenge signatures found exact agreement after whitespace normalization; section variables were checked separately. These checks do not replace the blocked coherence run.

Verdict: PASS

This is density of restrictions of ambient smooth compactly supported functions, exactly as the note states. It does not impose zero boundary values; exclusion of infinity is necessary.
