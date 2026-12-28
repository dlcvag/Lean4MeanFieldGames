# Fidelity comparison: Lipschitz-Domain-Ehrling

Auditor: codex (OpenAI), 2026-12-03.

## Source premises recorded before reading the target note and Lean

Sources checked in the main checkout at `literature/books/foundations/` (this worktree has no literature directory). Evans2010.pdf, EvansGariepy2015.pdf and GilbargTrudinger2001.pdf are the local reading copies. Relevant Evans endpoint formulas and GT pp. 94 and 171 were also checked on rendered pages. No other auditor comparison or seeded-test fixture was read.

The source ingredients are compactness (Evans §5.7; GT Theorem 7.26) and Poincaré (Evans §5.8.1 Theorem 1, p. 290). These do not print the two requested Ehrling variants. Expected consequences on bounded Lipschitz U: for fixed exponents p,q,r in the compact embedding range and every ε>0, some Cε independent of u bounds ||u||_q by ε||Du||_p+Cε||u||_r. The weak norm must separate functions; no connectedness is necessary for this estimate. On connected U, a fixed positive-measure subset Ω′ controls constants and yields ||u||_{W¹,p}≤C(||Du||_p+||u||_{L^p(Ω′)}). C may depend on Ω′. For q=∞ compactness requires p>d; critical equality is insufficient. Infinity endpoints need direct arguments rather than false smooth density.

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
| hc : IsConnected Ω | source | Evans Poincaré ingredient assumes a connected domain; the note explicitly retains it in both derived lemmas. |
| q : ℝ≥0∞ (Ehrling) | source | Target exponent, including infinity. |
| hq1 : 1≤q (Ehrling) | source | Lq norm range. |
| hpq : p⁻¹<q⁻¹+d⁻¹ (Ehrling) | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; proof sketch below; strict compact-embedding range. |
| ε : ℝ≥0∞ (Ehrling) | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; proof sketch below; arbitrary positive small parameter, with harmless additional infinity case. |
| hε : 0<ε (Ehrling) | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; proof sketch below; excludes zero gradient coefficient. |
| C : ℝ≥0∞, existential before u | source | One nonnegative constant for the fixed domain and exponents. |
| C ≠ ⊤ | source | Finite constant; excludes a trivial infinite bound. |
| u : W1p volume Ω p, universally quantified | source | Every weak Sobolev function, not only smooth or zero-trace functions. |

## Definitions, including hidden fields

`Ambient d` really is Euclidean R^d. `HasLipschitzBoundary` expands to an existential chart at **every** frontier point. All six chart fields and `Fits` are included in the table. The positive radius and equality of open epigraph pieces exclude degenerate charts. A globally Lipschitz graph is no extra local restriction: extend a local real Lipschitz graph, then shrink the chart. Balls versus the source's cubes do not change the local condition. Conversely, a fitting chart at a frontier point places that point on the graph. Thus this is a characterization of the local graph condition, not an assumption that an extension/embedding/trace already exists. The empty set is admitted but does not make the theorem vacuous on nonempty sets.

Definition checks for `Ambient`, `ChartSpace`, `graphRegion`, `LipschitzChart`, `Fits`, and `HasLipschitzBoundary`: **body PASS; carrier/type PASS; representative independence PASS** (these are actual sets/maps); **characterization PASS** for the local graph definition, with the GT distinction below where relevant; **arbitrary-choice dependence PASS**. Charts are existential geometric witnesses, with no zero fallback or chosen theorem hidden in a Prop.

`W1p` in `Interface/Sobolev/WholeSpace.lean` abbreviates the pinned TauCeti definition, inspected in `.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/Basic.lean`. It is the closed submodule of Lp value-gradient jets satisfying all weak integration-by-parts tests (`mem_w1pSubmodule_iff`). `value` and `gradient` are projections, not classical derivatives with a zero fallback. Their Lp fields include measurability and finite norm. In finite dimension, compact smooth tests are plentiful and weak gradients are unique. The Euclidean product norm is equivalent to the source's Sobolev norm; no numerical best constant is claimed.

Definition checks for `W1p`, its value and gradient: **body PASS; carrier/type PASS; representative independence PASS; characterization PASS; arbitrary-choice dependence PASS**. Coercing an Lp class to a function can choose a representative, but every conclusion uses a.e. equality, an integral, a norm, or a zero-set measure invariant under a.e. equality. No assertion relies on a chosen pointwise value. The weak test integrals are integrable by Hölder on compact support, so the zero value of a divergent Bochner integral cannot admit fake jets.
## Source against note; note against Lean

Checked `LipschitzPoincare.lean:625,379` against the two requested challenge targets. The small-parameter theorem uses **global L¹(Ω)** as the weak norm, exactly as the note says. The second is equivalence with ||∇u||_p+||u||₁, not a norm on a separate subset: the exploratory source reconstruction’s mention of a positive-measure-subset variant is not an assertion made by this note. The two displayed targets use only the global L¹ norm. The reverse norm comparison follows from finite measure and the bounded value/gradient projections, so the phrase “equivalent norm” is justified although only its nontrivial direction is the target.

Both are tagged project lemmas, and the Fidelity section explicitly avoids attributing their exact formulas to Evans or GT. Connectedness is retained from the Poincaré ingredient and is stated in the title and Statement; these lemmas could also be proved more generally on bounded Lipschitz sets, but that true strengthening is not required to make the openly restricted project lemmas faithful.

Independent proof sketch: Poincaré and |u_Ω|≤|Ω|^{-1}||u||₁ give ||u||_{W¹,p}≤A(||∇u||_p+||u||₁), including p=∞ using its separate mean inequality. Below the finite critical exponent, choose r>q in the continuous Sobolev range and interpolate Lq between L¹ and Lr; Young’s inequality makes the gradient coefficient arbitrarily small. The case q=1 is immediate with C=1. For q=∞, p>d, compactness into L∞ and the injective bounded inclusion L∞→L¹ give Ehrling: if ||Tu||≤δ||u||_X+Cδ||JTu|| failed, normalize ||Tu_j||=1, get a bounded X sequence with JTu_j→0, extract a norm-convergent Tu_j subsequence, and use injectivity to contradict its norm 1. Absorb the full Sobolev norm using A. At p=∞ lower to finite r>d first. No identification (L∞)*=L¹ or smooth density at infinity is involved.

Cε may depend on Ω,d,p,q,ε; C in the norm inequality on Ω,d,p. Both precede the universal u, and C≠⊤ excludes vacuous infinity. ε itself may equal infinity in Lean. This is a harmless extra case: apply the finite-ε theorem with ε=1 and use monotonicity. Even if ∇u=0 and ∞·0=0, constants are still controlled by the L¹ term; the proof does not dismiss them as ∞ RHS. Thus the extra parameter is not a junk-value proof of the finite-ε result. All norms on the RHS are finite. A nonempty ball with p=q=2, ε=1/10 and nonzero smooth u supplies a substantive instance.

Strictness is necessary in the critical subdimension range: concentrate a fixed bump u_λ(x)=λ^{d/p-1}φ(λ(x-x₀)) inside Ω, p<d. Its Lp* norm and gradient Lp norm stay fixed, while its L¹ norm tends to zero. Choosing ε below their fixed ratio contradicts the critical Ehrling estimate for any Cε. At p=d≥2, the unbounded log-log example blocks q=∞; in d=1,p=1 boundedness into infinity holds but small-ε Ehrling fails by shrinking fixed-height bumps whose derivative L¹ norm stays fixed and L¹ norm vanishes. The strict hpq correctly excludes this case. Readability and scalar-target checks pass; no average, division or fderiv occurs in the headline estimates.

## Mechanical checks and audit limits

`python3 tools/mfg.py coherence` was attempted read-only. It stopped at `memory_place()` with `PermissionError: Operation not permitted` on `~/WorkLocal/lean4mfg/memory.lock`, before printing any warning. Consequently this report does **not** claim a successful coherence run or a complete mechanically enumerated closure. I inspected the local definitions used in these signatures and the upstream Sobolev definitions directly; none is an argument-free Prop concealing an assumed theorem. In particular the geometry predicates carry their domain arguments and the weak-derivative constraints quantify actual tests. `tools/coherence.py:disguised_theorems` confirms the warning being checked is precisely the argument-free Prop case. The unavailable mechanical result remains a verification limitation, not evidence that there are no warnings elsewhere in the repository.

Production statement text was compared with the named challenge; the target signatures agree (including section variables). No Lean rebuild, audit recording, approval, review command, git write, or other-auditor comparison was used. The verdict concerns mathematical fidelity, not a new kernel-check certification.

Final format checks: the repository’s `comparison_table_problems` and `comparison_verdict` functions accept this report. Read-only `mfg.py preflight` passes. A direct comparison of all 22 requested production/challenge signatures found exact agreement after whitespace normalization; section variables were checked separately. These checks do not replace the blocked coherence run.

Verdict: PASS

Both project lemmas match their note and follow from the recorded compactness/Poincaré ingredients. The small parameter precedes a finite constant independent of u; infinity is handled without false smooth density.
