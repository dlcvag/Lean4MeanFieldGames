# Fidelity comparison: Heat-Duhamel-Nonhomogeneous-Problem

Auditor: codex. Source: `literature/books/foundations/Evans2010.pdf`, Evans, *Partial Differential Equations*, second edition (2010). The cited source pages and Appendix A conventions were inspected before the Lean/challenges. Citation-locating excerpts from the notes were seen first; the premises below were written before examining their complete statements. No other comparison was consulted.

## Source premises recorded first

Evans §2.3.1(c), equation (13), pp.49–51, Theorem 2 p.50 (PDF pp.65–67): fix positive dimension n. For every compactly supported f∈C^{2,1}(R^n×[0,∞)), define u(x,t)=∫₀ᵗ∫_{R^n} Φ(x−y,t−s)f(y,s)dy ds for t>0. Then u∈C^{2,1}(R^n×(0,∞)), u_t−Δu=f at every positive time and spatial point, and u(x,t)→0 as (x,t)→(x₀,0) with t>0, for every x₀. No assumption f(x,0)=0 is present. By Appendix A.3 p.702, the regularity means joint continuity of u,D_xu,D_x²u,u_t, not second time or mixed space-time derivatives. The compact support lies in the closed half-space, and may meet t=0.

Verdict: PASS

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| `n : ℕ` | ruled | Positive dimensions are source-standing; the explicit n=0 extension is allowed by plan.md section 14 Euclidean setting, with independent proof below. |
| `f` | source | Arbitrary real forcing on the closed positive-time half-space, encoded as a total curried function. |
| `hfx` | source | For every t≥0, the spatial slice is C². |
| `hft` | source | For every x, the temporal slice is C¹ within [0,∞). |
| `hf_cont` | source | Joint continuity of f on the closed half-space. |
| `hfx_cont` | source | For every coordinate i∈Fin n, joint continuity of the first spatial partial. |
| `hfxx_cont` | source | For every pair i,j∈Fin n, joint continuity of the second spatial partial. |
| `hft_cont` | source | Joint continuity of the within-[0,∞) time derivative. |
| `hsupp` | source | Compact closure of nonzero values restricted to nonnegative time; may meet t=0. |
| Integrability conclusion `x` | source | Every point of ℝⁿ; integrability is implicit in source formula (13). |
| Integrability conclusion `t` | source | Every real time. |
| Integrability conclusion `0<t` | source | The formula is asserted at positive time. |
| Inner integrability `s` | source | Every intermediate time. |
| Inner integrability `s∈(0,t)` | source | The Gaussian has strictly positive elapsed time. |
| Spatial-regularity conclusion `t` | source | Every time. |
| Spatial-regularity conclusion `0<t` | source | C² at positive time. |
| Temporal-regularity conclusion `x` | source | Every spatial point; C¹ on (0,∞). |
| Derivative-continuity conclusion `i` | source | Every spatial coordinate. |
| Derivative-continuity conclusion `j` | source | Every second-derivative coordinate. |
| PDE conclusion `x` | source | Every spatial point. |
| PDE conclusion `t` | source | Every real time. |
| PDE conclusion `0<t` | source | Open half-space equation. |
| Initial-limit conclusion `x₀` | source | Every point on the initial face. |
| `heatDuhamel` definition parameter `n` | typing | Same dimension, inferred from f. |
| `heatDuhamel` definition parameter `f` | source | The prescribed forcing. |
| `heatDuhamel` definition parameter `x` | source | Point at which the formula is evaluated. |
| `heatDuhamel` definition parameter `t` | source | Evaluation time; theorem only uses t>0. |
| `heatDuhamel` integral variable `s` | source | Time integration variable in formula (13). |
| `heatDuhamel` integral variable `y` | source | Spatial integration variable in formula (13). |
| `heatKernel` parameter `n` | ruled | Source dimension with the explicit n=0 extension justified under plan.md section 14 above. |
| `heatKernel` parameter `x` | source | Spatial input to the Gaussian. |
| `heatKernel` parameter `t` | source | Time input to the Gaussian; positive except for a null integration endpoint. |

## Source against note and Lean

The hypothesis and all three substantive source conclusions are preserved in `lean/PDEBase/Parabolic/HeatDuhamel.lean:1888`: full parabolic C^{2,1} regularity, the nonhomogeneous PDE, and the joint initial limit along positive times. The note accurately lists every slice and joint-continuity clause. In particular it does not replace C^{2,1} by joint C², require f(·,0)=0, or merely prove a fixed-x initial limit. Its explicit inner and outer integrability clauses make the source's integral formula meaningful. The support hypothesis is exactly compact support relative to the closed half-space: `{p: 0≤p.2 and f(p)≠0}` lies in a closed ambient half-space, so ambient and subspace closure agree. It does not constrain arbitrary total-function values at negative times.

No challenge is supplied. The note's explanation that the two definitions remain outside Spec is stale: both are now in `lean/PDEBase/Spec/Parabolic/Heat.lean`, a move recorded in `docs/SPEC_CHANGES.md`. The definitions and the theorem's signatures themselves agree with the mathematical Statement. This maintenance detail does not weaken the audited theorem.

Constants and witnesses: the conclusion contains no arbitrary existence witness u; it refers to the fixed Duhamel formula. No output constants occur. Bounds used in the proof may depend on f and its compact support but introduce no source restriction. The joint initial limit holds for each x₀ without any new condition on x₀.

## Independent proof, including the zero-dimensional extension

For n>0 write the formula after convolution change of variables as ∫₀ᵗ∫Φ(y,s)f(x−y,t−s)dy ds. Compact support and continuous f and partial derivatives give uniform bounds. Positivity and unit Gaussian mass bound the integrals by t times these bounds. Differentiation under the integral transfers the first two spatial derivatives to f; the time derivative has the usual f(x−y,0) boundary term. Truncating s≥ε and integrating by parts in space, using Φ_s=ΔΦ, yields u_t−Δu=f after ε→0; the Gaussian approximate identity justifies the limit. Dominated convergence gives joint continuity of the displayed derivatives. Finally |u(x,t)|≤t‖f‖∞ gives the joint zero initial limit. This uses only the regularity printed in Evans.

For n=0, EuclideanSpace ℝ (Fin 0) is the one-point space with volume one. The Gaussian equals 1 and the Laplacian sum is empty, so u(t)=∫₀ᵗf(s)ds. The fundamental theorem of calculus gives u′=f, continuity gives the asserted initial limit and time regularity, and all spatial clauses are automatic. Thus the explicitly disclosed Euclidean-dimension extension is true under plan.md section 14, not a hidden weakening.

## Definition verdicts and traps

`heatKernel`: body PASS on t>0, where it is exactly the normalized Gaussian; carrier/type PASS on finite-dimensional Euclidean space; representative independence PASS (no quotient); characterization PASS for the positive-time kernel used here; choice dependence PASS (explicit algebraic formula, no chosen solution). Its totalized formula at nonpositive elapsed time is not Evans's zero extension, as the note discloses. Only the time-integration endpoint s=t sees elapsed time zero, a null set; changing that value does not change the integral. No conclusion differentiates the kernel there.

`heatDuhamel`: body PASS, the iterated spatial integral and oriented interval integral are exactly formula (13) for t>0; carrier/type PASS, real functions with the theorem's finite-dimensional domain; representative independence PASS since Bochner integrals depend only on almost-everywhere values and all data are pointwise continuous in the stated domain; characterization PASS as the actual explicit solution, not an arbitrary function consistent with the PDE; choice dependence PASS under these hypotheses, since the integrability clauses exclude the nonintegrable-integral zero fallback. There is no choice operator in its body.

Non-vacuity: f=0 satisfies all assumptions, and so does a smooth product φ(x)ψ(t) with compact support and ψ(0)≠0, showing that nonzero initial forcing is allowed. Inner integrability is asserted for 0<s<t, and the outer integrability clause covers the complete interval up to null endpoints. The parabolic regularity conclusion supplies genuine `deriv` and twice `fderiv` at every PDE point. The half-space initial-limit filter is nontrivial even for n=0. Time positivity guards all denominators and Gaussian real powers where used analytically. The support is in the full closed half-space, not a mistaken interpretation of `HasCompactSupport` under a restricted measure; no open-set C_c density claim is made. There is no L∞ duality, vector-valued target or L¹ weak compactness claim. The target is Evans's complete nonhomogeneous solution theorem, in standard readable PDE terms.


## Mechanical coherence and verification scope

`python3 tools/mfg.py coherence` was run read-only by the coordinating auditor. It exited 1 because the built book edition and built status edition are out of date. Its only named warnings concerned the unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters open tasks; it also reported 388 upstream declarations without notes in aggregate. It emitted no warning naming this statement and no nullary-Prop warning. The statement and every project-defined object it uses were inspected for hidden assumptions; no fixed zero-argument proposition is assumed here. This is a source/statement fidelity audit, not a fresh compilation or kernel replay. No audit/approval command, source edit or git-writing command was run.
