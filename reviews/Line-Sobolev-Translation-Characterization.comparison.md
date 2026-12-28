# Fidelity comparison: Line-Sobolev-Translation-Characterization

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before Lean inspection

Source: literature/books/foundations/Brezis2011.pdf, Proposition 8.5 pp.208–209. For every 1<p<infinity and every u in L^p(R), u is in W^{1,p}(R) iff there exists a finite constant C with ||u(.+h)-u||_p<=C|h| for every real h. C is uniform in h and may depend on u and p; the forward implication permits C=||u'||_p. The source notes that the forward implication also holds at p=1. At p=1 the converse fails for characteristic functions of intervals (BV jumps). The p=infinity equivalence is also mathematically true, by the Lipschitz representative characterization, so any omission needs the reason required by plan section 7.

These premises were written before opening the Lean or challenge. Front matter was read first to locate the sources. The full note/code comparison follows. No other comparison or audit fixture was read.

## Binder and hypothesis table

Repeated parameter rows apply to every listed declaration that contains that parameter; body quantifiers and project bundle fields are included separately.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| p : ℝ≥0∞ | source | Source exponent. |
| hp : 1 < p | source | Source lower endpoint exclusion. |
| hp_top : p ≠ ⊤ | source | Source finite-exponent statement; project endpoint policy separately discussed below. |
| u : ℝ → ℝ | source | Input representative. |
| hu : MemLp u p volume | source | u in Lp(R). |
| g in the first existential | source | Weak derivative witness. |
| MemLp g p volume in first existential | source | Witness in Lp. |
| φ in first weak-test condition | source | Every C1 compactly supported test. |
| ContDiff ℝ 1 φ in first condition | source | C1 regularity. |
| HasCompactSupport φ in first condition | source | Compact support; whole line so no domain inclusion is missing. |
| C in forward equivalence | source | One finite translation bound. |
| 0 ≤ C in forward equivalence | typing | Harmless normalization of a norm bound. |
| h in forward equivalence | source | Every translation, with C independent of h. |
| g in second conjunct | source | Every weak derivative. |
| MemLp g p volume in second conjunct | source | Derivative belongs to Lp. |
| weak-test hypothesis in second conjunct | source | g actually differentiates u weakly. |
| φ in second weak-test hypothesis | source | Every test. |
| ContDiff ℝ 1 φ in second hypothesis | source | C1 regularity. |
| HasCompactSupport φ in second hypothesis | source | Compact support. |
| h in second conclusion | source | Every translation, sharp norm bound. |
| C in third conjunct | source | Every admissible finite bound. |
| 0 ≤ C in third conjunct | typing | Nonnegative norm-bound normalization. |
| translation-bound hypothesis in third conjunct | source | Given uniform estimate. |
| h in third hypothesis | source | Every real translation. |
| g in third existential conclusion | source | Derivative witness bounded by given C. |
| MemLp g p volume in third conclusion | source | Lp derivative. |
| eLpNorm g p volume ≤ ENNReal.ofReal C | source | Norm controlled by the same bound, as in the source proof. |
| φ in third weak-test conclusion | source | Every test. |
| ContDiff ℝ 1 φ in third conclusion | source | C1 regularity. |
| HasCompactSupport φ in third conclusion | source | Compact support. |
| x in all integrals / translated function | typing | Real evaluation/integration variable. |

## Comparison and verdict

Verdict: FAIL

This is an endpoint-policy failure, not a false theorem. `lean/AnalysisBase/Sobolev/IntervalCharacterizations.lean:892` and the corresponding target in `Challenges/AnalysisBase/Sobolev/IntervalCharacterizations.lean:75` have the same three conclusions and hypotheses. They exactly match the finite-p source and the mathematical Statement; the third conclusion makes the bound implicit in Brezis's duality proof explicit. No binder is an excess source hypothesis.

Section 7 of plan.md nevertheless says that leaving out an endpoint where the result holds, such as p=infinity, needs a reason in the note. Fidelity explains why p=1 fails and says that p<infinity is the reflexive range, but does not explain the omission of the true p=infinity endpoint or identify where it is covered. Reflexivity is a proof method, not a mathematical failure of the infinity characterization.

Concrete counterexample to treating the finite upper endpoint as necessary: take p=infinity, u(x)=sin x, g(x)=cos x. These are bounded and satisfy every weak-test identity, ||u(.+h)-u||infinity<=|h|, ||g||infinity=1, and the least translation constant is 1. More generally every bounded Lipschitz function belongs to W^{1,infinity}(R), and a bounded function with this essential-sup translation estimate has a Lipschitz representative: convolve with mollifiers to get equi-Lipschitz functions, take a locally uniformly convergent subsequence, and identify its limit with u a.e. Its weak derivative has L-infinity norm at most C. Conversely integrate the bounded derivative along each segment. Thus the omitted endpoint is a whole true case, not an isolated example. This is a counterexample to a scope/necessity rationale, not a claimed refutation of the finite-p Lean theorem. A documented reason for deferring the endpoint or a link to an endpoint result would address this audit finding.

At the lower endpoint, u=1_(0,1) has ||u(.+h)-u||1<=2|h| but its distributional derivative is a difference of delta masses, not an L1 function. That genuinely justifies excluding p=1 from the equivalence. The separate forward implication can include it, as the source notes.

Vacuity and junk: MemLp u and g plus p>=1 imply integrability against φ and φ'; ContDiff gives the actual derivative of every test; HasCompactSupport on the whole R is the correct test condition. MemLp makes eLpNorm finite, so its .toReal in the sharp bound is not turning infinity into zero. C>=0 makes ofReal faithful. Both zero functions and smooth compactly supported nonzero functions satisfy the hypotheses. Representatives can change on null sets without changing translations or the weak identities. No project structure or hidden proposition is involved.

Constants and witnesses: C may depend on u and p, but never on h. The second conjunct fixes any genuine derivative and uses its own norm. The final existential derivative may be constructed from u,p,C and the estimate, but a.e. uniqueness removes any actual choice dependence; its norm is bounded by that same C. Hölder duality uses conjugate exponents strictly between 1 and infinity, so no false identification of (L-infinity)* with L1 appears. The target is the full finite-p characterization with both sharp directions, not merely one implication or a smooth stepping stone. Independent proof: the forward estimate follows by the fundamental theorem on Sobolev representatives plus Minkowski; the converse transfers difference quotients onto tests, bounds the derivative functional on L^{p'}, and uses finite-p duality. The proof does not rely on weak compactness of arbitrary bounded L1 sets.

## Mechanical check

`python3 tools/mfg.py coherence` completed with no warning specific to these declarations and no argument-free Prop warning in this closure. Its exit status 1 was caused by two stale generated book editions; five task-status warnings concerned other papers. No compilation or audit-recording command was run, and no other comparison or audit fixture was consulted.
