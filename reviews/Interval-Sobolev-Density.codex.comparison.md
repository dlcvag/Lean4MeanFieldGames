# Fidelity comparison: Interval-Sobolev-Density

Auditor: codex (OpenAI), 4 December 2026. Scope: the requested theorem and its defining predicates. No other auditor comparison consulted.

## Source premises reconstructed before reading the note or Lean

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), section 8.2, definition and conventions on printed pages 202–203, Theorem 8.7 and Remark 9 on page 211, proof on pages 211–212. Checked directly in the main checkout's `literature/books/foundations/Brezis2011.pdf` (PDF pages 217–218 and 226–227); this worktree has no literature directory.

The standing domain is an open interval I=(a,b), possibly unbounded. The scalar field is real and the measure is Lebesgue measure. For every exponent 1 ≤ p < ∞ and every u in W^{1,p}(I), there exists a sequence u_n in C_c^∞(ℝ) whose restrictions converge to u in W^{1,p}(I). Membership means u belongs to L^p(I) and there exists g in L^p(I) with ∫_I u φ′ = −∫_I g φ for every φ in C_c^1(I). The derivative g is unique almost everywhere. The norm is the sum of the two L^p norms (or an equivalent norm). Thus convergence must control both u_n−u and u_n′−g.

All u and admissible p are universally quantified. The approximating sequence may depend on I, p and u, and represents the same assertion for any almost-everywhere representative of u or g. No convergence rate or uniform bound independent of u is promised. There is no zero-trace assumption. Supports are compact in ℝ, not required to be contained in I; Remark 9 expressly distinguishes these claims. The endpoint p=1 is included and p=∞ excluded by the source itself.

## Verdict

Verdict: PASS — the current production theorem and independent challenge faithfully state the explicitly disclosed bounded-interval case of Theorem 8.7. The authored Statement and Fidelity agree with them. There is a stale generated display, detailed below, and the mechanical coherence run could not complete under the sandbox; neither is evidence of a mathematical defect in the current statement.

## Binder and hypothesis table

The production declaration is in `lean/AnalysisBase/Sobolev/IntervalExtension.lean:927`; its signature agrees with the target in `Challenges/AnalysisBase/Sobolev/IntervalExtension.lean`. Rows include nested binders and conclusion witnesses, not merely the outer telescope.

| Binder or hypothesis | Classification |
|---|---|
| `a : ℝ` (finite left endpoint) | ruled (plan.md section 7, Restricted statements and project lemmas, 22 November 2026: explicitly disclosed bounded-interval restriction) |
| `b : ℝ` (finite right endpoint) | ruled (plan.md section 7, Restricted statements and project lemmas, 22 November 2026: explicitly disclosed bounded-interval restriction) |
| `hab : a < b` | standing |
| `p : ℝ≥0∞` (encoding of the source exponent) | typing |
| `hp : 1 ≤ p` | source |
| `hp_top : p ≠ ⊤` | source |
| `u : ℝ → ℝ` (representative of the source function, arbitrarily extended off I) | typing |
| `g : ℝ → ℝ` (representative of its weak derivative, arbitrarily extended off I) | typing |
| `hu : MemLp u p (volume.restrict (Ioo a b))` | source |
| `hg : MemLp g p (volume.restrict (Ioo a b))` | source |
| `hweak`: integration-by-parts identity for every admissible test | source |
| test `φ : ℝ → ℝ` inside `hweak` | source |
| test `ContDiff ℝ 1 φ` | source |
| test `HasCompactSupport φ` | source |
| test `tsupport φ ⊆ Ioo a b` | source |
| `x : ℝ` bound in the two weak-derivative integrals | typing |
| existential sequence `φ : ℕ → ℝ → ℝ` in the conclusion | source |
| `n : ℕ` in the smoothness assertion | source |
| `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ n)` | source |
| `n : ℕ` in the compact-support assertion | source |
| `HasCompactSupport (φ n)` | source |
| `n : ℕ` in the function-error limit | source |
| `x : ℝ` in the function-error norm integrand | typing |
| function-error `Tendsto ... atTop (𝓝 0)` | source |
| `n : ℕ` in the derivative-error limit | source |
| `x : ℝ` in the derivative-error norm integrand | typing |
| derivative-error `Tendsto ... atTop (𝓝 0)` | source |

There are no project-defined structures or bundles in the target signature, hence no hidden fields to classify. The ambient real scalar field, Lebesgue measure and almost-everywhere interpretation are the source's standing conventions. Global representatives add no mathematical regularity requirement: any representative on I extends by zero outside I.

## Source against note; note against Lean

The bibliography key `brezisFunctionalAnalysisSobolev2010` has year 2011 in `bibliography/mfgv10_nn.bib`; despite its spelling it resolves to the correct book. The page and theorem citation are correct. The bounded-domain restriction is explicit in the Statement and the Fidelity section expressly says that the source covers any open interval. It therefore meets the section 7 restricted-case ruling; this is not full coverage of Brezis 8.7 on unbounded intervals.

The authored Statement exactly matches the current signature: all finite p ≥ 1, arbitrary representatives u and g with the correct weak identity, smooth global approximants, and convergence of both errors. `p ≠ ⊤` with `1 ≤ p` encodes precisely finite p ≥ 1. The order used in `ContDiff` is infinity in ℕ∞ embedded in WithTop ℕ∞, expressing all finite orders, not the extra analytic order. The smoothness repair is recorded in `docs/SPEC_CHANGES.md`, 29 November 2026.

**Generated-display discrepancy:** the note's `generated:start` block still prints `∀ n, ContDiff ℝ 1 (φ n)`. This is a stale, strictly weaker display, not the current theorem signature. The authored Statement, Fidelity, actual Lean theorem and challenge all require C∞. The display should be regenerated separately; this audit changes no note. The PASS concerns the current theorem and authored mathematical contract, not the accuracy of that generated excerpt.

## Definitions, representatives and junk values

Although this is a theorem audit, the predicates in its contract were checked separately:

- **Bodies: PASS.** Mathlib's `MemLp` is finiteness of `eLpNorm`; the latter assigns infinity to functions that are not almost everywhere strongly measurable. Thus the assumptions supply both measurability and genuine finite Lp norms. `HasCompactSupport` refers to ordinary topological compact support, and the extra `tsupport` containment supplies the correct test class. `ContDiff` and `deriv` express classical real smoothness and differentiation.
- **Carriers/types: PASS.** Real functions and restricted Lebesgue measure encode the real one-dimensional source. ENNReal-valued norms introduce no extra exponents because the hypotheses exclude 0 and infinity.
- **Independence of representatives: PASS.** Both weak integrals and both error seminorms are unchanged by changes on null sets in I. Changes outside I, or at a and b, are immaterial. A pair of representatives need not be continuous; no such excess hypothesis is present.
- **Characterization: PASS.** Global C¹ tests whose topological support is compactly contained in I are exactly the zero extensions of C_c¹(I). Their weak identity, with the two MemLp assumptions, characterizes W^{1,p}(I), rather than an arbitrarily selected subclass.
- **Arbitrary choices: PASS.** The contract contains no chosen representative, fallback branch or `Classical.choose`. The sequence is existential, as in the source. Choices of cutoff and mollifier in a proof need not be canonical.

There is no junk-integral loophole: on a bounded interval, Lp membership with p ≥ 1 implies L¹ membership. A compactly supported C¹ test and its derivative are bounded, so both integrands are integrable. For a < b, the interval integral agrees with the integral over I up to the null endpoints. All derivatives in the contract are applied to differentiable functions: C¹ tests or C∞ approximants. The errors belong to Lp because smooth functions and their derivatives are bounded on the compact closure of I. Their ENNReal norm convergence to zero is equivalent to ordinary real norm convergence. No division by zero or `toReal ∞` fallback enters the target.

## Witness dependencies, nonvacuity and independent proof sketch

The sequence may depend on a, b, p, u and g. Dependence on the supplied representative g adds no restriction: weak derivatives are unique almost everywhere, and the limiting norm is invariant under such changes. There is no claimed universal rate, constant or common support across all u. This matches the source.

The hypotheses are satisfiable: take a=0, b=1, p=1, u=g=0. The weak identity has two zero integrals; the identically zero sequence satisfies the conclusion. Nonzero examples include u=1, g=0 on (0,1): a smooth compactly supported function equal to one near [0,1] gives a constant approximating sequence. Thus there is no hidden zero-boundary condition.

Independent proof sketch for the disclosed restriction: reflect a Sobolev representative across the two finite endpoints and multiply by a smooth cutoff equal to one near [a,b]. This yields a compactly supported W^{1,p}(ℝ) extension U with weak derivative G and the required restrictions. Convolve with a smooth normalized compactly supported approximate identity. Each convolution is smooth and compactly supported, its derivative is the convolution with G, and both convolutions converge in Lp for 1 ≤ p < ∞. Restricting decreases the Lp error. This proves the actual target without assuming the conclusion or adding representative regularity. The production proof uses precisely these ingredients.

The missing endpoint p=∞ is excluded by Brezis, not accidentally dropped. For example u(x)=|x| on (-1,1) has weak derivative sign(x). No continuous derivatives can approach this jump in essential supremum: error less than 1 would force incompatible one-sided values at zero. Hence smooth density in the stated norm fails at that endpoint.

## Readability, weak targets, known traps and mechanical checks

The statement uses standard mathematical hypotheses and proves both parts of the Sobolev norm convergence, rather than only Lp density. The only restriction is the declared bounded interval. Compact support of approximants is correctly in ℝ, with no requirement that it lie in I. Compact containment in I is imposed on the weak tests, where it belongs. No scalar duality, vector-valued target, weak subsequence extraction or L¹ compactness claim appears.

Attempted `python3 tools/mfg.py coherence` without `--write`. It terminated before computing warnings with `PermissionError` opening `~/WorkLocal/lean4mfg/memory.lock`. Consequently no completed mechanical warning report is available, and this audit does not claim one. Inspection of `tools/coherence.py` shows that its disguised-theorem check examines non-theorem project declarations in each target's local closure for argument-free Prop values. The target signature uses only Mathlib predicates and no local project definitions or closed Prop assumptions, so no such hidden hypothesis occurs here. This is a direct statement inspection, not a substitute claim that coherence ran successfully.

No compilation or kernel replay was performed for this fidelity-only audit. No other comparison was read, no audit record command was run, and only this comparison file was changed.
