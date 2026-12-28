# Fidelity comparison: Log-Inverse-Density-Sublevel-Lp-Bound

Auditor: codex. Sources and premises recorded before opening the Lean declaration or challenge; no other comparison consulted.

## Source reconstruction (premises first)

GPV (2016), literature/books/GomesPimentelVoskanyan2016.pdf, §9.1, Lemmas 9.3–9.4 and proof, pp.84–85. The source uses normalized torus volume, a positive unit-mass smooth density m from the MFG solution at fixed time, and p>1. The intermediate estimate in Lemma 9.4 is ∫_{m≤1}(log(1/m))^p ≤ C+C(log∫1/m)^p, with C depending on p but not m or time. Integrability of 1/m is supplied by positive smoothness on the compact torus. The proof splits at a threshold depending only on p and uses a concave increasing extension of (log z)^p. The PDE enters only in the further bound on log∫1/m. The abstract intermediate estimate therefore has a plausible probability-space extension, which must be justified independently below. For a substituted bound log∫1/m≤A, A must be nonnegative before taking a nonintegral power.

## Binder and hypothesis inventory

Rows marked “both” apply separately to each of the two declarations; the additional rows concern the polynomial consequence.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| α : Type u (both) | ruled | plan.md section 14, general measures for Lp estimates; probability-space proof below. |
| Universe u (both) | typing | Carrier universe. |
| MeasurableSpace α (both) | typing | Sigma-algebra for the probability space. |
| p : ℝ (both) | source | Real exponent. |
| hp : 1 < p (both) | source | Range in Lemmas 9.3–9.4. |
| ∃ C : ℝ (both) | source | Constant chosen before the measure and density. |
| 0 < C (both) | source | Positive bound. |
| μ : Measure α (both) | ruled | plan.md section 14, replaces normalized torus volume. |
| IsProbabilityMeasure μ (both), including μ(univ)=1 | standing | Unit volume of the normalized torus. |
| m : α → ℝ (both) | source | Density. |
| Integrable m μ (both) | ruled | plan.md section 14: explicit part of the integrable-density extension of smooth source data. |
| ∀ᵐ x, 0 < m x (both) | ruled | plan.md section 14: a.e. version of source positivity; null sets do not affect the estimate. |
| ∫ m dμ = 1 (both) | source | Unit mass. |
| Integrable (fun x => 1 / m x) μ (both) | ruled | plan.md section 14: the genuine inverse moment supplied by positive smooth source densities. |
| x in the sublevel set and integrals (both) | typing | Bound measure-space variable. |
| K : ℝ (polynomial consequence) | source | Uniform coefficient supplied by Lemma 9.1. |
| hK : 0 ≤ K | source | Nonnegative coefficient. |
| D : ℝ | source | Quantity substituting the gradient norm. |
| γ : ℝ | source | Hamiltonian growth exponent. |
| 0 ≤ D | standing | Norms are nonnegative. |
| 1 < γ | source | Superlinear exponent range. |
| log(∫1/m) ≤ K+K D^(2(γ−1)) | source | The intermediate input obtained from Lemma 9.1. |

There is no project-defined bundle in either signature. The probability-measure class's unit-mass field is listed explicitly; it conceals no density estimate.

## Source → note → Lean and constant dependence

Read both actual declarations at `lean/AnalysisBase/Lp/RegularityInequalities.lean:243` and `:357`, and challenge lines 38 and 48. Both pairs have matching signatures. The generated note displays only the first declaration, but its Statement contains both, and both were audited. The source is the intermediate Jensen estimate in the proof of Lemma 9.4, followed by the polynomial substitution, not a claim to formalize its PDE estimates in this target.

The first ∃C precedes μ and m; the second precedes μ,m,D,γ but follows p,K. Thus no density-, time-, D-, or γ-dependent constants can be hidden. Strictly, α and its sigma-algebra precede ∃C, so the type alone locally permits dependence on that carrier. This does not invalidate the claimed uniform bound: the actual proof chooses
`C₀ = 2^p * max ((log(1+exp(p−1)))^p) 1`,
and then `C = C₀ + C₀*2^p*(K^p+1)`, both independent of α and μ. Moreover uniformity is recoverable from the polymorphic mathematical statement itself by specializing to the Borel space ℝ with the law of a measurable representative of m: the density becomes the identity function, and all moments and sublevel integrals push forward. A single C for all such probability laws works on every original space. Thus the wording “only p” and “only p,K” has an explicit mathematical witness and is not an unjustified inference from binder order alone.

Independent proof of the section-14 extension: let B=exp(p−1)>1 and z=max(1/m,B). Then z is integrable and at least B. On that ray (log z)^p is increasing and concave, and it is bounded by a p-dependent multiple of z, so its integral is genuine. Jensen gives ∫(log z)^p≤(log∫z)^p. The sublevel integrand is dominated a.e. by this nonnegative function and ∫z≤B+I where I=∫1/m. Cauchy–Schwarz on √m and 1/√m gives 1≤I; hence log I≥0 and log(B+I)≤log(1+B)+log I. The elementary power-sum inequality gives C₀(1+(log I)^p). This argument uses no torus geometry or PDE. For the second target, substitute log I≤K+K D^{2(γ−1)} and use D≥0 to obtain the stated exponent 2p(γ−1), uniformly in γ. These hypotheses express an independently useful measure-theoretic lemma, as section 14 allows.

## Vacuity, junk values and scope

The functions m≡1 on any probability space satisfy the assumptions, including K=0. A.e. positivity excludes division by zero except on null sets; totalized real logarithms at those points have no effect. Integrability of m and 1/m is assumed, I≥1 excludes log of a nonpositive inverse moment, and the conclusion explicitly includes `IntegrableOn` before the integral inequality. Real powers are taken on nonnegative bases a.e. on the sublevel set. The D=0 endpoint is legitimate because 2(γ−1)>0, as is K=0. Null-measurable level sets suffice for restricted integrals; no unsupported pointwise measurability premise is hidden.

This target explicitly concerns finite real p>1. It is not an L∞ bound: an integrable inverse density may have unbounded logarithm (e.g. normalize m(x)=√x on (0,1)). The p=1 estimate also follows directly from log t≤t−1 after normalization/Jensen and is outside this source lemma's p>1 formulation; its omission here does not produce an excess hypothesis relative to the cited lemma. No vector-target, compact-support, L∞-duality or L¹-compactness trap enters.

Verdict: PASS — both estimates faithfully capture the source's Jensen step and substitution, with justified probability-space generality and explicit uniform constants.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.
