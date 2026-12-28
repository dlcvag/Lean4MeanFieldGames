# Fidelity audit: Ito-Integral-Brownian

Auditor: codex. Date: 2026-12-19.

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition, sixth corrected printing, bibliography key `MR2001996` (verified against `paper_registry/Oksendal2003.toml`). This section was written before opening any of these six notes or their Lean/challenge files.

Standing setting: a probability space (Ω, F, P), nonnegative real time, finite-dimensional real state spaces. Chapter 2 defines Brownian motion starting at a deterministic x by its Gaussian finite-dimensional distributions (Definition 2.2.1, pp. 12–13); increments after s are independent of the history through s (p. 14). From p. 15 the book chooses a continuous version. Definition 3.1.2 (p. 25) uses the natural filtration, with null sets included. Section 3.3 (p. 34) also permits a larger filtration relative to which Brownian motion is a martingale.

Example 3.1.9 (pp. 29–30) assumes B₀=0 and gives, for every t ≥ 0, ∫₀ᵗ B_s dB_s = (B_t²-t)/2. Brownian motion has the preceding standing measurability, continuity and independent-increment assumptions. Square integrability of the integrand on each finite interval follows from E[B_s²]=s. The proof uses left-step approximations and convergence of quadratic variation to t in L²; neither convergence is a premise of the example.

For the scalar integral, V(S,T) means joint Borel-times-F measurability, adaptedness at every time, and finite E∫_S^T f² dt (Definition 3.1.4, p. 25). Elementary sums use left-endpoint measurable coefficients and Brownian increments; density and the isometry define an approximation-independent L²(P) limit (pp. 26–29). Integral identities are almost-sure equalities for each fixed choice of times and integrands, not an assertion of simultaneous pointwise equality on an uncountable set.

## Binder and hypothesis table

Rows shared by several targets apply to each occurrence of that binder. Internal bundle fields are expanded explicitly; they are not extra hypotheses of the headline theorem.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| `Ω : Type*` | standing | Arbitrary sample space; the universe level is typing only. |
| `mΩ : MeasurableSpace Ω` | standing | Ambient σ-algebra F. |
| `P : Measure Ω` | standing | Probability measure in the source; probability is entailed by the Brownian law, rather than a separate instance binder. |
| `B : ℝ≥0 → Ω → ℝ` | source | Real Brownian driver, started at zero. |
| `ℱ : Filtration ℝ≥0 mΩ` | ruled (plan.md section 14) | An arbitrary compatible filtration; see the proof sketch below. The source natural filtration is included. |
| `ℱ.seq` | standing | One σ-algebra at each nonnegative time. |
| `ℱ.mono'` | standing | Increasing family of σ-algebras. |
| `ℱ.le'` | standing | Each time σ-algebra is contained in the ambient one. |
| `hB : IsFilteredPreBrownianReal B ℱ P` | ruled (plan.md section 14) | The Brownian law, adaptedness and independence from the chosen past; no conclusion is smuggled into this bundle. |
| `hB.toIsPreBrownianReal` | source | Real Brownian finite-dimensional distributions. |
| `hB.hasLaw`, universally quantified finite set `I` of times | source | The pushforward of the vector of values is the standard Brownian projective law. |
| `HasLaw.aemeasurable` for each `I` | standing | Finite collections of random variables are measurable (hence a.e. measurable). |
| `HasLaw.map_eq` for each `I` | source | The actual Gaussian finite-dimensional distribution equality, including B₀=0 a.s. |
| `hB.adapted`, for every time `t` | standing | B_t is ℱ_t-measurable. |
| `hB.indep_sub`, every `s`, `t`, and `s ≤ t` | source | Future increment is independent of the past; p. 14 after (2.2.11). |
| `hBm : Measurable (Function.uncurry B)` | standing | Joint measurability supplied by the source continuous-version convention; needed explicitly after dropping path continuity. |
| `t : ℝ≥0` | source | Every finite nonnegative upper time. |
| a.e. conclusion variable `ω` | typing | Equality of random variables modulo P-null sets for each fixed t. |
| Internal `ElementaryGen ℱ S T` | source | An auxiliary elementary generator, not a hypothesis restricting the final integrand. |
| `ElementaryGen.a : ℝ≥0` | source | Left endpoint of a cell. |
| `ElementaryGen.b : ℝ≥0` | source | Right endpoint of a cell. |
| `ElementaryGen.e : Ω → ℝ` | source | Random coefficient. |
| `ElementaryGen.le_a : S ≤ a` | source | Cell begins in the integration interval. |
| `ElementaryGen.a_le_b : a ≤ b` | source | Ordered cell; a=b contributes zero. |
| `ElementaryGen.b_le : b ≤ T` | source | Cell ends in the integration interval. |
| `ElementaryGen.measurable_e : Measurable[ℱ a] e` | source | Coefficient is measurable at the left endpoint. |
| `ElementaryGen.bounded_e : ∃ C, ∀ ω, abs (e ω) ≤ C` | source | Bounded elementary functions of Lemma 3.1.5; C depends on the generator, not a common bound on all integrands. |
| Internal finite linear-combination coefficients in `ElementaryGen →₀ ℝ` | typing | Represents the finite sums of (3.1.9); overlapping cells may be refined into a partition. |
| `itoClass.carrier` witness `f`, its joint measurability, adaptedness and a.e. equality to the class | source | The quotient formulation of Definition 3.1.4, not a new hypothesis on a target. |
| `itoClass.zero_mem'` | typing | Closure under zero is proved in the definition, not an assumption. |
| `itoClass.add_mem'` | typing | Closure under addition is proved in the definition, not an assumption. |
| `itoClass.smul_mem'` | typing | Closure under scalar multiplication is proved in the definition, not an assumption. |

## Source against note; note against Lean

`Challenges/AnalysisBase/Stochastic/ItoBrownianIntegral.lean:30` is exactly the note's formula: I₀ᵗ(B)=B_t²/2−t/2 almost surely. Its hB gives B₀=0 a.s.; no term B₀² has been silently omitted. Time t is nonnegative, the factor is 1/2 and the correction has the minus sign. Joint measurability hBm is present in the note as well as Lean. It replaces a consequence of the source's continuous-version convention; it is not an additional restriction on that source model. In particular this is a theorem for every t separately, not equality of chosen representatives at every (t,ω).

The enlargement from the source's chosen continuous natural-filtration motion to a compatible pre-Brownian motion is permitted by `plan.md` section 14: it is a useful probability/L² setting for multidimensional coordinate integrals. It is justified directly, rather than by treating the unapproved entries in `docs/SPEC_CHANGES.md:1341` as authorization. Every argument uses Gaussian finite-dimensional laws and independence of future increments from ℱ_s, not continuous sample paths. The original source process with its completed natural filtration satisfies these assumptions; measurable null-set augmentation does not change independence. The measure binder is not an allowance for arbitrary nonprobability mass: `HasLaw` of even a singleton time pushes P to a probability law, hence P(Ω)=1.

## Definition, representative and junk-value checks

The bodies were read in `lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34` and `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64`–`itoIntegral` at line 160. The inherited law was checked in `.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/Basic.lean:75` and `HasLaw` in `.lake/packages/mathlib/Mathlib/Probability/HasLaw.lean:39`.

| Definition | Body | Carrier/type | Independence of representatives | Characterizes the intended object | Arbitrary choice |
|---|---|---|---|---|---|
| `IsFilteredPreBrownianReal` | PASS: Brownian law, adaptedness, independent future increments | PASS: real process on nonnegative time | PASS: law is a.e.-invariant; adaptedness is separately required of the actual representative | PASS: compatible pre-Brownian driver, not path continuity | PASS: no choice |
| `timeVolume` | PASS: comap of real Lebesgue measure, restricted to Icc | PASS: measure on ℝ≥0 | PASS: not a quotient construction | PASS: ordinary nonnegative-time Lebesgue interval measure | PASS: no choice |
| `itoClass` | PASS: existence of a jointly measurable adapted representative | PASS: submodule of product L² | PASS: membership uses a.e. equality | PASS: the quotient of V(S,T) | PASS: existential witness does not select a value |
| `ElementaryGen` and `.process` | PASS: bounded left-measurable e times 1_[a,b) | PASS: finite-time scalar elementary generators | PASS: different presentations are handled by the embedding and isometry | PASS: bounded elementary processes after finite sums and partition refinement | PASS: no choice of partition enters the final integral |
| `.toLp` and `.integral` | PASS on the admissible domain: class of the process and class of e(B_b−B_a) | PASS: product L² and L²(P), respectively | PASS: `MemLp.toLp` is a.e.-quotiented | PASS under the hypotheses; bounded e times a Gaussian increment is L² | PASS on-domain: their non-MemLp zero branches are not used |
| `elementaryEmbedding`, `elementaryIntegral` | PASS: matching finite linear combinations | PASS: linear maps from finitely supported coefficients | PASS: the elementary isometry identifies the kernel of the embedding with the kernel of the integral | PASS: the source's elementary stochastic sums | PASS: no presentation-dependent answer |
| `elementaryClosure` | PASS: topological closure of the elementary range | PASS: closed submodule of product L² | PASS: uses L² classes | PASS for every admitted integrand, by the density argument below | PASS: no selection |
| `itoIntegralCLM` | PASS on-domain: `extendOfNorm` of the elementary integral | PASS: continuous linear map into complete L²(P) | PASS: it factors through the embedding kernel and extends uniquely from a dense range | PASS: unique continuous extension in Definition 3.1.6 | PASS on-domain: norm bound C=1 and density make the extension unique |
| `itoIntegral` | PASS on-domain: applies the extension to the integrand's class | PASS: L²(P) | PASS: changing f on a product-null set does not change the class or integral | PASS: the source's L²-limit integral, not merely an arbitrary continuous map | PASS on-domain: MemLp and closure tests succeed |

The elementary isometry follows by refining all cells to one partition: cross terms have conditional mean zero, and each diagonal term is E[e²](b−a). Consequently the norm bound needed by `extendOfNorm` is 1. Its Mathlib implementation was read in `.lake/packages/mathlib/Mathlib/Analysis/Normed/Operator/Extend.lean:100`: the guard is a norm bound, not a test that B is Brownian. In particular its off-domain behavior should not be inferred just from the word “otherwise” in the specification's docstring. On the audited domain the bound and unique extension hold, so that distinction cannot trivialize these targets.

Density does not assume the target theorem: truncate the jointly measurable adapted integrand, regularize from earlier times, and approximate by left-step processes; the errors tend to zero in product L². For an arbitrary filtration, the time integral of past values has an ℱ_t-measurable version (approximate/conditionally project in the sub-σ-algebra); choosing these on a countable dense set and taking left limits gives adapted continuous regularizations. This is the measurability subtlety expressly mentioned on source p. 27. It supplies elementary approximations without assuming completeness or right continuity of the filtration. The elementary isometry makes their stochastic integrals Cauchy with a unique, approximation-independent limit. This proves that the two outer zero branches in `itoIntegral` are inactive for V integrands. This audit uses that mathematical argument, not the unproved density challenge as an axiom.

Icc versus half-open elementary cells changes only time-null endpoints. If S≥T, `timeVolume S T` is zero, and its L² space and elementary closure are zero; the integral really is the integral over a zero-length/empty set. This is a declared extension of the interval convention, not a disguised positive-time theorem proved by junk. All stochastic outputs lie in L²(P). On a probability space they are L¹, and their squares are L¹; the ordinary expectations are therefore genuine integrals. There is no `fderiv`, division by a potentially zero variable, compact-support issue, L∞ duality claim, or L¹ weak compactness argument. The only vector spaces used here are real finite-dimensional spaces or the Hilbert space L².
## Independent validity sketch, nonvacuity and conclusion dependencies

For a uniform partition 0=t₀<⋯<t_N=t, the left-step integrand has mean squared error ∑(Δt)²/2=t²/(2N). Its coefficients B_{t_j} are unbounded but L²: truncate the coefficients and use Gaussian increment independence to recover the stochastic sum as the L² limit of bounded elementary integrals. Algebra gives ∑B_{t_j}ΔB_j=(B_t²−B₀²−∑(ΔB_j)²)/2. Independence and the Gaussian fourth moment give variance 2∑(Δt)² for ∑((ΔB_j)²−Δt), so the sum of squares converges to t in L². Taking limits gives the asserted formula. No convergence premise has been assumed in the target.

hBm, adaptedness and E[B_s²]=s imply B∈V(0,t), with E∫₀ᵗ B_s² ds=t²/2. This rules out the integral's zero fallbacks. The right side lies in L² by the Gaussian fourth moment; division is by the nonzero constant 2. At t=0 both sides are zero a.s., including possible exceptional sample points with B₀≠0. At t>0 on canonical Wiener space the output has variance t²/2, so the result is nonvacuous and is not an identity of junk zeros. There are no chosen constants or existential witnesses in the conclusion; the null exceptional set may depend on the fixed t, as in the source. Uniform rather than arbitrary partitions occur only in this validity sketch, not as a restriction in the statement. Known traps listed in section 7 do not occur.

Verdict: PASS — the target states Example 3.1.9 with the correct starting value, sign, coefficient, integrability and almost-sure quantifiers.

## Mechanical checks and scope of this verdict

The current export was checked as current before running `mfg.py coherence`. It reported **no warning lines**, and the same `coherence.disguised_theorems` detector applied to every named target's exported local closure returned no argument-free Prop warnings. No bundled assumption is an unproved headline theorem in disguise. Coherence did report two unrelated failures: the built book edition and built status edition are out of date; it also reported the project-wide backlog of 430 upstream declarations without notes. Those generated outputs were not changed.

These declarations are currently in the named challenge files, with `sorry` proofs and ledger evidence `stated`; corresponding production proof modules are absent in this checkout. This verdict concerns statement fidelity and mathematical validity, not a checked proof or a successful challenge comparison. No build, audit recording, approval, review, or writing git command was run. Other auditors' comparisons were not read. The source citations were checked in the local PDF, including its standing conventions; the isometry/example page was also rendered and inspected. `mfg.py audit-form` checked this comparison successfully; its verdict line and binder tables passed.
