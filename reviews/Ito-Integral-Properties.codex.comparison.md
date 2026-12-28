# Fidelity audit: Ito-Integral-Properties

Auditor: codex. Date: 2026-12-19.

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition, sixth corrected printing, bibliography key `MR2001996` (verified against `paper_registry/Oksendal2003.toml`). This section was written before opening any of these six notes or their Lean/challenge files.

Standing setting: a probability space (Ω, F, P), nonnegative real time, finite-dimensional real state spaces. Chapter 2 defines Brownian motion starting at a deterministic x by its Gaussian finite-dimensional distributions (Definition 2.2.1, pp. 12–13); increments after s are independent of the history through s (p. 14). From p. 15 the book chooses a continuous version. Definition 3.1.2 (p. 25) uses the natural filtration, with null sets included. Section 3.3 (p. 34) also permits a larger filtration relative to which Brownian motion is a martingale.

Theorem 3.2.1 (p. 30) assumes f,g ∈ V(0,T), fixes 0 ≤ S < U < T, and states (i) interval additivity, (ii) ∫(cf+g)dB = c∫f dB + ∫g dB for each deterministic real constant c, (iii) E∫f dB=0, and (iv) F_T-measurability of ∫f dB. The identities hold almost surely. No restriction to bounded integrands or elementary processes remains. In particular S is not required to be zero.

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
| `S : ℝ≥0` | source | Lower endpoint, in all four targets. |
| `U : ℝ≥0` | source | Splitting time, only in additivity. |
| `T : ℝ≥0` | source | Finite common upper horizon. |
| `hSU : S < U` | source | The source strict lower splitting inequality. |
| `hUT : U < T` | source | The source strict upper splitting inequality. |
| `f : ℝ≥0 → Ω → ℝ` | source | Integrand in every target. |
| `hfm` | source | Joint measurability. |
| `hfa` | source | Adaptedness. |
| `hf` | source | Square integrability on [0,T]×Ω, not an assumed property of the stochastic integral. |
| Linearity `g : ℝ≥0 → Ω → ℝ` | source | Second integrand. |
| Linearity `hgm` | source | Joint measurability of g. |
| Linearity `hga` | source | Adaptedness of g. |
| Linearity `hg` | source | Square integrability of g on [0,T]×Ω. |
| Linearity `c : ℝ` | source | Every deterministic scalar, not a random variable. |
| Bound `ω` in expectation; `t`, `ω` in the linear-combination process | typing | Ordinary expectation and pointwise integrand construction. |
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

All four conclusions of Theorem 3.2.1 appear in `Challenges/AnalysisBase/Stochastic/ItoIntegralProperties.lean:28`, lines 38, 51 and 61. Items (i) and (ii) are equalities in L²(P), exactly almost-sure equalities of the real random variables; (iii) is their actual expectation; (iv) uses `AEStronglyMeasurable[ℱ T]`, existence of an ℱ_T-measurable representative. On the source's completed filtration this is the source's measurability statement. On a raw filtration the distinction matters, and the note explicitly says “version.”

The source assumes f,g∈V(0,T), and the targets retain that whole-horizon assumption, with no needless g in the targets using only f. Restriction gives integrability on every smaller interval used in item (i). The ordered splitting inequalities are exactly S<U<T; no density or conditional-mean theorem is a binder. Items (ii)–(iv) permit S≥T and the note expressly declares that interval convention. The strict interior restrictions on splitting follow the source; their equality endpoints follow immediately from the zero-length integral and are not analytic exponent endpoints omitted without reason.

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

For elementary sums, splitting a cell at U and telescoping B_b−B_a proves interval additivity; finite-sum algebra proves linearity. Left-endpoint measurability and independent centered increments give mean zero. Each cell's stochastic integral is ℱ_T-measurable. Approximate f and g on [0,T] in product L² and restrict the approximants to the relevant subintervals; restriction cannot increase that error. The isometric stochastic extensions converge in L²(P). Addition and multiplication by a fixed scalar are continuous, expectation is continuous on L² of a probability space, and the ℱ_T-measurable L² classes form a closed subspace. This proves each conclusion for all admitted integrands, not only elementary ones.

Canonical Brownian motion, f≡1, g≡2 and for example S=0,U=1,T=2 meet the hypotheses and give nonzero random increments. They show both interval additivity and linearity have substantive content. Mean zero is not a nonintegrable Bochner fallback: L²(P)⊂L¹(P). The representative witness in (iv) may depend on B,ℱ,P,S,T,f, which is exactly the permitted dependence in the source; it is not claimed to be jointly selected for all times. No constants are existentially chosen in the other conclusions. Readability and the standard traps pass.

Verdict: PASS — the four targets faithfully represent all four parts of Theorem 3.2.1, with the representative and empty-interval conventions disclosed in the note.

## Mechanical checks and scope of this verdict

The current export was checked as current before running `mfg.py coherence`. It reported **no warning lines**, and the same `coherence.disguised_theorems` detector applied to every named target's exported local closure returned no argument-free Prop warnings. No bundled assumption is an unproved headline theorem in disguise. Coherence did report two unrelated failures: the built book edition and built status edition are out of date; it also reported the project-wide backlog of 430 upstream declarations without notes. Those generated outputs were not changed.

These declarations are currently in the named challenge files, with `sorry` proofs and ledger evidence `stated`; corresponding production proof modules are absent in this checkout. This verdict concerns statement fidelity and mathematical validity, not a checked proof or a successful challenge comparison. No build, audit recording, approval, review, or writing git command was run. Other auditors' comparisons were not read. The source citations were checked in the local PDF, including its standing conventions; the isometry/example page was also rendered and inspected. `mfg.py audit-form` checked this comparison successfully; its verdict line and binder tables passed.
