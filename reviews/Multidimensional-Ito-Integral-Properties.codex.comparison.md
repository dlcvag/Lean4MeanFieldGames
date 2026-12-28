# Fidelity audit: Multidimensional-Ito-Integral-Properties

Auditor: codex. Date: 2026-12-19.

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition, sixth corrected printing, bibliography key `MR2001996` (verified against `paper_registry/Oksendal2003.toml`). This section was written before opening any of these six notes or their Lean/challenge files.

Standing setting: a probability space (Ω, F, P), nonnegative real time, finite-dimensional real state spaces. Chapter 2 defines Brownian motion starting at a deterministic x by its Gaussian finite-dimensional distributions (Definition 2.2.1, pp. 12–13); increments after s are independent of the history through s (p. 14). From p. 15 the book chooses a continuous version. Definition 3.1.2 (p. 25) uses the natural filtration, with null sets included. Section 3.3 (p. 34) also permits a larger filtration relative to which Brownian motion is a martingale.

Definition 3.3.1 (pp. 34–35) fixes finite m,n, an n-dimensional Brownian motion, a common filtration H, and an m×n integrand matrix v. Each entry is jointly measurable, H-adapted, and square integrable on [S,T]; each Brownian coordinate is an H-martingale. The i-th component of the integral is ∑_j ∫v_ij dB_j. Applying Theorem 3.2.1 entrywise gives additivity for 0 ≤ S < U < T, linearity for each deterministic real c and two admissible matrices, zero expectation and H_T-measurability. Corollary 3.2.6 (p. 33) supplies the martingale property for an integrand admissible on every finite [0,T]. These are consequences, rather than a separately printed multidimensional theorem. Finite sums require no extra bounds. No common exceptional set over every time is part of the fixed-time identities.

For the scalar integral, V(S,T) means joint Borel-times-F measurability, adaptedness at every time, and finite E∫_S^T f² dt (Definition 3.1.4, p. 25). Elementary sums use left-endpoint measurable coefficients and Brownian increments; density and the isometry define an approximation-independent L²(P) limit (pp. 26–29). Integral identities are almost-sure equalities for each fixed choice of times and integrands, not an assertion of simultaneous pointwise equality on an uncountable set.

## Binder and hypothesis table

Rows shared by several targets apply to each occurrence of that binder. Internal bundle fields are expanded explicitly; they are not extra hypotheses of the headline theorem.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| `Ω : Type*` | standing | Arbitrary sample space; the universe level is typing only. |
| `mΩ : MeasurableSpace Ω` | standing | Ambient σ-algebra F. |
| `P : Measure Ω` | ruled (plan.md section 14) | Probability is entailed when n>0. For n=0 the formalization also permits arbitrary measures; all outputs are genuinely zero, as proved below. |
| `m : ℕ` | source | Finite number of output rows. |
| `n : ℕ` | source | Finite number of driving coordinates; zero dimensions checked below. |
| `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` | ruled (plan.md section 14) | Finite real vector driver; only each coordinate needs to be Brownian, as finite-sum proofs below show. |
| `ℱ : Filtration ℝ≥0 mΩ` | ruled (plan.md section 14) | An arbitrary compatible filtration; see the proof sketch below. The source natural filtration is included. |
| `ℱ.seq` | standing | One σ-algebra at each nonnegative time. |
| `ℱ.mono'` | standing | Increasing family of σ-algebras. |
| `ℱ.le'` | standing | Each time σ-algebra is contained in the ambient one. |
| `hB : ∀ j, IsFilteredPreBrownianReal (B_j) ℱ P` | ruled (plan.md section 14) | Every j∈Fin n has the following scalar bundle. Coordinate independence is not assumed or needed for these properties. |
| `(hB j).toIsPreBrownianReal` | source | Real Brownian finite-dimensional distributions. This holds for every coordinate j. |
| `(hB j).hasLaw`, universally quantified finite set `I` of times | source | The pushforward of the vector of values is the standard Brownian projective law. This holds for every coordinate j. |
| `HasLaw.aemeasurable` for each `I` | standing | Finite collections of random variables are measurable (hence a.e. measurable). This holds for every coordinate j. |
| `HasLaw.map_eq` for each `I` | source | The actual Gaussian finite-dimensional distribution equality, including B₀=0 a.s. This holds for every coordinate j. |
| `(hB j).adapted`, for every time `t` | standing | B_t is ℱ_t-measurable. This holds for every coordinate j. |
| `(hB j).indep_sub`, every `s`, `t`, and `s ≤ t` | source | Future increment is independent of the past; p. 14 after (2.2.11). This holds for every coordinate j. |
| `S : ℝ≥0` (items 1–4) | source | Lower endpoint. |
| `U : ℝ≥0` (item 1) | source | Interior splitting time. |
| `T : ℝ≥0` (items 1–4) | source | Finite upper horizon. |
| `hSU : S < U` | source | Ordered lower split. |
| `hUT : U < T` | source | Ordered upper split. |
| `v : Fin m → Fin n → ℝ≥0 → Ω → ℝ` | source | Matrix of integrands. |
| `hvm : ∀ i j, Measurable ...` | source | Each entry jointly measurable. |
| `hva : ∀ i j, Adapted ...` | source | Each entry adapted to the same filtration. |
| `hv : ∀ i j, MemLp ...` (items 1–4) | source | Each entry square integrable on [0,T]×Ω. |
| `w : Fin m → Fin n → ℝ≥0 → Ω → ℝ` (item 2) | source | Second matrix integrand. |
| `hwm` (item 2) | source | Joint measurability for every w entry. |
| `hwa` (item 2) | source | Adaptedness for every w entry. |
| `hw` (item 2) | source | Square integrability for every w entry. |
| `c : ℝ` (item 2) | source | Every deterministic scalar. |
| `i : Fin m` (items 3–5) | source | Each output component. |
| `hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s` (item 5) | standing | Source Definition 3.1.2 includes null sets; here only ambient-measurable null sets are needed. |
| `hv : ∀ i j T, MemLp ...` (item 5) | source | Square integrability on every finite horizon, as in Corollary 3.2.6. |
| `M : Fin m → ℝ≥0 → Ω → ℝ` (item 5) | typing | A representative process for the vector of L² classes. |
| `hMm : ∀ i t, Measurable (M i t)` | standing | Each chosen value is an actual measurable random variable. |
| `hM : ∀ i t, M i t =ᵐ[P] itoIntegralMatrix ...` | typing | Specifies that M is a version, not an assumed martingale or conditional-mean identity. |
| Bound `i`, `j`, `t`, `ω`, and null-set `s` in the displayed quantified premises | typing | The finite indices, time, sample point and measurable subset used in the corresponding conditions. |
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

The five targets are in `Challenges/AnalysisBase/Stochastic/ItoIntegralMultidim.lean:31`, lines 45, 60, 72 and 85. They state componentwise consequences of Definition 3.3.1, Theorem 3.2.1 and the martingale portion of Corollary 3.2.6. The note plainly says these are consequences and not a separately printed multidimensional theorem. It does not claim the maximal inequality of Corollary 3.2.6 or a continuous version theorem. All finite indices have the correct order: i is a row of v and j is the driving Brownian coordinate. The mean-zero and measurable-version assertions quantify over every row. The martingale target quantifies over every measurable version M satisfying the timewise a.e. equalities, rather than assuming any martingale conclusion.

The source assumes independent coordinates of an n-dimensional Brownian motion. The note and Lean instead require each coordinate to be Brownian for the common filtration. This is a genuine, expressly stated enlargement; independence between coordinates is unnecessary for these five assertions. It would be necessary for a matrix Frobenius-norm isometry, which is not asserted here. For example B=(W,W) satisfies the chosen bundle and these finite-sum statements, though it is not standard two-dimensional Brownian motion. The proof below justifies this useful generalization under `plan.md` section 14. The source's driver started at zero is included; starting at a deterministic x is reduced by replacing B_j with B_j−x_j, which leaves all increments and hence all these integrals unchanged.

Section 3.3 phrases compatibility as “B_j is an H-martingale,” whereas the bundle includes independence of increments from H_s. This does not exclude the source's continuous Brownian drivers: their pathwise quadratic variation is t. For a continuous H-martingale with that quadratic variation, Itô's formula makes exp(iθB_t+θ²t/2) an H-local martingale, bounded on each finite time interval and therefore a true martingale. Conditioning gives E[exp(iθ(B_t−B_s)) given H_s]=exp(−θ²(t−s)/2), which identifies the increment as centered Gaussian independent of H_s. This argument justifies the compatibility translation for the source extension, without assuming the desired integral properties as premises. The later source discussion of Lévy characterization and quadratic variation (Theorem 8.6.1 and its remark, pp. 162–163) was checked as additional context; it states its version for the process's own filtration, so the H-filtration implication here is justified by the preceding explicit argument.

The note's measurability is explicitly that of a version. The null-set condition in item 5 means ambient-measurable P-null sets, as its Fidelity section says. It suffices to make an ambient-measurable a.e. version adapted: the exceptional set and each measurable subset used to compare Borel preimages are measurable null sets, hence belong to ℱ₀⊆ℱ_t. No assumption of continuous M or a simultaneous exceptional set over all times is needed for Mathlib's martingale definition. Items 2–4 use the same disclosed empty-interval extension as the scalar note.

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
The scalar definition analysis above applies to every actual driving coordinate. With no driving coordinates it is bypassed entirely by the empty sum; the separate n=0 argument below does not assume probability.

For `itoIntegralMatrix` at `lean/AnalysisBase/Spec/Stochastic/ItoIntegralMultidim.lean:39`, the separate checks are: **body PASS**, exactly ∑_j I(v_ij); **carrier/type PASS**, `Fin m → Lp ℝ 2 P` is the finite vector of real L² classes, equivalent to an Rᵐ-valued square-integrable random variable; **representatives PASS**, a finite union of coordinate null sets is null; **characterization PASS**, exactly Definition 3.3.1's column vector; **choice PASS**, no new choices beyond the unique scalar integrals.

## Independent validity sketch, nonvacuity and conclusion dependencies

Sum each scalar interval, linearity, expectation and measurable-version identity over j. Finite sums remain L² and conditional expectation is linear. For 0≤s≤t, an elementary stochastic integral from s to t has conditional expectation zero given ℱ_s: at a left endpoint a≥s, apply the centered-increment identity at ℱ_a and then the tower property. Pass to the L² limit to obtain the same for each general integrand. Interval additivity gives E[I₀ᵗ(v_ij) given ℱ_s]=I₀ˢ(v_ij). Sum over j, and use hM and hnull to transfer adaptedness and conditional expectations to M. This proves item 5 without an additional cross-coordinate independence premise. This proof supplies the justification for the generality under `plan.md` section 14, not an approval inferred from the unapproved specification log.

For n>0, any coordinate Brownian law forces P to be a probability, so L² outputs are integrable. For n=0, hB is vacuous and P need not be finite: **this case was checked separately**. Every matrix integral is the empty sum, hence zero. Items 1–4 remain true, with genuine zero integrands. Item 5 then has M_i(t)=0 a.e. for every t; hMm and hnull make each M_i(t) strongly ℱ_t-measurable, it is integrable as an a.e.-zero function for any measure, and both sides of the martingale conditional-expectation equality are zero a.e. Thus no invalid use of L²⊂L¹ for an infinite measure is required in that case. If m=0, equalities are in the zero-dimensional output space and there is no row i to test.

A nonvacuous positive-dimensional example is m=n=1 on Wiener space with v≡1: the integral is W_T−W_S, and its upper-limit version is W_t. A genuinely matrix example is v equal to a constant identity matrix and an independent vector of Brownian motions. The choice of M may depend on the driver, integrand, measure and filtration; the assertion holds for every such measurable version, and finite intersections give a vector version if wanted. There are no unexplained constants, no vector-space completeness omission, and no known compactness, support, or scalar-duality trap.

Verdict: PASS — all five componentwise targets match the note and the cited scalar results applied to Definition 3.3.1. The weaker inter-coordinate assumptions and degenerate dimensions are valid, with the null-set and representative conventions explicit.

## Mechanical checks and scope of this verdict

The current export was checked as current before running `mfg.py coherence`. It reported **no warning lines**, and the same `coherence.disguised_theorems` detector applied to every named target's exported local closure returned no argument-free Prop warnings. No bundled assumption is an unproved headline theorem in disguise. Coherence did report two unrelated failures: the built book edition and built status edition are out of date; it also reported the project-wide backlog of 430 upstream declarations without notes. Those generated outputs were not changed.

These declarations are currently in the named challenge files, with `sorry` proofs and ledger evidence `stated`; corresponding production proof modules are absent in this checkout. This verdict concerns statement fidelity and mathematical validity, not a checked proof or a successful challenge comparison. No build, audit recording, approval, review, or writing git command was run. Other auditors' comparisons were not read. The source citations were checked in the local PDF, including its standing conventions; the isometry/example page was also rendered and inspected. `mfg.py audit-form` checked this comparison successfully; its verdict line and binder tables passed.
