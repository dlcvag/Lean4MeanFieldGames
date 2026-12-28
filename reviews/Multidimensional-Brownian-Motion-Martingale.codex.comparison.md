# Fidelity audit: Multidimensional-Brownian-Motion-Martingale

Auditor: codex. Date: 2026-12-19.

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition, sixth corrected printing, bibliography key `MR2001996` (verified against `paper_registry/Oksendal2003.toml`). This section was written before opening any of these six notes or their Lean/challenge files.

Standing setting: a probability space (Ω, F, P), nonnegative real time, finite-dimensional real state spaces. Chapter 2 defines Brownian motion starting at a deterministic x by its Gaussian finite-dimensional distributions (Definition 2.2.1, pp. 12–13); increments after s are independent of the history through s (p. 14). From p. 15 the book chooses a continuous version. Definition 3.1.2 (p. 25) uses the natural filtration, with null sets included. Section 3.3 (p. 34) also permits a larger filtration relative to which Brownian motion is a martingale.

Example 3.2.3 (p. 31) quantifies over Brownian motion in Rⁿ and asserts the martingale property for the whole-vector natural filtration. The deterministic starting point x can be arbitrary (its displayed bound contains |B₀|²). Exercise 3.5 (p. 38) gives B_t²-t in dimension one; summing the coordinate versions gives |B_t|²-n t in finite dimension. Independence of future vector increments from the whole past, zero mean and covariance (t-s)I yield both statements; no coordinate martingale is assumed as the desired conclusion. There is no claim of independence of B_t from its own past, or use of the sup norm in place of the Euclidean norm.

For the scalar integral, V(S,T) means joint Borel-times-F measurability, adaptedness at every time, and finite E∫_S^T f² dt (Definition 3.1.4, p. 25). Elementary sums use left-endpoint measurable coefficients and Brownian increments; density and the isometry define an approximation-independent L²(P) limit (pp. 26–29). Integral identities are almost-sure equalities for each fixed choice of times and integrands, not an assertion of simultaneous pointwise equality on an uncountable set.

## Binder and hypothesis table

Rows shared by several targets apply to each occurrence of that binder. Internal bundle fields are expanded explicitly; they are not extra hypotheses of the headline theorem.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| `Ω : Type*` | standing | Arbitrary sample space; universe level is typing only. |
| `[MeasurableSpace Ω]` | standing | Ambient σ-algebra. |
| `n : ℕ` | source | Finite dimension; n=0 is separately checked below. |
| `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` | source | The vector-valued process, with the Euclidean norm. |
| `x : EuclideanSpace ℝ (Fin n)` | source | Arbitrary deterministic starting point. |
| `P : Measure Ω` | standing | Source probability measure; this is forced by the bundled independence even for n=0. |
| `hB : IsPreBrownianMotion B x P` | ruled (plan.md section 14) | Brownian finite-dimensional laws without path continuity; justified below. |
| `hB.isPreBrownianReal_coord : ∀ i, ...` | source | Every centered coordinate B_i−x_i has the real Brownian finite-dimensional laws, (2.2.15). |
| Each coordinate `IsPreBrownianReal.hasLaw`, every finite set `I` of times | source | The standard real Brownian projective distributions, not merely marginals. |
| Each inherited `HasLaw.aemeasurable` | standing | Measurability of finite vectors of random variables. |
| Each inherited `HasLaw.map_eq` | source | Pushforward equality to the Brownian projective law. |
| `hB.iIndepFun_coord` | source | Independence of the entire coordinate processes, (2.2.15), including their finite histories. |
| `hBm : ∀ t, StronglyMeasurable (B t)` | standing | Measurable random vectors; equivalent to ordinary measurability in finite-dimensional Euclidean space. |
| Derived `Filtration.natural.seq` | source | σ(B_r : r≤t), as specified in the note and Example 3.2.3. |
| Derived `Filtration.natural.mono'` | typing | Proved from inclusion of the sets of past times. |
| Derived `Filtration.natural.le'` | typing | Proved from hBm; containment in the ambient σ-algebra. |
| Raw rather than null-completed natural filtration | ruled (plan.md section 14) | The stated general measurable-space formulation works without completion; proof below. The note explicitly distinguishes the completed result. |
| Conclusion `t`, and `s ≤ t` in the martingale definition | source | All nonnegative times and every ordered pair. |
| Coordinate index `i : Fin n`, finite-law time index and sample point `ω` | typing | Indices for the source finite-dimensional/coordinate statements and a.e. equality. |

## Source against note; note against Lean

`Challenges/AnalysisBase/Stochastic/BrownianMotionMartingale.lean:37` and line 45 state the actual vector martingale and the scalar process ‖B_t‖²−n·t for the whole-vector natural filtration. The note says exactly this and correctly identifies the second assertion as the n-dimensional form of Exercise 3.5, not a verbatim independently printed theorem. The Euclidean norm is genuinely used: `EuclideanSpace ℝ (Fin n)` is the ℓ² geometry, not the sup norm on a plain function space. The starting x is arbitrary and deterministic; subtracting ‖x‖² is unnecessary because the second martingale may have initial value ‖x‖². No expectation-zero condition on that martingale has been mistakenly added.

The source's random variables are measurable, so hBm is a standing assumption rather than excess regularity. Strong measurability equals measurability in finite-dimensional real space. The raw natural filtration differs from the null-completed convention of Definition 3.1.2; the note expressly records this and identifies a separate augmented-filtration result. The chosen raw filtration is a legitimate general-measure formulation under `plan.md` section 14: all source processes satisfy it, and conditional expectations against the raw past have the identities proved below. Completing the past leaves those a.e. identities unchanged, so the source convention introduces no missing stochastic hypothesis. Dropping continuous paths also does not weaken the claimed conditional-expectation conclusions.

## Definition checks

The entire project bundle at `lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39` was expanded: **body PASS**, independent coordinate processes whose centered finite-dimensional laws are the real Brownian laws; **carrier/type PASS**, finite Euclidean state space and deterministic x; **representative independence PASS**, finite-time distributions and coordinate-path independence are preserved by timewise a.e. modifications (measurable cylinder events depend on only countably many evaluations), while hBm separately requires the chosen values to be measurable; **characterization PASS**, coordinate laws and independence give exactly the vector Gaussian increments with covariance (t−s)I and starting point x; **choice PASS**, no witness or arbitrary selected process is built into the predicate. The continuous-path field belongs to `IsBrownianMotion`, a different structure, and is correctly absent here.

For `Filtration.natural`, the body at `.lake/packages/mathlib/Mathlib/Probability/Process/Filtration.lean:395` is the supremum of comap σ-algebras of B_r for r≤t. **Body/type PASS**, exactly the raw natural filtration; **representatives PASS in the appropriate sense**, it is formed from the actual chosen process, so changing a representative may change the raw σ-algebra, but the theorem quantifies over that process and its own filtration; **characterization PASS**, the least filtration making those values measurable; **choice PASS**, hBm is only a proof and does not select a σ-algebra arbitrarily.

Mathlib's `Martingale` has the two fields described in the source comparison: strong adaptedness and conditional expectation identities for s≤t. **Body, carrier/type, representative, characterization and choice checks all PASS** here: Euclidean space is complete and separable, the same-time identity forces integrability (`Martingale.integrable` in `.lake/packages/mathlib/Mathlib/Probability/Martingale/Basic.lean:97`), and conditional expectation is only asserted up to a.e. equality. Thus no extra hidden finite-dimensional norm assumption or nonintegrable conditional-expectation fallback is being used.

## Independent validity sketch, nonvacuity, boundaries and dependencies

Independence of coordinate paths and their scalar Brownian laws imply that Δ=B_t−B_s is independent of every finite collection of whole-vector past values. A monotone-class argument extends this to σ(B_r:r≤s), the exact raw natural filtration. EΔ=0 and E‖Δ‖²=n(t−s). Brownian marginals give B_s∈L² and ‖B_s‖²∈L¹. Therefore E[B_t given ℱ_s]=B_s. Expanding ‖B_s+Δ‖², the conditional mean of 2⟨B_s,Δ⟩ is zero, and the conditional mean of ‖Δ‖² is n(t−s). Subtracting nt gives ‖B_s‖²−ns. The cross term is integrable by Cauchy–Schwarz. This proves the vector and squared-norm assertions, for arbitrary x, without continuity or an assumed martingale premise. It is also the required proof sketch justifying the generality of the ruled rows.

The nonvacuous model is an n-dimensional Wiener process plus x, on the product Wiener probability space. For n≥1 its increments have positive variance at positive times. No local Lean existence proof was compiled during this audit. **n=0 was not treated as an automatic probability assumption**: `.iIndepFun_coord` still forces P(Ω)=1 via the empty finite intersection (`iIndepFun.isProbabilityMeasure`, `.lake/packages/mathlib/Mathlib/Probability/Independence/Basic.lean:789`). B and x then have their unique zero-dimensional values, and both claimed martingales are genuinely zero. At time zero the squared-norm martingale equals ‖x‖², consistently with arbitrary x.

The Gaussian moments and probability mass rule out junk ordinary/conditional integrals. No derivatives or variable denominators occur. The constant n is exactly the trace of the covariance and depends only on dimension; no hidden constants or existential choices are present. Exceptional sets may depend on the ordered pair of times, as in the source. The note does not claim the full matrix family B_i B_j−δ_ij t, only its trace; that is the expressly named target, not a replacement for a claimed full matrix theorem. The hypotheses are readable, and the known compact-support, L∞ duality and L¹ subsequence traps do not arise.

Verdict: PASS — the two targets give the full vector martingale and the stated squared-Euclidean-norm martingale, with correct starting-point, filtration and dimensional conventions.

## Mechanical checks and scope of this verdict

The current export was checked as current before running `mfg.py coherence`. It reported **no warning lines**, and the same `coherence.disguised_theorems` detector applied to every named target's exported local closure returned no argument-free Prop warnings. No bundled assumption is an unproved headline theorem in disguise. Coherence did report two unrelated failures: the built book edition and built status edition are out of date; it also reported the project-wide backlog of 430 upstream declarations without notes. Those generated outputs were not changed.

These declarations are currently in the named challenge files, with `sorry` proofs and ledger evidence `stated`; corresponding production proof modules are absent in this checkout. This verdict concerns statement fidelity and mathematical validity, not a checked proof or a successful challenge comparison. No build, audit recording, approval, review, or writing git command was run. Other auditors' comparisons were not read. The source citations were checked in the local PDF, including its standing conventions; the isometry/example page was also rendered and inspected. `mfg.py audit-form` checked this comparison successfully; its verdict line and binder tables passed.
