# Fidelity audit: Filtered-Brownian-Motion-Martingale

Auditor: codex. Date: 2026-12-19.

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition, sixth corrected printing, bibliography key `MR2001996` (verified against `paper_registry/Oksendal2003.toml`). This section was written before opening any of these six notes or their Lean/challenge files.

Standing setting: a probability space (Ω, F, P), nonnegative real time, finite-dimensional real state spaces. Chapter 2 defines Brownian motion starting at a deterministic x by its Gaussian finite-dimensional distributions (Definition 2.2.1, pp. 12–13); increments after s are independent of the history through s (p. 14). From p. 15 the book chooses a continuous version. Definition 3.1.2 (p. 25) uses the natural filtration, with null sets included. Section 3.3 (p. 34) also permits a larger filtration relative to which Brownian motion is a martingale.

Example 3.2.3 (p. 31) asserts Brownian motion is a martingale for its natural filtration. Definition 3.2.2 requires adaptedness, integrability at every time, and E[B_t | F_s]=B_s for all s≤t. Exercise 3.5 (p. 38) asks to prove B_t²-t is a martingale. For a real motion starting at zero, E[B_t²]=t. The proofs use independence of B_t-B_s from F_s, its zero mean and variance t-s, so also apply to any filtration with those properties. No martingale conclusion is a source premise. Continuity is a standing convention but these fixed-time conditional-expectation statements use only distributions and adaptedness.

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
| Conclusion time `t` | source | Every nonnegative time: adaptedness and integrability. |
| Conclusion times `s`, `t`, `s ≤ t` | source | Every ordered pair in the conditional expectation identity. |
| Conclusion sample point `ω` | typing | A.e. equality under P. |

## Source against note; note against Lean

The exact statements at `Challenges/AnalysisBase/Stochastic/FilteredBrownianMotion.lean:36` and line 43 conclude `Martingale B ℱ P` and `Martingale (fun t ω ↦ B t ω ^ 2 - (t : ℝ)) ℱ P`. The note expands them correctly as adaptedness, integrability and the two time-ordered conditional-expectation identities. There is no extra hypothesis of zero conditional mean, a quadratic-variation limit, or the martingale property itself. The coefficient of time is 1 and B starts at zero as specified by the inherited Brownian law.

Example 3.2.3 is n-dimensional; this note explicitly states the real case and points to the multidimensional note, while Exercise 3.5 is already scalar. The natural/augmented filtration in the source is covered by the compatible-filtration hypothesis, not replaced by an incompatible filtration that knows the future. Path continuity is dropped, not added, and the following argument verifies that it is unnecessary.

The enlargement from the source's chosen continuous natural-filtration motion to a compatible pre-Brownian motion is permitted by `plan.md` section 14: it is a useful probability/L² setting for multidimensional coordinate integrals. It is justified directly, rather than by treating the unapproved entries in `docs/SPEC_CHANGES.md:1341` as authorization. Every argument uses Gaussian finite-dimensional laws and independence of future increments from ℱ_s, not continuous sample paths. The original source process with its completed natural filtration satisfies these assumptions; measurable null-set augmentation does not change independence. The measure binder is not an allowance for arbitrary nonprobability mass: `HasLaw` of even a singleton time pushes P to a probability law, hence P(Ω)=1.

## Definitions, validity sketch and junk values

`IsFilteredPreBrownianReal` was read in `lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34`; every field is in the table. Its **body passes**: the inherited law is the actual Brownian finite-dimensional law, not just individual Gaussian marginals; `.adapted` is timewise measurability and `.indep_sub` uses the full past σ-algebra. Its **carrier/type passes**: real nonnegative-time processes on a general probability space. **Representative independence passes with the stated qualification**: distributions are invariant under timewise a.e. modification, but exact adaptedness of an arbitrarily altered version is not automatic, so it remains a real premise. **Characterization passes** for a filtered pre-Brownian motion, not for continuous paths. **Choice passes**: the definition selects no process or junk value. The bundle entails P(Ω)=1 and B₀=0 a.s.; neither is missing.

Mathlib's `Martingale`, read at `.lake/packages/mathlib/Mathlib/Probability/Martingale/Basic.lean:53`, is strong adaptedness plus E[X_t given ℱ_s]=X_s a.e. for every s≤t. Its **body/type pass** in ℝ; **representatives pass** when adaptedness is retained; **characterization passes** because integrability follows by taking s=t and using integrability of conditional expectation (`Martingale.integrable`, line 97); **choice passes**, conditional expectations are unique up to a.e. equality. Consequently the zero default for a nonintegrable conditional expectation cannot make arbitrary nonintegrable processes into martingales. For these processes there is an independent stronger check: Gaussian moments give B_t∈L² and B_t²−t∈L¹; P is finite, so its restriction to each ℱ_s is finite and conditional expectation has its genuine meaning.

Write Δ=B_t−B_s. Independence gives E[Δ given ℱ_s]=0 and E[Δ² given ℱ_s]=t−s. Since B_s is ℱ_s-measurable, expansion gives E[B_t given ℱ_s]=B_s and E[B_t²−t given ℱ_s]=B_s²−s. The cross product B_sΔ is integrable by Cauchy–Schwarz, so pulling B_s through the conditional expectation is legitimate. Adaptedness of the polynomial process follows from that of B. This is a proof sketch of the stated generality, not a use of the target as a hypothesis.

## Nonvacuity, readability and conclusion dependencies

Canonical real Brownian motion and its natural or completed natural filtration satisfy the assumptions. At positive time neither B_t nor B_t²−t is a.s. zero (the latter has variance 2t²), so this is not a vacuous or zero-fallback assertion. t=0 is included and is harmless; for s=t the conditional expectation is the random variable itself. There are no existential constants or unspecified witnesses. Each a.e. identity may have its own exceptional set depending on s,t, as Definition 3.2.2 allows. No simultaneous all-times equality is asserted. The hypotheses and conclusions are ordinary probability language; there are no compact-support, L∞ duality, L¹ subsequence, derivative-default or missing vector-target assumptions.

Verdict: PASS — both scalar martingale statements match the note and the cited example/exercise, with a justified general compatible filtration and no excess or circular hypotheses.

## Mechanical checks and scope of this verdict

The current export was checked as current before running `mfg.py coherence`. It reported **no warning lines**, and the same `coherence.disguised_theorems` detector applied to every named target's exported local closure returned no argument-free Prop warnings. No bundled assumption is an unproved headline theorem in disguise. Coherence did report two unrelated failures: the built book edition and built status edition are out of date; it also reported the project-wide backlog of 430 upstream declarations without notes. Those generated outputs were not changed.

These declarations are currently in the named challenge files, with `sorry` proofs and ledger evidence `stated`; corresponding production proof modules are absent in this checkout. This verdict concerns statement fidelity and mathematical validity, not a checked proof or a successful challenge comparison. No build, audit recording, approval, review, or writing git command was run. Other auditors' comparisons were not read. The source citations were checked in the local PDF, including its standing conventions; the isometry/example page was also rendered and inspected. `mfg.py audit-form` checked this comparison successfully; its verdict line and binder tables passed.
