# Fidelity comparison: Periodic-MFG-Unique-Classical

Auditor: codex. Scope: the requested note and target, without reading other comparisons.

## Source premises and quantifiers

Source reconstruction: `literature/books/GomesPimentelVoskanyan2016.pdf`, preface p. 3, pp. 9–13 and p. 19, read from the main checkout's literature collection (absent in this worktree). The standing convention is classical, sufficiently regular solutions, scalar real functions on Euclidean space or the unit torus. The MFG densities are nonnegative probability densities. For every pair of solutions of (1.1) with a common initial density and terminal value, with fixed viscosity ε ≥ 0 and quadratic momentum Hamiltonian, Theorem 1.3 assumes strict Lasry–Lions monotonicity of F for every distinct pair of probability densities and concludes uniqueness of both u and m. The printed statement uses a nonlocal F; the text says the local case is analogous. Equation (1.23) is a time derivative of the spatial pairing; its Hamiltonian contribution is −(m₁+m₂)|Du₁−Du₂|²/2. Stationary (1.3), p. 9, and (1.21), p. 12, introduce an unknown real ergodic constant and unit mass, but do not print a stationary uniqueness theorem. The representative target in `plan.md` §14 assumes ν > 0, periodic C² u, continuous nonnegative unit-mass m, C¹ convex H, strict integral monotonicity, and concludes density equality.

For HJB comparison, Proposition 3.1, p. 19, quantifies over smooth-enough super/subsolutions on the compact torus cylinder, with ordered terminal values, and gives the same order throughout. Its Hamiltonian is autonomous H(x,p); its differential inequalities hold for 0 ≤ t < T. Equation (3.2) displays the stationary ergodic equation but no uniqueness assertion for its constant. Visual inspection of p. 19 confirms the printed barrier is δ/t (not δt as plain-text extraction suggests). Its t=0 singularity can be avoided by an affine-in-time strict barrier. No parameter-independent estimate or existential universal constant is asserted by these source statements.

## Binder and hypothesis table

The rows expand grouped top-level binders individually. Quantifiers inside a hypothesis are retained in its type, so the universal test/point/momentum quantifiers and their side conditions are explicit rather than implicit. `ruled` classifications for project lemmas use the permission in plan.md section 7 for explicitly disclosed new lemmas, with the independent proof below; they do not claim that the source printed these hypotheses. No imported `SmoothPeriodic` or Sobolev graph structure occurs in these target types merely because their modules are imported.

| Binder or hypothesis | Classification | Reason / exact scope |
|---|---|---|
| `d : ℕ` | standing | Finite spatial dimension; d=0 is a harmless singleton extension checked below. |
| `T : ℝ` | source | Positive finite time horizon. |
| `ν : ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Concrete periodic variant; justified by the proof below. |
| `hT : 0 < T` | source | Positive finite time horizon. |
| `hν : 0 ≤ ν` | standing | Nonnegative diffusion convention, including ν=0. |
| `H₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `DpH₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` | ruled (plan.md section 14, concrete periodic generalization) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ` | ruled (plan.md section 7, disclosed local-coupling restriction) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `u₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Concrete periodic variant; justified by the proof below. |
| `u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Concrete periodic variant; justified by the proof below. |
| `m₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Concrete periodic variant; justified by the proof below. |
| `m₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Concrete periodic variant; justified by the proof below. |
| `hu₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₁ t)` | standing | Periodic torus convention; full quantification shown. |
| `hu₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₂ t)` | standing | Periodic torus convention; full quantification shown. |
| `hm₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m₁ t)` | standing | Periodic torus convention; full quantification shown. |
| `hm₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m₂ t)` | standing | Periodic torus convention; full quantification shown. |
| `hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁)` | ruled (plan.md section 7, disclosed restricted cases) | The Fidelity section explicitly discloses the global classical regular subclass. |
| `hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂)` | ruled (plan.md section 7, disclosed restricted cases) | The Fidelity section explicitly discloses the global classical regular subclass. |
| `hm₁_reg : ContDiff ℝ 2 (Function.uncurry m₁)` | ruled (plan.md section 7, disclosed restricted cases) | The Fidelity section explicitly discloses the global classical regular subclass. |
| `hm₂_reg : ContDiff ℝ 2 (Function.uncurry m₂)` | ruled (plan.md section 7, disclosed restricted cases) | The Fidelity section explicitly discloses the global classical regular subclass. |
| `hm₁_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m₁ t x` | source | Nonnegative source density, retained explicitly. |
| `hm₂_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m₂ t x` | source | Nonnegative source density, retained explicitly. |
| `hm₀_eq : ∀ x : EuclideanSpace ℝ (Fin d), m₁ 0 x = m₂ 0 x` | source | Common initial density / ordered or identical terminal values. |
| `huT_eq : ∀ x : EuclideanSpace ℝ (Fin d), u₁ T x = u₂ T x` | source | Common initial density / ordered or identical terminal values. |
| `hH₀_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H₀ q.1 q.2.1 q.2.2)` | ruled (plan.md section 7, disclosed restricted cases) | The Fidelity section explicitly discloses the global classical regular subclass. |
| `hDpH₀_c1 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => DpH₀ q.1 q.2.1 q.2.2)` | ruled (plan.md section 7, disclosed restricted cases) | The Fidelity section explicitly discloses the global classical regular subclass. |
| `hDpH₀_per : ∀ t ∈ Ioo (0 : ℝ) T, ∀ p : EuclideanSpace ℝ (Fin d), IsPeriodic (fun x => DpH₀ t x p)` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hF_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × ℝ => F q.1 q.2.1 q.2.2)` | ruled (plan.md section 7, disclosed restricted cases) | The Fidelity section explicitly discloses the global classical regular subclass. |
| `hH₀_conv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x p q : EuclideanSpace ℝ (Fin d), 0 ≤ H₀ t x q - H₀ t x p - ∑ i : Fin d, DpH₀ t x p i * (q i - p i)` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hF_strict : (∃ t ∈ Icc (0 : ℝ) T, ∃ x : EuclideanSpace ℝ (Fin d), m₁ t x ≠ m₂ t x) → 0 < ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d, (F t x (m₁ t x) - F t x (m₂ t x)) * (m₁ t x - m₂ t x)` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hHJB₁ : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), -deriv (fun s => u₁ s x) t - ν * spatialLaplacian (u₁ t) x + H₀ t x (spatialGrad (u₁ t) x) = F t x (m₁ t x)` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hHJB₂ : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), -deriv (fun s => u₂ s x) t - ν * spatialLaplacian (u₂ t) x + H₀ t x (spatialGrad (u₂ t) x) = F t x (m₂ t x)` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hFP₁ : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), deriv (fun s => m₁ s x) t - ν * spatialLaplacian (m₁ t) x - (∑ i : Fin d, partialDeriv i (fun y => m₁ t y * DpH₀ t y (spatialGrad (u₁ t) y) i) x) = 0` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hFP₂ : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), deriv (fun s => m₂ s x) t - ν * spatialLaplacian (m₂ t) x - (∑ i : Fin d, partialDeriv i (fun y => m₂ t y * DpH₀ t y (spatialGrad (u₂ t) y) i) x) = 0` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |

## Source against note; note against Lean

Checked `vault/MFG/Uniqueness/Periodic-MFG-Unique-Classical.md`, the target at `lean/MFG/Uniqueness/TimeDependent.lean:766`, and `Challenges/MFG/Uniqueness/TimeDependent.lean`. The production and challenge signatures are textually identical, including every binder, interval endpoint and conclusion. The prose Statement enumerates the same mathematical hypotheses and conclusion; the source-coverage qualification below is separate from that syntactic agreement. No proof or status record was changed.

The concrete periodic version is checked by the independent proof below. Local coupling / classical restrictions, where present, are read exactly as the Statement and Fidelity describe, not silently as the source’s full viscosity or nonlocal theory.

## Independent proof and dependency of conclusions

Convert each classical FP equation to the weak identity by time FTC and spatial integration by parts. The spacetime pairing then has zero integral. The Hamiltonian contribution is m₁B(p₂,p₁)+m₂B(p₁,p₂)≥0 on interior times. hF_strict contradicts this if the densities differ anywhere on the closed cylinder. Consequently m₁=m₂ throughout, making the HJB right sides identical; affine-barrier comparison in both directions gives u₁=u₂. This works at ν=0 and needs no mass normalization. A continuous selected subgradient DpH₀ (indeed C¹ here), together with the supporting inequality, determines the true momentum gradient: bound the increment of H between DpH(p)·h and DpH(p+h)·h and let h→0. Thus the convexity condition is meaningful and not an arbitrary unrelated drift in this theorem. The note expressly discloses joint global C², local coupling and pairwise monotonicity.

There is no existential constant or witness in the conclusion. Equality, order, or the asserted integral is for the given data with exactly the spatial/time universal quantifiers shown; no uniform estimates or existence of solutions are claimed.

## Definitions, junk values, vacuity and readability

Inspected `lean/MFG/Spec/Uniqueness/Basic.lean` and `lean/AnalysisBase/Spec/Domains/Torus.lean`. `partialDeriv i f x` is fderiv ℝ f x applied to the i-th Euclidean unit vector; `spatialGrad` assembles these coordinates using WithLp.toLp, and `spatialLaplacian` is their iterated diagonal derivative sum. Body: correct classical gradient/trace where differentiable. Carrier/type: finite-dimensional real Euclidean space, not an arbitrary normed target. Representative independence: these are actual functions, not equivalence classes; for periodic differentiable lifts derivatives are periodic. Characterization: exactly the usual derivatives under the regularity hypotheses, not merely a consistent surrogate. Arbitrary choice: none; totalisation is the sole potential fallback and is discussed explicitly below. `euclideanCell d` is (0,1]ᵈ, with ordinary restricted volume, of mass one including d=0. `IsPeriodic` quantifies over every integer-lattice shift, not a boundary-zero condition.

All derivatives actually used on the solutions/tests are genuine under the displayed C¹/C² assumptions; these imply Fréchet differentiability of the relevant slices and continuity of the derivative integrands. No division by an unspecified quantity or arbitrary Classical.choose value appears in the target. Empty finite sums at d=0 are the correct zero-dimensional calculus, not a hidden positivity hypothesis.

A genuine witness is T=1, H₀=|p|²/2, DpH₀=p, F(t,x,r)=r−1, u₁=u₂=0, m₁=m₂=1 and any ν≥0. The positivity premise for distinct densities is independently supplied by the squared-difference integral. This checks that the pair-specific conditional hypothesis is useful, rather than an assumed conclusion.

All displayed integrands have continuous extensions to the compact closure of the spatial cell, and of the finite time cylinder when present. Hence they are bounded, measurable and integrable there. Periodicity of the Hamiltonian or F is not needed for this compact-cell integrability argument. There is no use of a nonintegrable Bochner integral being defined as zero.

The hypotheses have direct PDE or calculus meanings; the finite Euclidean/torus setting serves the uniqueness proof chain. No compact-support boundary-density theorem, scalar L∞ dual representation, unsupported vector-valued functional-analysis assertion, or L¹ weak-subsequence extraction is used. Those four known traps do not apply. The target proves the equality/order/identity named in its note; a disclosed helper identity is not substituted for a full MFG uniqueness assertion.

## Mechanical checks and citation corrections

`mfg.py coherence` completed with 1078 notes and 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes; it emitted no fixed zero-argument Prop warning for this statement. Manual inspection of the definitions in this target’s type found no hidden zero-argument Prop premise. No compilation or kernel replay is claimed by this text audit. The target/challenge signature comparison above was a direct source-text check.

The handwritten claim that this target has no challenge (or that spatialGrad/spatialLaplacian are outside Spec) is stale: the named challenge exists and the derivative definitions are in Spec. This is a documentation correction, not a change in the mathematical Statement.

Pair-specific monotonicity weakens the uniform source assumption; it is not itself a restriction of the solution class, despite the Fidelity paragraph counting it among three restrictions. The global-C² and local-coupling restrictions are real and explicitly disclosed.

## Verdict

Verdict: PASS

The stated mathematical scope is faithful as a disclosed restricted case or independently justified project/generalized lemma. The binders, definitions and conclusion match Lean; the proof sketch and witnesses address vacuity and junk-value risks. Any documentation corrections above do not change that mathematical verdict.

Form validation: checked with `mfg.py audit-form`; the complete set of requested comparisons has valid verdict lines and binder tables.
