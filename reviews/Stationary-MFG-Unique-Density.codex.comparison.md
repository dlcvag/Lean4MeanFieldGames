# Fidelity comparison: Stationary-MFG-Unique-Density

Auditor: codex. Scope: the requested note and target, without reading other comparisons.

## Source premises and quantifiers

Source reconstruction: `literature/books/GomesPimentelVoskanyan2016.pdf`, preface p. 3, pp. 9–13 and p. 19, read from the main checkout's literature collection (absent in this worktree). The standing convention is classical, sufficiently regular solutions, scalar real functions on Euclidean space or the unit torus. The MFG densities are nonnegative probability densities. For every pair of solutions of (1.1) with a common initial density and terminal value, with fixed viscosity ε ≥ 0 and quadratic momentum Hamiltonian, Theorem 1.3 assumes strict Lasry–Lions monotonicity of F for every distinct pair of probability densities and concludes uniqueness of both u and m. The printed statement uses a nonlocal F; the text says the local case is analogous. Equation (1.23) is a time derivative of the spatial pairing; its Hamiltonian contribution is −(m₁+m₂)|Du₁−Du₂|²/2. Stationary (1.3), p. 9, and (1.21), p. 12, introduce an unknown real ergodic constant and unit mass, but do not print a stationary uniqueness theorem. The representative target in `plan.md` §14 assumes ν > 0, periodic C² u, continuous nonnegative unit-mass m, C¹ convex H, strict integral monotonicity, and concludes density equality.

For HJB comparison, Proposition 3.1, p. 19, quantifies over smooth-enough super/subsolutions on the compact torus cylinder, with ordered terminal values, and gives the same order throughout. Its Hamiltonian is autonomous H(x,p); its differential inequalities hold for 0 ≤ t < T. Equation (3.2) displays the stationary ergodic equation but no uniqueness assertion for its constant. Visual inspection of p. 19 confirms the printed barrier is δ/t (not δt as plain-text extraction suggests). Its t=0 singularity can be avoided by an affine-in-time strict barrier. No parameter-independent estimate or existential universal constant is asserted by these source statements.

## Binder and hypothesis table

The rows expand grouped top-level binders individually. Quantifiers inside a hypothesis are retained in its type, so the universal test/point/momentum quantifiers and their side conditions are explicit rather than implicit. `ruled` classifications for project lemmas use the permission in plan.md section 7 for explicitly disclosed new lemmas, with the independent proof below; they do not claim that the source printed these hypotheses. No imported `SmoothPeriodic` or Sobolev graph structure occurs in these target types merely because their modules are imported.

| Binder or hypothesis | Classification | Reason / exact scope |
|---|---|---|
| `d : ℕ` | standing | Finite spatial dimension; d=0 is a harmless singleton extension checked below. |
| `ν : ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Concrete periodic variant; justified by the proof below. |
| `H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` | ruled (plan.md section 14, concrete periodic generalization) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ` | ruled (plan.md section 7, disclosed local-coupling restriction) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `u₁ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Concrete periodic variant; justified by the proof below. |
| `u₂ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Concrete periodic variant; justified by the proof below. |
| `m₁ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Concrete periodic variant; justified by the proof below. |
| `m₂ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Concrete periodic variant; justified by the proof below. |
| `lam₁ : ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Concrete periodic variant; justified by the proof below. |
| `lam₂ : ℝ` | ruled (plan.md section 14, concrete periodic generalization) | Concrete periodic variant; justified by the proof below. |
| `hu₁_per : IsPeriodic u₁` | standing | Periodic torus convention; full quantification shown. |
| `hu₂_per : IsPeriodic u₂` | standing | Periodic torus convention; full quantification shown. |
| `hm₁_per : IsPeriodic m₁` | standing | Periodic torus convention; full quantification shown. |
| `hm₂_per : IsPeriodic m₂` | standing | Periodic torus convention; full quantification shown. |
| `hu₁_reg : ContDiff ℝ 2 u₁` | source | Regularity explicitly requested by plan.md section 14 representative stationary target. |
| `hu₂_reg : ContDiff ℝ 2 u₂` | source | Regularity explicitly requested by plan.md section 14 representative stationary target. |
| `hm₁_cont : Continuous m₁` | source | Regularity explicitly requested by plan.md section 14 representative stationary target. |
| `hm₂_cont : Continuous m₂` | source | Regularity explicitly requested by plan.md section 14 representative stationary target. |
| `hm₁_nonneg : ∀ x, 0 ≤ m₁ x` | source | Nonnegative source density, retained explicitly. |
| `hm₂_nonneg : ∀ x, 0 ≤ m₂ x` | source | Nonnegative source density, retained explicitly. |
| `hm₁_mass : ∫ x in euclideanCell d, m₁ x = 1` | source | Probability normalization, or explicitly generalized equal masses for cancellation. |
| `hm₂_mass : ∫ x in euclideanCell d, m₂ x = 1` | source | Probability normalization, or explicitly generalized equal masses for cancellation. |
| `hH₀_cont : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u → Continuous (fun x => H₀ x (spatialGrad u x))` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hDpH₀_cont : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d), ContDiff ℝ 2 u → Continuous (fun x => DpH₀ x (spatialGrad u x) i)` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hF_cont : ∀ m : EuclideanSpace ℝ (Fin d) → ℝ, Continuous m → Continuous (fun x => F x (m x))` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hH₀_conv : ∀ x p q : EuclideanSpace ℝ (Fin d), 0 ≤ H₀ x q - H₀ x p - ∑ i : Fin d, DpH₀ x p i * (q i - p i)` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hF_strict : (∃ x, m₁ x ≠ m₂ x) → 0 < ∫ x in euclideanCell d, (F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x)` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hHJB₁ : ∀ x, -ν * spatialLaplacian u₁ x + H₀ x (spatialGrad u₁ x) + lam₁ = F x (m₁ x)` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hHJB₂ : ∀ x, -ν * spatialLaplacian u₂ x + H₀ x (spatialGrad u₂ x) + lam₂ = F x (m₂ x)` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ → ∫ x in euclideanCell d, m₁ x * (-ν * spatialLaplacian φ x + ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) = 0` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ → ∫ x in euclideanCell d, m₂ x * (-ν * spatialLaplacian φ x + ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x) = 0` | ruled (plan.md section 14, concrete periodic generalization) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |

## Source against note; note against Lean

Checked `vault/MFG/Uniqueness/Stationary-MFG-Unique-Density.md`, the target at `lean/MFG/Uniqueness/StationaryDensity.lean:399`, and `Challenges/MFG/Uniqueness/StationaryDensity.lean`. The production and challenge signatures are textually identical, including every binder, interval endpoint and conclusion. The prose Statement enumerates the same mathematical hypotheses and conclusion; the source-coverage qualification below is separate from that syntactic agreement. No proof or status record was changed.

The concrete periodic version is checked by the independent proof below. Local coupling / classical restrictions, where present, are read exactly as the Statement and Fidelity describe, not silently as the source’s full viscosity or nonlocal theory.

## Independent proof and dependency of conclusions

Use the stationary pairing. Its Hamiltonian term is m₁ B(p₂,p₁)+m₂ B(p₁,p₂), where B(q,p)=H₀(q)−H₀(p)−DpH₀(p)·(q−p). Both terms are nonnegative. If the continuous periodic densities differ anywhere, hF_strict makes the coupling integral strictly positive, contradicting a zero sum. This proves equality everywhere, not just a.e. The sign of ν cancels, so arbitrary real ν is a valid generalization of the representative target. Only pairwise monotonicity is needed; a uniformly strictly monotone coupling supplies it, but the theorem does not assert that every coupling is monotone. The local restriction is explicitly disclosed. The supplied subgradient inequality replaces a differentiability requirement on H without weakening the argument.

There is no existential constant or witness in the conclusion. Equality, order, or the asserted integral is for the given data with exactly the spatial/time universal quantifiers shown; no uniform estimates or existence of solutions are claimed.

## Definitions, junk values, vacuity and readability

Inspected `lean/MFG/Spec/Uniqueness/Basic.lean` and `lean/AnalysisBase/Spec/Domains/Torus.lean`. `partialDeriv i f x` is fderiv ℝ f x applied to the i-th Euclidean unit vector; `spatialGrad` assembles these coordinates using WithLp.toLp, and `spatialLaplacian` is their iterated diagonal derivative sum. Body: correct classical gradient/trace where differentiable. Carrier/type: finite-dimensional real Euclidean space, not an arbitrary normed target. Representative independence: these are actual functions, not equivalence classes; for periodic differentiable lifts derivatives are periodic. Characterization: exactly the usual derivatives under the regularity hypotheses, not merely a consistent surrogate. Arbitrary choice: none; totalisation is the sole potential fallback and is discussed explicitly below. `euclideanCell d` is (0,1]ᵈ, with ordinary restricted volume, of mass one including d=0. `IsPeriodic` quantifies over every integer-lattice shift, not a boundary-zero condition.

All derivatives actually used on the solutions/tests are genuine under the displayed C¹/C² assumptions; these imply Fréchet differentiability of the relevant slices and continuity of the derivative integrands. No division by an unspecified quantity or arbitrary Classical.choose value appears in the target. Empty finite sums at d=0 are the correct zero-dimensional calculus, not a hidden positivity hypothesis.

A genuine witness is H₀=|p|²/2, DpH₀=p, F(x,r)=r, u₁=u₂=0, m₁=m₂=1, λ₁=λ₂=1, with any allowed ν. The supporting inequalities hold (strictly for distinct momenta where required). Monotonicity is not assumed as a disguised equality: F=r gives a strictly positive integral for any distinct continuous periodic densities, since their squared difference is positive on an open set.

All displayed integrands have continuous extensions to the compact closure of the spatial cell, and of the finite time cylinder when present. Hence they are bounded, measurable and integrable there. Periodicity of the Hamiltonian or F is not needed for this compact-cell integrability argument. There is no use of a nonintegrable Bochner integral being defined as zero.

The hypotheses have direct PDE or calculus meanings; the finite Euclidean/torus setting serves the uniqueness proof chain. No compact-support boundary-density theorem, scalar L∞ dual representation, unsupported vector-valued functional-analysis assertion, or L¹ weak-subsequence extraction is used. Those four known traps do not apply. The target proves the equality/order/identity named in its note; a disclosed helper identity is not substituted for a full MFG uniqueness assertion.

## Mechanical checks and citation corrections

`mfg.py coherence` completed with 1078 notes and 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes; it emitted no fixed zero-argument Prop warning for this statement. Manual inspection of the definitions in this target’s type found no hidden zero-argument Prop premise. No compilation or kernel replay is claimed by this text audit. The target/challenge signature comparison above was a direct source-text check.

The handwritten claim that this target has no challenge (or that spatialGrad/spatialLaplacian are outside Spec) is stale: the named challenge exists and the derivative definitions are in Spec. This is a documentation correction, not a change in the mathematical Statement.

## Verdict

Verdict: PASS

The stated mathematical scope is faithful as a disclosed restricted case or independently justified project/generalized lemma. The binders, definitions and conclusion match Lean; the proof sketch and witnesses address vacuity and junk-value risks. Any documentation corrections above do not change that mathematical verdict.

Form validation: checked with `mfg.py audit-form`; the complete set of requested comparisons has valid verdict lines and binder tables.
