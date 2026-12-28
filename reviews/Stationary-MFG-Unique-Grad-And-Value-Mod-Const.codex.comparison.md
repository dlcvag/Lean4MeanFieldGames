# Fidelity comparison: Stationary-MFG-Unique-Grad-And-Value-Mod-Const

Auditor: codex. Scope: the requested note and target, without reading other comparisons.

## Source premises and quantifiers

Source reconstruction: `literature/books/GomesPimentelVoskanyan2016.pdf`, preface p. 3, pp. 9–13 and p. 19, read from the main checkout's literature collection (absent in this worktree). The standing convention is classical, sufficiently regular solutions, scalar real functions on Euclidean space or the unit torus. The MFG densities are nonnegative probability densities. For every pair of solutions of (1.1) with a common initial density and terminal value, with fixed viscosity ε ≥ 0 and quadratic momentum Hamiltonian, Theorem 1.3 assumes strict Lasry–Lions monotonicity of F for every distinct pair of probability densities and concludes uniqueness of both u and m. The printed statement uses a nonlocal F; the text says the local case is analogous. Equation (1.23) is a time derivative of the spatial pairing; its Hamiltonian contribution is −(m₁+m₂)|Du₁−Du₂|²/2. Stationary (1.3), p. 9, and (1.21), p. 12, introduce an unknown real ergodic constant and unit mass, but do not print a stationary uniqueness theorem. The representative target in `plan.md` §14 assumes ν > 0, periodic C² u, continuous nonnegative unit-mass m, C¹ convex H, strict integral monotonicity, and concludes density equality.

For HJB comparison, Proposition 3.1, p. 19, quantifies over smooth-enough super/subsolutions on the compact torus cylinder, with ordered terminal values, and gives the same order throughout. Its Hamiltonian is autonomous H(x,p); its differential inequalities hold for 0 ≤ t < T. Equation (3.2) displays the stationary ergodic equation but no uniqueness assertion for its constant. Visual inspection of p. 19 confirms the printed barrier is δ/t (not δt as plain-text extraction suggests). Its t=0 singularity can be avoided by an affine-in-time strict barrier. No parameter-independent estimate or existential universal constant is asserted by these source statements.

## Binder and hypothesis table

The rows expand grouped top-level binders individually. Quantifiers inside a hypothesis are retained in its type, so the universal test/point/momentum quantifiers and their side conditions are explicit rather than implicit. `ruled` classifications for project lemmas use the permission in plan.md section 7 for explicitly disclosed new lemmas, with the independent proof below; they do not claim that the source printed these hypotheses. No imported `SmoothPeriodic` or Sobolev graph structure occurs in these target types merely because their modules are imported.

| Binder or hypothesis | Classification | Reason / exact scope |
|---|---|---|
| `d : ℕ` | standing | Finite spatial dimension; d=0 is a harmless singleton extension checked below. |
| `ν : ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hν : 0 ≤ ν` | standing | Nonnegative diffusion convention, including ν=0. |
| `H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 7, project lemmas) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` | ruled (plan.md section 7, project lemmas) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ` | ruled (plan.md section 7, project lemmas) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `u₁ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `u₂ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `m₁ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `m₂ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `lam₁ : ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `lam₂ : ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hu₁_per : IsPeriodic u₁` | standing | Periodic torus convention; full quantification shown. |
| `hu₂_per : IsPeriodic u₂` | standing | Periodic torus convention; full quantification shown. |
| `hm₁_per : IsPeriodic m₁` | standing | Periodic torus convention; full quantification shown. |
| `hm₂_per : IsPeriodic m₂` | standing | Periodic torus convention; full quantification shown. |
| `hu₁_reg : ContDiff ℝ 2 u₁` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hu₂_reg : ContDiff ℝ 2 u₂` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hm₁_cont : Continuous m₁` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hm₂_cont : Continuous m₂` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hm₁_pos : ∀ x, 0 < m₁ x` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hm₂_pos : ∀ x, 0 < m₂ x` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hm₁_mass : ∫ x in euclideanCell d, m₁ x = 1` | source | Probability normalization, or explicitly generalized equal masses for cancellation. |
| `hm₂_mass : ∫ x in euclideanCell d, m₂ x = 1` | source | Probability normalization, or explicitly generalized equal masses for cancellation. |
| `hH₀_cont : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u → Continuous (fun x => H₀ x (spatialGrad u x))` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hDpH₀_cont : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d), ContDiff ℝ 2 u → Continuous (fun x => DpH₀ x (spatialGrad u x) i)` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hF_cont : ∀ m : EuclideanSpace ℝ (Fin d) → ℝ, Continuous m → Continuous (fun x => F x (m x))` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hH₀_strict_conv : ∀ x p q : EuclideanSpace ℝ (Fin d), p ≠ q → 0 < H₀ x q - H₀ x p - ∑ i : Fin d, DpH₀ x p i * (q i - p i)` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hF_strict : (∃ x, m₁ x ≠ m₂ x) → 0 < ∫ x in euclideanCell d, (F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x)` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hHJB₁ : ∀ x, -ν * spatialLaplacian u₁ x + H₀ x (spatialGrad u₁ x) + lam₁ = F x (m₁ x)` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hHJB₂ : ∀ x, -ν * spatialLaplacian u₂ x + H₀ x (spatialGrad u₂ x) + lam₂ = F x (m₂ x)` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ → ∫ x in euclideanCell d, m₁ x * (-ν * spatialLaplacian φ x + ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) = 0` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ → ∫ x in euclideanCell d, m₂ x * (-ν * spatialLaplacian φ x + ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x) = 0` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |

## Source against note; note against Lean

Checked `vault/MFG/Uniqueness/Stationary-MFG-Unique-Grad-And-Value-Mod-Const.md`, the target at `lean/MFG/Uniqueness/StationaryValue.lean:328`, and `Challenges/MFG/Uniqueness/StationaryValue.lean`. The production and challenge signatures are textually identical, including every binder, interval endpoint and conclusion. The prose Statement enumerates the same mathematical hypotheses and conclusion; the source-coverage qualification below is separate from that syntactic agreement. No proof or status record was changed.

The Fidelity section explicitly identifies an unprinted project lemma and supplies its intended use. I assess that lemma on its own mathematics under plan.md section 7, rather than treating a contextual citation as a printed theorem. The proof below checks the generalization and the conclusion is precisely the advertised auxiliary result.

## Independent proof and dependency of conclusions

First obtain m₁=m₂ from the Bregman nonnegativity/pairing contradiction. The ergodic maximum argument gives λ₁=λ₂ for the now-common right side F(x,m). The pairing then says the nonnegative continuous Bregman term has zero integral. On the open cell it vanishes. Strict supporting inequalities and m₁,m₂>0 force equal gradients there. Continuity and periodicity of the actual gradients extend this to all space; the pairing integrand itself need not be periodic. Integrating Dw=0 on a line segment from 0 to x gives u₁(x)−u₂(x)=u₁(0)−u₂(0). This validates the explicitly disclosed positive-density, local-coupling project lemma, including ν=0.

The existential c depends on the given two value functions (and thereby their data); c=u₁(0)−u₂(0) is a valid choice. It is constant in x, not a universal constant independent of the solution pair.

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
