# Fidelity comparison: Stationary-Nonseparated-MFG-Unique

Auditor: codex. Scope: the requested note and target, without reading other comparisons.

## Source premises and quantifiers

Source reconstruction: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.pdf`, pp. 1–5. Problem 1.1 fixes a Hamiltonian H on Tᵈ × Rᵈ × (0,∞) and a potential V and asks for existence, not uniqueness. Its equations are −u−H(x,Du,m)+V=0 and m−div(m DpH)−1=0. DpH is the actual momentum derivative. Definition 1.2 quantifies over (m,u) in L¹ × W¹,¹ with m ≥ 0 and integrable flux, imposes the HJB inequality a.e., equality on {m>0}, and tests the transport identity against every smooth periodic φ. Standing (H1) is measurability in x and continuity of H and its momentum gradient in (p,m) for a.e. x; (H2) allows an extended-real limit of H at m=0; (H3) specifies the finite continuous extension of m DpH there. Assumption 2.2 imposes the nonnegative joint monotonicity expression for a.e. x and every two positive densities and momenta. There is no strict monotonicity hypothesis or uniqueness theorem here (p. 1 explicitly excludes that analysis). Section 2.4 is monotone operator theory, not a stationary uniqueness theorem. Any classical pairing/uniqueness statement must therefore be assessed as a project lemma, not as a transcription of a source result.

Procedure limitation: an initial locator read inadvertently included this note and its generated signature before this source reconstruction. The source was then inspected directly; the order for this note was not fully blind.

## Binder and hypothesis table

The rows expand grouped top-level binders individually. Quantifiers inside a hypothesis are retained in its type, so the universal test/point/momentum quantifiers and their side conditions are explicit rather than implicit. `ruled` classifications for project lemmas use the permission in plan.md section 7 for explicitly disclosed new lemmas, with the independent proof below; they do not claim that the source printed these hypotheses. No imported `SmoothPeriodic` or Sobolev graph structure occurs in these target types merely because their modules are imported.

| Binder or hypothesis | Classification | Reason / exact scope |
|---|---|---|
| `d : ℕ` | standing | Finite spatial dimension; d=0 is a harmless singleton extension checked below. |
| `γ : ℝ` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `ν : ℝ` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ` | ruled (pending_decisions.md, R18; plan.md section 7) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. R18 proof sketch supplied below. |
| `DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)` | ruled (pending_decisions.md, R18; plan.md section 7) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. R18 proof sketch supplied below. |
| `V : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `G : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `u₁ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `u₂ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `m₁ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `m₂ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `lam₁ : ℝ` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `lam₂ : ℝ` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `hu₁_per : IsPeriodic u₁` | standing | Periodic torus convention; full quantification shown. |
| `hu₂_per : IsPeriodic u₂` | standing | Periodic torus convention; full quantification shown. |
| `hm₁_per : IsPeriodic m₁` | standing | Periodic torus convention; full quantification shown. |
| `hm₂_per : IsPeriodic m₂` | standing | Periodic torus convention; full quantification shown. |
| `hu₁_reg : ContDiff ℝ 2 u₁` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `hu₂_reg : ContDiff ℝ 2 u₂` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `hm₁_cont : Continuous m₁` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `hm₂_cont : Continuous m₂` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `hm₁_pos : ∀ x, 0 < m₁ x` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `hm₂_pos : ∀ x, 0 < m₂ x` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `hG_cont : Continuous G` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `hH_per : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ), IsPeriodic u → IsPeriodic m → IsPeriodic (fun x => H x (spatialGrad u x) (m x))` | ruled (pending_decisions.md, R18; plan.md section 7) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. R18 proof sketch supplied below. |
| `hDpH_per : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d), IsPeriodic u → IsPeriodic m → IsPeriodic (fun x => DpH x (spatialGrad u x) (m x) i)` | ruled (pending_decisions.md, R18; plan.md section 7) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. R18 proof sketch supplied below. |
| `hH_cont : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 u → Continuous m → Continuous (fun x => H x (spatialGrad u x) (m x))` | ruled (pending_decisions.md, R18; plan.md section 7) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. R18 proof sketch supplied below. |
| `hDpH_cont : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d), ContDiff ℝ 2 u → Continuous m → Continuous (fun x => DpH x (spatialGrad u x) (m x) i)` | ruled (pending_decisions.md, R18; plan.md section 7) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. R18 proof sketch supplied below. |
| `hLL : IsLasryLionsMonotone H DpH` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `hLL_strict : ∀ (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → (r₁ ≠ r₂ ∨ p₁ ≠ p₂) → 0 < (-H x p₁ r₁ + H x p₂ r₂) * (r₁ - r₂) + ∑ i : Fin d, (r₁ * DpH x p₁ r₁ i - r₂ * DpH x p₂ r₂ i) * (p₁ i - p₂ i)` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `hlam_mass : (lam₁ - lam₂) * ((∫ x in euclideanCell d, m₁ x) - ∫ x in euclideanCell d, m₂ x) = 0` | ruled (pending_decisions.md, R18; plan.md section 7) | Disclosed project-lemma data/premise; justified by the proof below. R18 proof sketch supplied below. |
| `hHJB₁ : ∀ x, γ * u₁ x - ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) (m₁ x) + lam₁ = V x` | ruled (pending_decisions.md, R18; plan.md section 7) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. R18 proof sketch supplied below. |
| `hHJB₂ : ∀ x, γ * u₂ x - ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x) (m₂ x) + lam₂ = V x` | ruled (pending_decisions.md, R18; plan.md section 7) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. R18 proof sketch supplied below. |
| `hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ → ∫ x in euclideanCell d, (m₁ x * (γ * φ x - ν * spatialLaplacian φ x + ∑ i : Fin d, DpH x (spatialGrad u₁ x) (m₁ x) i * partialDeriv i φ x) - G x * φ x) = 0` | ruled (pending_decisions.md, R18; plan.md section 7) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. R18 proof sketch supplied below. |
| `hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ → ∫ x in euclideanCell d, (m₂ x * (γ * φ x - ν * spatialLaplacian φ x + ∑ i : Fin d, DpH x (spatialGrad u₂ x) (m₂ x) i * partialDeriv i φ x) - G x * φ x) = 0` | ruled (pending_decisions.md, R18; plan.md section 7) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. R18 proof sketch supplied below. |

## Source against note; note against Lean

Checked `vault/MFG/Uniqueness/Stationary-Nonseparated-MFG-Unique.md`, the target at `lean/MFG/Uniqueness/StationaryDensity.lean:611`, and `Challenges/MFG/Uniqueness/StationaryDensity.lean`. The production and challenge signatures are textually identical, including every binder, interval endpoint and conclusion. The prose Statement enumerates the same mathematical hypotheses and conclusion; the source-coverage qualification below is separate from that syntactic agreement. No proof or status record was changed.

The Fidelity section explicitly identifies an unprinted project lemma and supplies its intended use. I assess that lemma on its own mathematics under plan.md section 7, rather than treating a contextual citation as a printed theorem. The proof below checks the generalization and the conclusion is precisely the advertised auxiliary result.

## Independent proof and dependency of conclusions

The preceding cross-test computation gives zero integral of the joint Lasry–Lions expression. hLL makes that expression nonnegative at every point of the cell; hH_cont and hDpH_cont make it continuous. If it were positive at an interior cell point it would have a positive integral over a small ball, contradiction. Continuity reaches the cell faces and the composition periodicity hypotheses propagate equality to all translates. At each x, strict positivity of m₁,m₂ allows hLL_strict to force equality of both densities and gradients. In d=0 the spatial space is a singleton with unit measure and the same argument is scalar. This proof validates the generalization required by pending_decisions.md R18. hLL is redundant with hLL_strict (the equal pair has expression zero), but is not an unexplained extra assumption. The result deliberately does not assert equality of u or λ: u₁−u₂=c only implies γc+λ₁−λ₂=0.

There is no existential constant or witness in the conclusion. Equality, order, or the asserted integral is for the given data with exactly the spatial/time universal quantifiers shown; no uniform estimates or existence of solutions are claimed.

## Definitions, junk values, vacuity and readability

Inspected `lean/MFG/Spec/Uniqueness/Basic.lean` and `lean/AnalysisBase/Spec/Domains/Torus.lean`. `partialDeriv i f x` is fderiv ℝ f x applied to the i-th Euclidean unit vector; `spatialGrad` assembles these coordinates using WithLp.toLp, and `spatialLaplacian` is their iterated diagonal derivative sum. Body: correct classical gradient/trace where differentiable. Carrier/type: finite-dimensional real Euclidean space, not an arbitrary normed target. Representative independence: these are actual functions, not equivalence classes; for periodic differentiable lifts derivatives are periodic. Characterization: exactly the usual derivatives under the regularity hypotheses, not merely a consistent surrogate. Arbitrary choice: none; totalisation is the sole potential fallback and is discussed explicitly below. `euclideanCell d` is (0,1]ᵈ, with ordinary restricted volume, of mass one including d=0. `IsPeriodic` quantifies over every integer-lattice shift, not a boundary-zero condition.

All derivatives actually used on the solutions/tests are genuine under the displayed C¹/C² assumptions; these imply Fréchet differentiability of the relevant slices and continuity of the derivative integrands. No division by an unspecified quantity or arbitrary Classical.choose value appears in the target. Empty finite sums at d=0 are the correct zero-dimensional calculus, not a hidden positivity hypothesis.

`IsLasryLionsMonotone` unfolds to ∀ x p₁ p₂ r₁ r₂, r₁>0 → r₂>0 → the joint expression ≥0. All five universally quantified variables and both positive-density hypotheses are part of the `hLL` row, not a hidden fixed proposition. Body/type: correct positive-density pointwise predicate of the supplied pair; it does not itself assert DpH=∂pH. Representative independence: ordinary real data, no quotient. Characterization: exactly that pointwise property, not FGU's a.e.-in-x condition or an independent derivative-link claim. Choice: none. The stronger continuity quantifiers include all real-valued continuous m, even at m≤0: singular H=|p|²/2−log m on positive m cannot extend continuously through m=0, and is not covered. The note explicitly acknowledges this loss.

A concrete genuine witness is u₁=u₂=0, m₁=m₂=1, H(x,p,r)=|p|²/2−r, DpH=p, γ=1, ν=0, λ₁=λ₂=0, V=−1, G=1. The strict expression is (r₁−r₂)²+(r₁+r₂)|p₁−p₂|²/2. Thus strictness, positivity, all composition hypotheses and both equations are simultaneously satisfiable.

All displayed integrands have continuous extensions to the compact closure of the spatial cell, and of the finite time cylinder when present. Hence they are bounded, measurable and integrable there. Periodicity of the Hamiltonian or F is not needed for this compact-cell integrability argument. There is no use of a nonintegrable Bochner integral being defined as zero.

The hypotheses have direct PDE or calculus meanings; the finite Euclidean/torus setting serves the uniqueness proof chain. No compact-support boundary-density theorem, scalar L∞ dual representation, unsupported vector-valued functional-analysis assertion, or L¹ weak-subsequence extraction is used. Those four known traps do not apply. The target proves the equality/order/identity named in its note; a disclosed helper identity is not substituted for a full MFG uniqueness assertion.

## Mechanical checks and citation corrections

`mfg.py coherence` completed with 1078 notes and 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes; it emitted no fixed zero-argument Prop warning for this statement. Manual inspection of the definitions in this target’s type found no hidden zero-argument Prop premise. No compilation or kernel replay is claimed by this text audit. The target/challenge signature comparison above was a direct source-text check.

The note’s sentence saying its challenge still gives the old FGU locator is stale; the current challenge docstring already says FGU does not treat uniqueness.

## Verdict

Verdict: PASS

The stated mathematical scope is faithful as a disclosed restricted case or independently justified project/generalized lemma. The binders, definitions and conclusion match Lean; the proof sketch and witnesses address vacuity and junk-value risks. Any documentation corrections above do not change that mathematical verdict.

Form validation: checked with `mfg.py audit-form`; the complete set of requested comparisons has valid verdict lines and binder tables.
