# Fidelity comparison: Periodic-Max-Grad-Zero-Laplacian-Nonpos

Auditor: codex. Scope: the requested note and target, without reading other comparisons.

## Source premises and quantifiers

Source reconstruction: `literature/books/GomesPimentelVoskanyan2016.pdf`, preface p. 3, pp. 9–13 and p. 19, read from the main checkout's literature collection (absent in this worktree). The standing convention is classical, sufficiently regular solutions, scalar real functions on Euclidean space or the unit torus. The MFG densities are nonnegative probability densities. For every pair of solutions of (1.1) with a common initial density and terminal value, with fixed viscosity ε ≥ 0 and quadratic momentum Hamiltonian, Theorem 1.3 assumes strict Lasry–Lions monotonicity of F for every distinct pair of probability densities and concludes uniqueness of both u and m. The printed statement uses a nonlocal F; the text says the local case is analogous. Equation (1.23) is a time derivative of the spatial pairing; its Hamiltonian contribution is −(m₁+m₂)|Du₁−Du₂|²/2. Stationary (1.3), p. 9, and (1.21), p. 12, introduce an unknown real ergodic constant and unit mass, but do not print a stationary uniqueness theorem. The representative target in `plan.md` §14 assumes ν > 0, periodic C² u, continuous nonnegative unit-mass m, C¹ convex H, strict integral monotonicity, and concludes density equality.

For HJB comparison, Proposition 3.1, p. 19, quantifies over smooth-enough super/subsolutions on the compact torus cylinder, with ordered terminal values, and gives the same order throughout. Its Hamiltonian is autonomous H(x,p); its differential inequalities hold for 0 ≤ t < T. Equation (3.2) displays the stationary ergodic equation but no uniqueness assertion for its constant. Visual inspection of p. 19 confirms the printed barrier is δ/t (not δt as plain-text extraction suggests). Its t=0 singularity can be avoided by an affine-in-time strict barrier. No parameter-independent estimate or existential universal constant is asserted by these source statements.

## Binder and hypothesis table

The rows expand grouped top-level binders individually. Quantifiers inside a hypothesis are retained in its type, so the universal test/point/momentum quantifiers and their side conditions are explicit rather than implicit. `ruled` classifications for project lemmas use the permission in plan.md section 7 for explicitly disclosed new lemmas, with the independent proof below; they do not claim that the source printed these hypotheses. No imported `SmoothPeriodic` or Sobolev graph structure occurs in these target types merely because their modules are imported.

| Binder or hypothesis | Classification | Reason / exact scope |
|---|---|---|
| `d : ℕ` | standing | Finite spatial dimension; d=0 is a harmless singleton extension checked below. |
| `w : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hw_per : IsPeriodic w` | standing | Periodic torus convention; full quantification shown. |
| `hw_reg : ContDiff ℝ 2 w` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |

## Source against note; note against Lean

Checked `vault/MFG/Uniqueness/Periodic-Max-Grad-Zero-Laplacian-Nonpos.md`, the target at `lean/MFG/Uniqueness/StationaryValue.lean:162`, and `Challenges/MFG/Uniqueness/StationaryValue.lean`. The production and challenge signatures are textually identical, including every binder, interval endpoint and conclusion. The prose Statement enumerates the same mathematical hypotheses and conclusion; the source-coverage qualification below is separate from that syntactic agreement. No proof or status record was changed.

The Fidelity section explicitly identifies an unprinted project lemma and supplies its intended use. I assess that lemma on its own mathematics under plan.md section 7, rather than treating a contextual citation as a printed theorem. The proof below checks the generalization and the conclusion is precisely the advertised auxiliary result.

## Independent proof and dependency of conclusions

Maximize w on [0,1]ᵈ by continuity and compactness, translate zero coordinates to 1, and use lattice periodicity to get a global maximizer in (0,1]ᵈ. Each coordinate restriction has derivative zero and second derivative ≤0 at that point. These imply spatialGrad=0 and the sum spatialLaplacian≤0. The half-open cell itself is not compact; the argument correctly uses its compact closure first. d=0 gives the singleton and empty gradient/sum. This is a useful isolated calculus lemma, explicitly not Proposition 3.1 itself.

The existential maximizer may depend on d and w; it is not unique and no uniform selection is promised.

## Definitions, junk values, vacuity and readability

Inspected `lean/MFG/Spec/Uniqueness/Basic.lean` and `lean/AnalysisBase/Spec/Domains/Torus.lean`. `partialDeriv i f x` is fderiv ℝ f x applied to the i-th Euclidean unit vector; `spatialGrad` assembles these coordinates using WithLp.toLp, and `spatialLaplacian` is their iterated diagonal derivative sum. Body: correct classical gradient/trace where differentiable. Carrier/type: finite-dimensional real Euclidean space, not an arbitrary normed target. Representative independence: these are actual functions, not equivalence classes; for periodic differentiable lifts derivatives are periodic. Characterization: exactly the usual derivatives under the regularity hypotheses, not merely a consistent surrogate. Arbitrary choice: none; totalisation is the sole potential fallback and is discussed explicitly below. `euclideanCell d` is (0,1]ᵈ, with ordinary restricted volume, of mass one including d=0. `IsPeriodic` quantifies over every integer-lattice shift, not a boundary-zero condition.

All derivatives actually used on the solutions/tests are genuine under the displayed C¹/C² assumptions; these imply Fréchet differentiability of the relevant slices and continuity of the derivative integrands. No division by an unspecified quantity or arbitrary Classical.choose value appears in the target. Empty finite sums at d=0 are the correct zero-dimensional calculus, not a hidden positivity hypothesis.

A genuine witness is zero value functions and zero H/F/drift/potential where present, equal constant densities 1 where present, and zero ergodic constants where present. Use γ=1 for a positive-discount theorem, ν=0 and T=1 where these parameters occur; for non-separated pairing also take G=γ. For the maximum lemma take w=0. Weak FP testing then reduces to the ordinary integral of a time derivative or of a periodic spatial derivative, with matching boundary terms. No inconsistent premise is needed.

The target has no Bochner integral, so there is no junk-integral route.

The hypotheses have direct PDE or calculus meanings; the finite Euclidean/torus setting serves the uniqueness proof chain. No compact-support boundary-density theorem, scalar L∞ dual representation, unsupported vector-valued functional-analysis assertion, or L¹ weak-subsequence extraction is used. Those four known traps do not apply. The target proves the equality/order/identity named in its note; a disclosed helper identity is not substituted for a full MFG uniqueness assertion.

## Mechanical checks and citation corrections

`mfg.py coherence` completed with 1078 notes and 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes; it emitted no fixed zero-argument Prop warning for this statement. Manual inspection of the definitions in this target’s type found no hidden zero-argument Prop premise. No compilation or kernel replay is claimed by this text audit. The target/challenge signature comparison above was a direct source-text check.

GPV p. 19 prints εΔu, not a fixed ν=1. The note’s ν=1 description should be corrected. The endpoint ν=0 is already permitted by the book’s standing convention. Visual inspection confirms the proof’s barrier is δ/t; this report does not mistake extraction’s δt for the printed formula.

The note’s sentence saying its challenge still cites Evans is stale: the current challenge docstring already calls this a project lemma not printed in Evans.

## Verdict

Verdict: PASS

The stated mathematical scope is faithful as a disclosed restricted case or independently justified project/generalized lemma. The binders, definitions and conclusion match Lean; the proof sketch and witnesses address vacuity and junk-value risks. Any documentation corrections above do not change that mathematical verdict.

Form validation: checked with `mfg.py audit-form`; the complete set of requested comparisons has valid verdict lines and binder tables.
