# Fidelity comparison: Spacetime-Coupling-Pos-Of-StrictMono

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
| `hT : 0 < T` | source | Positive finite time horizon. |
| `F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ` | ruled (plan.md section 7, project lemmas) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `m₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `m₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hm₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m₁ t)` | standing | Periodic torus convention; full quantification shown. |
| `hm₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m₂ t)` | standing | Periodic torus convention; full quantification shown. |
| `hm₁_cont : Continuous (Function.uncurry m₁)` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hm₂_cont : Continuous (Function.uncurry m₂)` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hF_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × ℝ => F q.1 q.2.1 q.2.2)` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hF_mono : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), StrictMono (F t x)` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hdiff : ∃ t ∈ Icc (0 : ℝ) T, ∃ x : EuclideanSpace ℝ (Fin d), m₁ t x ≠ m₂ t x` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |

## Source against note; note against Lean

Checked `vault/MFG/Uniqueness/Spacetime-Coupling-Pos-Of-StrictMono.md`, the target at `lean/MFG/Uniqueness/TimeDependent.lean:618`, and `Challenges/MFG/Uniqueness/TimeDependent.lean`. The production and challenge signatures are textually identical, including every binder, interval endpoint and conclusion. The prose Statement enumerates the same mathematical hypotheses and conclusion; the source-coverage qualification below is separate from that syntactic agreement. No proof or status record was changed.

The Fidelity section explicitly identifies an unprinted project lemma and supplies its intended use. I assess that lemma on its own mathematics under plan.md section 7, rather than treating a contextual citation as a printed theorem. The proof below checks the generalization and the conclusion is precisely the advertised auxiliary result.

## Independent proof and dependency of conclusions

Strict increase makes g=(F(m₁)−F(m₂))(m₁−m₂) nonnegative for all interior times, and positive wherever m₁≠m₂. If the difference occurs only at a time endpoint or cell face, continuity and periodicity of the densities move a nearby difference to the open time interval and open unit cell. On a small interior product ball g is bounded below by a positive constant, so its integral is positive. F need not be periodic: it is evaluated at the new point and is strictly increasing there. Compact-closure continuity proves genuine integrability. This also works in d=0: the spatial singleton has mass one. Signed and unequal-mass functions are allowed and explicitly disclosed.

There is no existential constant or witness in the conclusion. Equality, order, or the asserted integral is for the given data with exactly the spatial/time universal quantifiers shown; no uniform estimates or existence of solutions are claimed.

## Definitions, junk values, vacuity and readability

No derivative or division occurs. A nonvacuous witness is T=1, F(t,x,r)=r, m₁=1, m₂=0, for which the conclusion integral equals 1. All integrals are genuine by compact-closure continuity.

All displayed integrands have continuous extensions to the compact closure of the spatial cell, and of the finite time cylinder when present. Hence they are bounded, measurable and integrable there. Periodicity of the Hamiltonian or F is not needed for this compact-cell integrability argument. There is no use of a nonintegrable Bochner integral being defined as zero.

The hypotheses have direct PDE or calculus meanings; the finite Euclidean/torus setting serves the uniqueness proof chain. No compact-support boundary-density theorem, scalar L∞ dual representation, unsupported vector-valued functional-analysis assertion, or L¹ weak-subsequence extraction is used. Those four known traps do not apply. The target proves the equality/order/identity named in its note; a disclosed helper identity is not substituted for a full MFG uniqueness assertion.

## Mechanical checks and citation corrections

`mfg.py coherence` completed with 1078 notes and 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes; it emitted no fixed zero-argument Prop warning for this statement. Manual inspection of the definitions in this target’s type found no hidden zero-argument Prop premise. No compilation or kernel replay is claimed by this text audit. The target/challenge signature comparison above was a direct source-text check.

Source locators used for the mathematical comparison are those reconstructed above; contextual citations are not used to claim the source prints an unprinted lemma.

## Verdict

Verdict: PASS

The stated mathematical scope is faithful as a disclosed restricted case or independently justified project/generalized lemma. The binders, definitions and conclusion match Lean; the proof sketch and witnesses address vacuity and junk-value risks. Any documentation corrections above do not change that mathematical verdict.

Form validation: checked with `mfg.py audit-form`; the complete set of requested comparisons has valid verdict lines and binder tables.
