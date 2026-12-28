# Fidelity comparison: Cylinder-First-Order-Lasry-Lions-Pairing

Auditor: codex. Scope: the requested note and target, without reading other comparisons.

## Source premises and quantifiers

Source reconstruction: `literature/books/GomesPimentelVoskanyan2016.pdf`, preface p. 3, pp. 9–13 and p. 19, read from the main checkout's literature collection (absent in this worktree). The standing convention is classical, sufficiently regular solutions, scalar real functions on Euclidean space or the unit torus. The MFG densities are nonnegative probability densities. For every pair of solutions of (1.1) with a common initial density and terminal value, with fixed viscosity ε ≥ 0 and quadratic momentum Hamiltonian, Theorem 1.3 assumes strict Lasry–Lions monotonicity of F for every distinct pair of probability densities and concludes uniqueness of both u and m. The printed statement uses a nonlocal F; the text says the local case is analogous. Equation (1.23) is a time derivative of the spatial pairing; its Hamiltonian contribution is −(m₁+m₂)|Du₁−Du₂|²/2. Stationary (1.3), p. 9, and (1.21), p. 12, introduce an unknown real ergodic constant and unit mass, but do not print a stationary uniqueness theorem. The representative target in `plan.md` §14 assumes ν > 0, periodic C² u, continuous nonnegative unit-mass m, C¹ convex H, strict integral monotonicity, and concludes density equality.

For HJB comparison, Proposition 3.1, p. 19, quantifies over smooth-enough super/subsolutions on the compact torus cylinder, with ordered terminal values, and gives the same order throughout. Its Hamiltonian is autonomous H(x,p); its differential inequalities hold for 0 ≤ t < T. Equation (3.2) displays the stationary ergodic equation but no uniqueness assertion for its constant. Visual inspection of p. 19 confirms the printed barrier is δ/t (not δt as plain-text extraction suggests). Its t=0 singularity can be avoided by an affine-in-time strict barrier. No parameter-independent estimate or existential universal constant is asserted by these source statements.

## Binder and hypothesis table

The rows expand grouped top-level binders individually. Quantifiers inside a hypothesis are retained in its type, so the universal test/point/momentum quantifiers and their side conditions are explicit rather than implicit. `ruled` classifications for project lemmas use the permission in plan.md section 7 for explicitly disclosed new lemmas, with the independent proof below; they do not claim that the source printed these hypotheses. No imported `SmoothPeriodic` or Sobolev graph structure occurs in these target types merely because their modules are imported.

| Binder or hypothesis | Classification | Reason / exact scope |
|---|---|---|
| `d : ℕ` | standing | Finite spatial dimension; d=0 is a harmless singleton extension checked below. |
| `T : ℝ` | ruled (plan.md section 7, project lemmas) | Open-set time integral; nonpositive/zero horizon handled explicitly. |
| `H₀ : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ` | ruled (plan.md section 7, project lemmas) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `DpH₀ : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → (Fin d → ℝ)` | ruled (plan.md section 7, project lemmas) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `F : ℝ × UnitAddTorus (Fin d) → ℝ → ℝ` | ruled (plan.md section 7, project lemmas) | Exact scalar/vector carrier below; arbitrary supplied data or supported convex generalization as discussed. |
| `u₁ : C1PeriodicTest d` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `u₂ : C1PeriodicTest d` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `m₁ : ℝ × UnitAddTorus (Fin d) → ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `m₂ : ℝ × UnitAddTorus (Fin d) → ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `m₀ : UnitAddTorus (Fin d) → ℝ` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hm₁_int : Integrable m₁ (cylinderMeasure d T)` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hm₂_int : Integrable m₂ (cylinderMeasure d T)` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hm₀_int : Integrable m₀ (torusMeasure d)` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hm₁T_int : Integrable (fun x => m₁ (T, x)) (torusMeasure d)` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hm₂T_int : Integrable (fun x => m₂ (T, x)) (torusMeasure d)` | ruled (plan.md section 7, project lemmas) | Disclosed project-lemma data/premise; justified by the proof below. |
| `hDpH₀_top : ∀ (u : C1PeriodicTest d) (i : Fin d), MemLp (fun z => DpH₀ z (fun j => u.spaceDeriv j z) i) ⊤ (cylinderMeasure d T)` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hT_eq : ∀ x : UnitAddTorus (Fin d), u₁.toCylinder (T, x) = u₂.toCylinder (T, x)` | source | Common initial density / ordered or identical terminal values. |
| `hHJB₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d), -u₁.timeDeriv (t, x) + H₀ (t, x) (fun i => u₁.spaceDeriv i (t, x)) = F (t, x) (m₁ (t, x))` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hHJB₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d), -u₂.timeDeriv (t, x) + H₀ (t, x) (fun i => u₂.spaceDeriv i (t, x)) = F (t, x) (m₂ (t, x))` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hFP₁ : ∀ φ : C1PeriodicTest d, (∫ x, m₁ (T, x) * φ.toCylinder (T, x) ∂torusMeasure d) - (∫ x, m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) = ∫ z, m₁ z * (φ.timeDeriv z - ∑ i : Fin d, DpH₀ z (fun j => u₁.spaceDeriv j z) i * φ.spaceDeriv i z) ∂cylinderMeasure d T` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `hFP₂ : ∀ φ : C1PeriodicTest d, (∫ x, m₂ (T, x) * φ.toCylinder (T, x) ∂torusMeasure d) - (∫ x, m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) = ∫ z, m₂ z * (φ.timeDeriv z - ∑ i : Fin d, DpH₀ z (fun j => u₂.spaceDeriv j z) i * φ.spaceDeriv i z) ∂cylinderMeasure d T` | ruled (plan.md section 7, project lemmas) | Exact quantified PDE, continuity, drift or monotonicity assumption below; no extra bundle fields. |
| `u₁.toFun` | ruled (pending_decisions.md, D3) | ℝ × EuclideanSpace ℝ (Fin d) → ℝ; actual globally defined scalar lift; cylinder-test model, with classical restriction/generalization checked below. |
| `u₁.contDiff` | ruled (pending_decisions.md, D3) | ContDiff ℝ 1 toFun; joint global C¹, hence actual continuous Fréchet derivatives; cylinder-test model, with classical restriction/generalization checked below. |
| `u₁.periodic` | ruled (pending_decisions.md, D3) | ∀ t, IsPeriodic (fun x => toFun (t,x)); all real times, not only the finite horizon; cylinder-test model, with classical restriction/generalization checked below. |
| `u₂.toFun` | ruled (pending_decisions.md, D3) | ℝ × EuclideanSpace ℝ (Fin d) → ℝ; actual globally defined scalar lift; cylinder-test model, with classical restriction/generalization checked below. |
| `u₂.contDiff` | ruled (pending_decisions.md, D3) | ContDiff ℝ 1 toFun; joint global C¹, hence actual continuous Fréchet derivatives; cylinder-test model, with classical restriction/generalization checked below. |
| `u₂.periodic` | ruled (pending_decisions.md, D3) | ∀ t, IsPeriodic (fun x => toFun (t,x)); all real times, not only the finite horizon; cylinder-test model, with classical restriction/generalization checked below. |
| `φ (every test in hFP₁ and hFP₂).toFun` | ruled (pending_decisions.md, D3) | ℝ × EuclideanSpace ℝ (Fin d) → ℝ; actual globally defined scalar lift; cylinder-test model, with classical restriction/generalization checked below. |
| `φ (every test in hFP₁ and hFP₂).contDiff` | ruled (pending_decisions.md, D3) | ContDiff ℝ 1 toFun; joint global C¹, hence actual continuous Fréchet derivatives; cylinder-test model, with classical restriction/generalization checked below. |
| `φ (every test in hFP₁ and hFP₂).periodic` | ruled (pending_decisions.md, D3) | ∀ t, IsPeriodic (fun x => toFun (t,x)); all real times, not only the finite horizon; cylinder-test model, with classical restriction/generalization checked below. |
| `u (every test in hDpH₀_top).toFun` | ruled (pending_decisions.md, D3) | ℝ × EuclideanSpace ℝ (Fin d) → ℝ; actual globally defined scalar lift; cylinder-test model, with classical restriction/generalization checked below. |
| `u (every test in hDpH₀_top).contDiff` | ruled (pending_decisions.md, D3) | ContDiff ℝ 1 toFun; joint global C¹, hence actual continuous Fréchet derivatives; cylinder-test model, with classical restriction/generalization checked below. |
| `u (every test in hDpH₀_top).periodic` | ruled (pending_decisions.md, D3) | ∀ t, IsPeriodic (fun x => toFun (t,x)); all real times, not only the finite horizon; cylinder-test model, with classical restriction/generalization checked below. |

## Source against note; note against Lean

Checked `vault/MFG/Uniqueness/Cylinder-First-Order-Lasry-Lions-Pairing.md`, the target at `lean/MFG/Uniqueness/TimeDependent.lean:138`, and `Challenges/MFG/Uniqueness/TimeDependent.lean`. The production and challenge signatures are textually identical, including every binder, interval endpoint and conclusion. The prose Statement enumerates the same mathematical hypotheses and conclusion; the source-coverage qualification below is separate from that syntactic agreement. No proof or status record was changed.

The Fidelity section explicitly identifies an unprinted project lemma and supplies its intended use. I assess that lemma on its own mathematics under plan.md section 7, rather than treating a contextual citation as a printed theorem. The proof below checks the generalization and the conclusion is precisely the advertised auxiliary result.

## Independent proof and dependency of conclusions

Set φ=u₁−u₂ as an actual C1PeriodicTest; its three fields follow by subtraction. Its terminal value is zero. Subtract hFP₁ φ and hFP₂ φ: the identical initial term cancels and both terminal terms vanish. Since mₖ is L¹ and the tests' derivatives and evaluated drifts are L∞ on the finite cylinder, both right-hand integrands are L¹. Their negative difference is therefore L¹. HJB substitutes φ_t=(H₁−H₂)−(F₁−F₂) a.e., giving exactly the full conclusion integrand. No separate integrability of the coupling term or H term is asserted or needed; cancellation occurs pointwise inside one integrand. The five explicit L¹ assumptions keep the stated weak formulation genuine, including its boundary terms. At T≤0 the measure is genuinely zero; this is expressly disclosed, not a nonintegrable-integrand fallback. The supplied independent drift, signed densities and weaker solution class are all disclosed as a project lemma.

There is no existential constant or witness in the conclusion. Equality, order, or the asserted integral is for the given data with exactly the spatial/time universal quantifiers shown; no uniform estimates or existence of solutions are claimed.

## Definitions, junk values, vacuity and readability

All derivatives actually used on the solutions/tests are genuine under the displayed C¹/C² assumptions; these imply Fréchet differentiability of the relevant slices and continuity of the derivative integrands. No division by an unspecified quantity or arbitrary Classical.choose value appears in the target. Empty finite sums at d=0 are the correct zero-dimensional calculus, not a hidden positivity hypothesis.

Inspected `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`. `C1PeriodicTest` has exactly the three fields expanded in the table; there is no additional PDE field. `cylinderMeasure` is restricted Lebesgue time measure on (0,T) times normalized torus Haar measure, not normalized by T. `toCylinder`, `timeDeriv`, and `spaceDeriv` use the explicit measurable cell section and apply the actual derivative of the lift to (1,0) and (0,eᵢ). Body/type: correct scalar value and coordinate derivatives. Representative independence: values and derivatives agree after integer shifts, since differentiating the periodic identity preserves all first derivatives. Characterization: these are precisely globally C¹ periodic lifts, not all viscosity or weak Sobolev solutions; the approved D3 carrier is used only with that stated classical scope. Choice: the half-open-cell selection is fixed; periodicity makes its choice mathematically immaterial. No Classical.choose-based differential operator is present.

A genuine witness is zero value functions and zero H/F/drift/potential where present, equal constant densities 1 where present, and zero ergodic constants where present. Use γ=1 for a positive-discount theorem, ν=0 and T=1 where these parameters occur; for non-separated pairing also take G=γ. For the maximum lemma take w=0. Weak FP testing then reduces to the ordinary integral of a time derivative or of a periodic spatial derivative, with matching boundary terms. No inconsistent premise is needed.

The hypotheses have direct PDE or calculus meanings; the finite Euclidean/torus setting serves the uniqueness proof chain. No compact-support boundary-density theorem, scalar L∞ dual representation, unsupported vector-valued functional-analysis assertion, or L¹ weak-subsequence extraction is used. Those four known traps do not apply. The target proves the equality/order/identity named in its note; a disclosed helper identity is not substituted for a full MFG uniqueness assertion.

## Mechanical checks and citation corrections

`mfg.py coherence` completed with 1078 notes and 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes; it emitted no fixed zero-argument Prop warning for this statement. Manual inspection of the definitions in this target’s type found no hidden zero-argument Prop premise. No compilation or kernel replay is claimed by this text audit. The target/challenge signature comparison above was a direct source-text check.

Source locators used for the mathematical comparison are those reconstructed above; contextual citations are not used to claim the source prints an unprinted lemma.

## Verdict

Verdict: PASS

The stated mathematical scope is faithful as a disclosed restricted case or independently justified project/generalized lemma. The binders, definitions and conclusion match Lean; the proof sketch and witnesses address vacuity and junk-value risks. Any documentation corrections above do not change that mathematical verdict.

Form validation: checked with `mfg.py audit-form`; the complete set of requested comparisons has valid verdict lines and binder tables.
