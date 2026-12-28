# Fidelity comparison: Stationary-Torus-Potential-MFG-Saddle-Point-Optimality

Auditor: codex (OpenAI). Independent statement audit, 2026-11-29.

## Source premises recorded before reading the note and Lean

Source inspected first: `literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 1, equation (1.3), pp. 9–13. GPV uses the unit torus Rᵈ/Zᵈ, a nonnegative diffusion coefficient ε, probability densities m, and stationary triples (u,m,H̄). The displayed quadratic system is -εΔu+|Du|²/2+V=F(x,m)+H̄ and -εΔm-div(mDu)=0. For classical manipulations all derivatives and integrations by parts must exist; periodicity removes boundary terms. The coupling may be nonlocal in this introduction; it is not automatically the derivative of a scalar local potential. A potential saddle-point consequence therefore additionally needs an explicitly local primitive G with G_m=g and convexity, plus a momentum-convex Hamiltonian. These are conditions for a derived project lemma, not premises of a theorem printed at this citation. The stationary PDE alone does not state a saddle-point equivalence or saddle-point existence.

## Binder audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | standing | Concrete torus dimension. |
| ν | excess | Arbitrary real viscosity, whereas the cited diffusion convention is nonnegative; not a typing requirement. |
| f | excess | Strictly increasing local coupling not supplied by the cited GPV passages. |
| F | excess | Chosen local primitive; no corresponding printed theorem at the citation. |
| H | excess | General finite convex Hamiltonian in place of the cited quadratic model. |
| dH | typing | Named witness for the derivative; hH_diff supplies its mathematical relation. |
| m | source | Stationary density. |
| u | standing | Smooth periodic test/potential representation. |
| lam | source | Stationary ergodic multiplier, with the sign convention shown. |
| hf_mono | excess | Strict local monotonicity is a mathematical restriction, not merely needed for typechecking. |
| hF_deriv | excess | Primitive relation for a new potential-MFG formulation. |
| hH_conv | excess | New general convex Hamiltonian assumption. |
| hH_diff | excess | New general Hamiltonian differentiability assumption. |
| hm_nonneg | source | Nonnegative density. |
| hm_mass | source | Unit-mass density. |
| hHJ_comp | excess | Vacuum complementarity rather than the cited classical positive-density HJ equation. |
| hconj_u_fin | excess | Finite conjugate value; no such functional in the cited GPV passages. |
| hfp | source | Stationary weak FP equation, in the convention w=-m dH. |
| hm_int | standing | Density integrability required for mass and weak testing. |
| hw_int | excess | Explicit finite-flux integrability for the broader weak formulation. |
| hF_int | excess | Finite-action assumption on the added primitive. |
| hpersp_int | excess | Finite-action assumption on the added perspective. |
| hconj_u_int | excess | Finite-action assumption on the added conjugate. |
| SmoothPeriodic.toFun for u | standing | A real function on Euclidean space. |
| SmoothPeriodic.smooth for u | standing | C∞ regularity. |
| SmoothPeriodic.periodic for u | standing | Integer periodicity. |
| x in hf_mono | typing | Explicit variable/antecedent specifying the domain of the substantive hypothesis above. |
| x in hF_deriv | typing | Explicit variable/antecedent specifying the domain of the substantive hypothesis above. |
| s in hF_deriv | typing | Explicit variable/antecedent specifying the domain of the substantive hypothesis above. |
| 0≤s in hF_deriv | typing | Explicit variable/antecedent specifying the domain of the substantive hypothesis above. |
| x in hH_conv | typing | Explicit variable/antecedent specifying the domain of the substantive hypothesis above. |
| x in hH_diff | typing | Explicit variable/antecedent specifying the domain of the substantive hypothesis above. |
| p in hH_diff | typing | Explicit variable/antecedent specifying the domain of the substantive hypothesis above. |
| v in hfp | standing | Every smooth periodic test. |
| v.toFun in hfp | standing | Scalar Euclidean lift. |
| v.smooth in hfp | standing | C∞ test. |
| v.periodic in hfp | standing | Integer-periodic test. |
| v in primal conclusion | excess | All competitors for the newly introduced functional. |
| v.toFun in primal conclusion | standing | Scalar Euclidean lift. |
| v.smooth in primal conclusion | standing | Smooth competitor class. |
| v.periodic in primal conclusion | standing | Periodic competitor class. |
| μ in primal conclusion | excess | Arbitrary competing real multiplier; not the measure. |
| conjugate finiteness for v,μ | excess | Competitor admissibility assumption. |
| conjugate integrability for v,μ | excess | Competitor finite-action assumption. |
| m′ in dual conclusion | excess | Arbitrary competing density. |
| w′ in dual conclusion | excess | Arbitrary competing Euclidean flux. |
| m′≥0 a.e. | source | Density sign constraint. |
| ∫m′=1 | source | Mass constraint. |
| perspective finiteness for m′,w′ | excess | Competitor action constraint. |
| FP against u only for m′,w′ | excess | Single-test relaxation of stationary feasibility, not the full source FP equation. |
| Integrable m′ | standing | Actual density integrability. |
| Integrable w′ | excess | Additional finite-flux assumption. |
| Integrable F(x,m′) | excess | Added action integrability. |
| Integrable perspective(x,m′,w′).toReal | excess | Added action integrability. |
| x in all a.e. predicates | typing | Torus variable, measured with normalized Haar measure. |
| x in all integrals | typing | Integration variable. |
| k in each SmoothPeriodic.periodic | standing | Every integer lattice translation. |
| y in each SmoothPeriodic.periodic | standing | Every Euclidean point. |

## Comparison and checks

Verdict: FAIL

The literal theorem is a correct sufficient-condition optimality argument, and the note matches its three conclusions. The source attribution fails. In the local GPV copy there is no §1.2.4 at pp. 9–10 and no §4.3.2 at pp. 63–66. Pages 9–10 introduce the MFG/control equations; pp. 63–66 are Chapter 6 estimates, not a stationary primal-dual saddle-point theorem. The cited source does not state the general convex-Hamiltonian, vacuum-complementarity, finite-action result with the displayed competitor classes. The note discusses differences but never says that this exact result has no printed source and has no project-lemma tag. It therefore fails the project-lemma decision in plan.md section 7 (22 November 2026). The many additional hypotheses cannot be classified as mere typing.

Concrete source/note mismatch: GPV's stationary quadratic model allows zero coupling. Let H(p)=|p|²/2, V=0, u=0, m=1, Hbar=0 on T¹. This is a smooth normalized solution of (1.3)/(6.1), but f=0 violates hf_mono. Thus strict increase is not a source standing assumption. Conversely the note's example f(s)=s, F(s)=s²/2, H(p)=|p|²/2, u=0, m=1, lam=1 also satisfies the Lean assumptions for ν=-1, which is outside GPV's nonnegative diffusion convention. These witness changes in scope; they do not refute the mathematical sufficient-condition implication. There is no mathematical counterexample to that implication found here. To pass as a project lemma it needs the required source-status disclosure/tag and justified concrete scope; an appropriate actual variational source could instead be cited and compared.

Independent proof: for a=-νΔu+H(∇u)+lam, the half-line Fenchel defect F*(a)+F(m)-am is nonnegative and zero at the stated complementarity condition. Indeed f increasing implies convex F, and the endpoint subgradient interval at m=0 is (-∞,f(0)]. The Hamiltonian defect mH(p)+perspective(m,w)+⟨w,p⟩ is nonnegative; when m>0 it is m times Fenchel–Young with q=-w/m, and equality holds for q=dH(p). At m=0,w=0 both sides vanish. Adding the defects gives the pointwise sum of the two actions plus νmΔu+⟨w,∇u⟩-lam m. Integrate, use hfp and ∫m=1, and obtain zero gap. Apply the same nonnegative-defect argument to any primal competitor against the fixed feasible (m,w), and to any dual competitor against fixed u. That proves the two minimization inequalities. Only testing a dual competitor against u is sufficient for this lower bound; it is not a characterization of full FP feasibility. No converse, existence of a solution, or full saddle-point equivalence is proved.

Definition audit, with separate aspects:
- Body: conjugate is sup_p(ℓ(p)-H(p)); halfLineExtend equals F on [0,∞) and +∞ elsewhere; perspective is m L(-w/m) for m>0, zero at (0,0), and +∞ otherwise. These correctly give the stated signs and vacuum action. The source of these definitions is the potential specification, not the incorrectly cited GPV sections.
- Carrier/type: extended-real actions and real densities/Euclidean fluxes are appropriate. The derivative identity uses innerSL with the correct real Euclidean pairing. SmoothPeriodic is expanded in the table; it hides no additional PDE or minimizer hypothesis.
- Representative independence: u and its derivatives are periodic lifts evaluated by the fixed cell section; periodicity makes the value independent of the chosen lattice representative. m and w enter only a.e. constraints and integrals, so null-set modifications leave the result unchanged.
- Characterization: for finite convex H on all of Rᵈ, the vacuum convention is appropriate: at m=0 a nonzero flux has infinite perspective relaxation, since the conjugate's recession support is over all momenta. The theorem imposes no strict convexity or coercivity on H. It proves sufficiency of complementarity, not a converse variational characterization.
- Arbitrary choice/junk: there is no optimizer chosen by Classical.choose. The section is deterministic. Supremum values are never -∞: the half-line conjugate is bounded below by -F(0), and H* is bounded below by -H(0). Thus each explicit <top assumption rules out both infinite fallbacks when .toReal is used. For w=-m dH the Hamiltonian Fenchel equality additionally proves perspective finiteness, so lack of a separate hpersp_fin input is not a hole. Competitors explicitly have finite values a.e. The theorem ignores possible exceptional null-set infinities correctly.

All displayed integrability conditions are substantive and were checked, not dismissed because .toReal exists. SmoothPeriodic derivatives are bounded on the compact torus, so products with integrable m and w are integrable; each action is integrable by a supplied hypothesis. The constant example above gives J_primal=-1/2 and J_dual=1/2, confirming the signs and nonvacuity. No witness/constants beyond the given data are asserted. No compact-support density, L∞ dual identification or L¹ subsequence argument is used; Euclidean fluxes have the necessary finite-dimensional Banach structure. Readability is reasonable, but the 100-line signature and “characterization” language should not conceal that this is a finite-action sufficient-condition lemma. The note's claim that its helper definitions remain outside Spec is stale: they are now in MFG/Spec/Potential/Basic.lean.

## Mechanical evidence and limits

The read-only command `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. There was no warning for this statement, including no zero-argument Prop warning. Five task-status warnings concerned other FGU/GPSM paper notes; the aggregate 388 undocumented upstream declarations was not statement-specific. I inspected the relevant local definition bodies; silence from this check is not a fidelity proof. No build, audit-recording command, approval or writing git command was run. No other comparison was read.

Implementation: `lean/MFG/Potential/ClassicalOptimality.lean`. No challenge is attached.

## Inspected Lean signature

```lean
theorem torus_stationary_potential_mfg_saddle_point
    {d : ℕ} (ν : ℝ)
    {f F : UnitAddTorus (Fin d) → ℝ → ℝ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {dH : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m : UnitAddTorus (Fin d) → ℝ}
    (u : SmoothPeriodic d) (lam : ℝ)
    (hf_mono : ∀ x, StrictMonoOn (f x) (Ici 0))
    (hF_deriv : ∀ x s, 0 ≤ s → HasDerivWithinAt (F x) (f x s) (Ici 0) s)
    (hH_conv : ∀ x, ConvexOn ℝ univ (H x))
    (hH_diff : ∀ x p, HasFDerivAt (H x) (innerSL ℝ (dH x p)) p)
    (hm_nonneg : ∀ᵐ x ∂torusMeasure d, 0 ≤ m x)
    (hm_mass : (∫ x, m x ∂torusMeasure d) = 1)
    (hHJ_comp : ∀ᵐ x ∂torusMeasure d,
      -ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam ≤ f x (m x) ∧
        (0 < m x →
          -ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam = f x (m x)))
    (hconj_u_fin : ∀ᵐ x ∂torusMeasure d,
      conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
          ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (hfp : ∀ v : SmoothPeriodic d,
      (∫ x, (ν * m x * smoothTorusLaplacian v x +
          ⟪-m x • dH x (smoothTorusGrad u x), smoothTorusGrad v x⟫) ∂torusMeasure d) = 0)
    (hm_int : Integrable m (torusMeasure d))
    (hw_int : Integrable (fun x => -m x • dH x (smoothTorusGrad u x)) (torusMeasure d))
    (hF_int : Integrable (fun x => F x (m x)) (torusMeasure d))
    (hpersp_int : Integrable
      (fun x => (perspective (hamiltonianLagrangian (H x)) (m x)
        (-m x • dH x (smoothTorusGrad u x))).toReal)
      (torusMeasure d))
    (hconj_u_int : Integrable
      (fun x => (conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
          ContinuousLinearMap.id ℝ ℝ)).toReal)
      (torusMeasure d)) :
    (((∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - lam) +
      (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m x)
          (-m x • dH x (smoothTorusGrad u x))).toReal + F x (m x)) ∂torusMeasure d) = 0) ∧
    (∀ (v : SmoothPeriodic d) (μ : ℝ),
      (∀ᵐ x ∂torusMeasure d,
        conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
            ContinuousLinearMap.id ℝ ℝ) < ⊤) →
      Integrable (fun x => (conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
          ContinuousLinearMap.id ℝ ℝ)).toReal) (torusMeasure d) →
      (∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - lam ≤
      (∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - μ) ∧
    (∀ (m' : UnitAddTorus (Fin d) → ℝ)
        (w' : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ᵐ x ∂torusMeasure d, 0 ≤ m' x) →
      (∫ x, m' x ∂torusMeasure d) = 1 →
      (∀ᵐ x ∂torusMeasure d,
        perspective (hamiltonianLagrangian (H x)) (m' x) (w' x) < ⊤) →
      ((∫ x, (ν * m' x * smoothTorusLaplacian u x +
          ⟪w' x, smoothTorusGrad u x⟫) ∂torusMeasure d) = 0) →
      Integrable m' (torusMeasure d) →
      Integrable w' (torusMeasure d) →
      Integrable (fun x => F x (m' x)) (torusMeasure d) →
      Integrable (fun x =>
        (perspective (hamiltonianLagrangian (H x)) (m' x) (w' x)).toReal)
        (torusMeasure d) →
      (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m x)
          (-m x • dH x (smoothTorusGrad u x))).toReal + F x (m x)) ∂torusMeasure d) ≤
      (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m' x) (w' x)).toReal + F x (m' x))
          ∂torusMeasure d))
```
