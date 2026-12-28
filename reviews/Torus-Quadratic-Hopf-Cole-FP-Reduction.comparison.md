# Fidelity comparison: Torus-Quadratic-Hopf-Cole-FP-Reduction

Auditor: codex (OpenAI). Independent statement audit, 2026-11-29.

## Source premises recorded before reading the note and Lean

Source inspected first: GPV local PDF, §2.2, p. 16, (2.4)–(2.7). For fixed P∈Rᵈ and smooth periodic u,v satisfying two linked HJ equations, m=exp((v-u)/2) solves -Δm-div((P+Du)m)=0. §2.3 on the same page also explicitly observes that m=μ exp(-u) makes the second equation hold in the zero-drift quadratic case. This second ansatz is the relevant elementary stationary Gibbs reduction: for ν>0, arbitrary sufficiently smooth periodic u, m=exp(-u/ν)/Z has flux ν∇m+m∇u=0 and normalized positive density. It is a consequence/specialization, not the full two-potential transform (2.4)–(2.7). Z depends on u,ν and the torus, must be finite and nonzero, and no HJ solution is produced just by this FP reduction.

## Binder audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | standing | Dimension of the torus in GPV §2.2; d=0 is harmless and checked below. |
| P | source | Fixed vector in (2.4)–(2.6). |
| V | source | Common potential in both equations. |
| u | source | First transformed potential. |
| v | source | Second transformed potential. |
| hu_cd | standing | C² suffices for the printed classical computation. |
| hv_cd | standing | C² suffices for the printed classical computation. |
| hu_per | standing | Periodic setting. |
| hv_per | standing | Periodic setting. |
| hu_eq | source | First equation of (2.6). |
| hv_eq | source | Second equation of (2.6). |
| x in hu_eq | source | Every spatial point. |
| x in hv_eq | source | Every spatial point. |
| m (let) | source | Precisely exp((v-u)/2), (2.5). |
| x in positivity | source | Strict positivity of the exponential. |
| x in HJB conclusion | source | First equation of (2.4). |
| x in FP conclusion | source | Equation (2.7). |
| k in each IsPeriodic | standing | Every integer lattice translation. |
| x in each IsPeriodic | standing | Every spatial point. |
| y in differentiated flux | typing | Flux function argument. |

## Comparison and checks

Verdict: PASS

The actual source equations (2.4)–(2.7), the note's Statement and the implementation agree: this is the full two-potential forward transform, not the simpler one-potential Gibbs ansatz. The source-premise section above distinguished both constructions before inspection; after inspecting the actual note it is clear that this target is (2.5)–(2.7). Both linked equations, the signs of the two Laplacians, the factor 1/2, and the drift P+∇u are correct. The challenge signature equals the implementation exactly after whitespace normalization.

There is a factual correction needed in the note's Fidelity paragraph: the inspected local source display (2.4) has no Hbar, and §2.2 does not explicitly add a unit-mass condition to (2.5). Thus the claim that this theorem “absorbs” a displayed Hbar and drops an explicit normalization from that passage is inaccurate. This does not weaken the audited Statement relative to the actual printed forward reduction: the actual source and Lean both give the unnormalized exponential. For example P=0,u=0,v=2,V=1 satisfies (2.6), giving m=e and mass e. That example confirms why one must not infer a unit-mass conclusion here. I pass the statement's fidelity while explicitly recording this erroneous explanation; the result must not be counted as normalized equilibrium existence.

Independent proof: put w=(v-u)/2. Then ∇m=m∇w and Δm=m(Δw+|∇w|²). Write A=P+∇v and B=P+∇u. Dividing Δm+div(mB) by m>0 gives (Δu+Δv)/2+(|A|²-|B|²)/4. Subtracting the first transformed HJ equation from the second makes this quantity zero. The first HJ conclusion is immediate from log(exp w)=w. No spatial derivative of V is used. V is in fact determined as a continuous periodic function by either displayed equation, so leaving it arbitrary in type adds no rough-calculus loophole.

Definitions: IsPeriodic correctly expands to all integer translations; there are no project-defined structures/bundles or hidden assumptions. Euclidean gradient and trace-of-fderiv produce the actual gradient, Laplacian and divergence here: u,v are C², so m is C², ∇u is C¹, and m(P+∇u) is C¹. The definitions have the correct carriers, characterize the indicated classical operations, and involve no quotient representative or arbitrary witness choice. No integral appears, and the only division is by the nonzero number 2. Logarithms are applied to the strictly positive exponential.

The output m depends only on u,v; the admissible u,v depend on the common fixed P,V. There are no existential choices or hidden constants. Nonvacuity: all of u,v,P,V zero gives m=1. At d=0 the equations imply V=(v-u)/2 and the FP equation is an empty divergence, exactly as the source algebra predicts. C² is sufficient although the book often works with smoother solutions; the pointwise derivation above justifies this concrete regularity generalization under plan.md section 14. All equations of the promised forward reduction are present. No converse solvability, normalization, compact-support test argument, L∞ duality or weak compactness is asserted.

## Mechanical evidence and limits

The read-only command `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. There was no warning for this statement, including no zero-argument Prop warning. Five task-status warnings concerned other FGU/GPSM paper notes; the aggregate 388 undocumented upstream declarations was not statement-specific. I inspected the relevant local definition bodies; silence from this check is not a fidelity proof. No build, audit-recording command, approval or writing git command was run. No other comparison was read.

Implementation: `lean/MFG/LinearQuadratic/TorusQuadratic.lean`. Challenge: `Challenges/MFG/LinearQuadratic/TorusQuadratic.lean`; directly compared to the implementation.

## Inspected Lean signature

```lean
theorem torus_quadratic_hopf_cole_fp_reduction {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hv_cd : ContDiff ℝ 2 v)
    (hu_per : AnalysisBase.Domains.IsPeriodic u) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (hu_eq : ∀ x,
      -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient u x‖ ^ 2 + V x = (v x - u x) / 2)
    (hv_eq : ∀ x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient v) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient v x‖ ^ 2 + V x = (v x - u x) / 2) :
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => Real.exp ((v x - u x) / 2)
    ContDiff ℝ 2 m ∧
      AnalysisBase.Domains.IsPeriodic m ∧
      (∀ x, 0 < m x) ∧
      (∀ x,
        -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
          (1 / 2 : ℝ) * ‖P + gradient u x‖ ^ 2 + V x = Real.log (m x)) ∧
      (∀ x,
        -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • (P + gradient u y)) x).toLinearMap = 0)
```
