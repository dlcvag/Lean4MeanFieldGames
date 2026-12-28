# Fidelity comparison: Stationary-Weak-Fokker-Planck-Of-Classical

Auditor: codex (OpenAI). Independent statement audit, 2026-11-29.

## Source premises recorded before reading the note and Lean

Source inspected first: `literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 1, (1.3), (1.17)–(1.18), pp. 9–12. The stationary equation is -εΔm-div(m D_pH)=0 on the unit torus. The weak formulation is obtained by multiplying by an arbitrary smooth periodic scalar test φ and integrating by parts: ∫(ε∇m+mD_pH)·∇φ=0. Both summands must be integrable. The source explains this distributional procedure for transport; the stationary classical-to-weak implication is a consequence, not a separately numbered theorem. Universally quantify the dimension, coefficient, classical solution and every periodic test. No initial data, decay at infinity or test support inside a cell is appropriate on the torus.

## Binder audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | standing | Finite-dimensional unit torus. |
| ν | excess | An arbitrary signed coefficient, beyond the source diffusion convention; no specific recorded extension located. |
| DpH₀ | excess | Arbitrary supplied map; there is no Hamiltonian or derivative relation in the signature. |
| u | excess | Arbitrary function whose totalized gradient is used without differentiability. |
| m | source | Classical stationary density, without positivity needed for this linear implication. |
| hm_per | standing | Periodic boundary convention. |
| hm_reg | standing | Classical C² density for the Laplacian. |
| hDpH₀_per | standing | Periodicity of the actual composed drift. |
| hDpH₀_c1 | standing | C¹ drift for classical divergence. |
| hFP_classical | source | The pointwise stationary FP equation, GPV (1.3). |
| φ | source | Arbitrary scalar test function. |
| hφ_per | standing | Periodic tests on the torus. |
| hφ_reg | standing | C² test for the adjoint Laplacian. |
| i in hDpH₀_per | typing | Every coordinate index. |
| i in hDpH₀_c1 | typing | Every coordinate index. |
| x in hFP_classical | source | Every spatial point. |
| k in IsPeriodic | standing | Every integer lattice translation. |
| x in IsPeriodic | standing | Every translated point. |
| y in differentiated flux | typing | Argument of the flux function. |
| i in finite sums | typing | Coordinates of divergence and scalar product. |
| x in the integral | typing | Cell integration variable. |

## Comparison and checks

Verdict: FAIL

The integration-by-parts implication is mathematically valid as an assertion about the supplied drift field b(x)=DpH₀(x, spatialGrad u(x)). It is not a faithful classical-gradient statement for all its inputs. Neither the note nor the Lean requires u to be differentiable. The Fidelity section says regularity of the composition makes every derivative genuine, but this does not justify the inner derivative Du. Plan.md section 7 explicitly rejects mathematics whose meaning relies on unstated totalized derivative conventions.

Concrete counterexample to the claimed classical interpretation: in d=1 let u(x) be 1 when x is rational and 0 otherwise, take m=1, ν=1 and DpH₀(x,p)=p. This u is one-periodic and discontinuous at every point, hence nowhere differentiable. At every point Lean's fderiv of u is zero, so spatialGrad u=0. The composed drift is identically zero, hence C¹ and periodic; m is C², the classical FP hypothesis reads 0=0, and every conclusion integral is 0. Thus all formal premises hold, but the mathematical Du used in the note does not exist anywhere. This is a junk-gradient counterexample, not a false integration-by-parts identity. Adding regularity of the composed drift cannot fix it. One can instead state the theorem for an independent C¹ vector field b, avoiding the unguarded Du entirely, or require genuine differentiability of u. The independent name DpH₀ also carries no witness that it differentiates a Hamiltonian, although that is harmless for a theorem stated explicitly for arbitrary drift.

Source comparison: GPV (1.3) is a stationary MFG equation, not a separately printed theorem asserting this exact generalized lemma. The note calls it a stationary counterpart, but lacks the project-lemma tag and explicit no-printed-source statement required by the section 7 decision of 22 November 2026. The cited §1.1.1 is also not where equation (1.3) occurs in the local copy: it occurs in the chapter introduction. The negative-ν extension is algebraically sound but should be justified as part of the project lemma, not silently inherited from a diffusion model. No challenge is attached; the note matches the literal unguarded Lean signature.

Independent proof for the meaningful drift formulation: since m is C² and b is C¹, each flux m b_i is C¹ and periodic. Multiply -νΔm-div(mb)=0 by a periodic C² test φ. The cell boundary terms cancel, yielding ∫Δm φ=∫m Δφ and ∫div(mb)φ=-∫mb·∇φ. This gives exactly ∫m(-νΔφ+b·∇φ)=0, for any real ν. No positivity or mass normalization is needed.

Definition checks, separated: spatialGrad's body is the vector of fderiv evaluations on coordinate basis vectors; its carrier is the correct Euclidean space; its classical characterization FAILS for arbitrary u in this statement. spatialLaplacian's body is the sum of second coordinate derivatives, with the correct scalar carrier; it characterizes Δ on m and φ because both are C². IsPeriodic and euclideanCell correctly encode integer translations and (0,1]^d. None involves a choice of Lp representative; no Classical.choose is used here. The arbitrary zero fallback for spatialGrad is the issue. All remaining derivatives are genuine and continuous, and all actual integrands are continuous on the compact closed cell, hence genuinely integrable.

The valid special case u=0,m=1,DpH₀=0 confirms nonvacuity without junk. For d=0 the empty sums give the expected trivial identity. φ is arbitrary after the data; there are no existential witnesses or quantitative constants. This is a useful classical-to-weak bridge, but should not be mistaken for existence of an MFG solution. Compact-support interior conditions, L∞ duality, vector-valued duality and L¹ compactness are not used.

## Mechanical evidence and limits

The read-only command `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. There was no warning for this statement, including no zero-argument Prop warning. Five task-status warnings concerned other FGU/GPSM paper notes; the aggregate 388 undocumented upstream declarations was not statement-specific. I inspected the relevant local definition bodies; silence from this check is not a fidelity proof. No build, audit-recording command, approval or writing git command was run. No other comparison was read.

Implementation: `lean/MFG/Uniqueness/StationaryDensity.lean`. No challenge is attached.

## Inspected Lean signature

```lean
theorem stationary_weakFP_of_classical {d : ℕ}
    (ν : ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (u m : EuclideanSpace ℝ (Fin d) → ℝ)
    (hm_per : IsPeriodic m)
    (hm_reg : ContDiff ℝ 2 m)
    (hDpH₀_per : ∀ i : Fin d, IsPeriodic (fun x => DpH₀ x (spatialGrad u x) i))
    (hDpH₀_c1 : ∀ i : Fin d, ContDiff ℝ 1 (fun x => DpH₀ x (spatialGrad u x) i))
    (hFP_classical : ∀ x,
      -ν * spatialLaplacian m x -
        (∑ i : Fin d, partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x) = 0)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ_per : IsPeriodic φ) (hφ_reg : ContDiff ℝ 2 φ) :
    (∫ x in euclideanCell d, m x * (-ν * spatialLaplacian φ x +
      ∑ i : Fin d, DpH₀ x (spatialGrad u x) i * partialDeriv i φ x)) = 0
```
