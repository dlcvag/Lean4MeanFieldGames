# Fidelity comparison: Non-autonomous

Auditor: codex (OpenAI). Date: 2026-11-29. Independent source-first review; no other comparison consulted.

## Source reconstruction (recorded first)

Source premises reconstructed before opening the Lean or challenge: `literature/books/GomesPimentelVoskanyan2016.pdf`, Proposition 4.12, printed pp.41–42. m is a smooth solution of the transport/Fokker–Planck equation (4.2), in the chapter's periodic nonnegative-density setting; beta > 1. For conjugate exponents 1 <= p,q <= infinity, there exist nonnegative constants C,c giving d/dt integral m^beta <= C ||b^2||_p ||m^beta||_q - c integral |D(m^(beta/2))|^2. C,c are independent of the time at which the inequality is evaluated. The q=1,p=infinity case supplies a scalar differential inequality after discarding the nonpositive gradient term. The printed proposition does not state an integrating-factor bound, an additive constant D, or a sublinear scalar ODE theorem. Those are auxiliary project estimates requiring their own argument, not the full PDE estimate of Proposition 4.12.

## Comparison and verdict

Verdict: PASS

These are auxiliary scalar estimates of the differential inequalities used in the cited PDE argument, not a transcription of the entire Proposition 4.12. The note identifies them as the Grönwall step and gives the correct scalar formulas. In particular no claim to have proved the PDE estimate or its negative gradient term is made. The sublinear statement is a project corollary of the scalar argument, not a separate displayed theorem on source p.41; that distinction matters when citing it.

Both actual signatures in `lean/AnalysisBase/TimeSpaces/DifferentialInequalities.lean` match their counterparts in `Challenges/AnalysisBase/TimeSpaces/DifferentialInequalities.lean` and the two bullets of the note. No positivity of y is silently assumed in the linear statement. The nonnegative-y condition appears exactly in the sublinear statement where powers require it.

### Linear statement binders

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| y : ℝ → ℝ | ruled | plan.md section 14: scalar differential estimate extracted from an energy estimate; independent proof below. |
| y′ : ℝ → ℝ | typing | Explicit derivative values; HasDerivWithinAt prevents arbitrary derivative defaults. |
| T : ℝ | source | Time horizon. |
| D : ℝ | ruled | plan.md section 14: extra nonnegative forcing term in the independently proved scalar estimate. |
| hT : 0≤T | ruled | plan.md section 14: T=0 adds only the identity y(0)≤y(0). |
| hD : 0≤D | ruled | plan.md section 14: needed for D exp(-W)≤D, justified by the proof below. |
| hy_deriv | source | Actual differentiation of the smooth scalar energy; every t in the closed interval has a within derivative. |
| t : ℝ (conclusion) | source | Every observation time, not a time chosen after y. |
| t ∈ Icc 0 T (conclusion hypothesis) | source | Restricts the estimate to its time interval. |
| w : ℝ → ℝ | ruled | plan.md section 14: nonnegative drift coefficient replacing the time-dependent drift norm in the scalar inequality. |
| hw_cont | standing | Classical continuous weight on the closed time interval for this differential integrating-factor form. |
| hw_nonneg | source | The source coefficient is a nonnegative norm times a nonnegative constant. |
| hy_le | ruled | plan.md section 14: scalar premise y′≤wy+D, verified by the integrating-factor proof below. |

### Sublinear statement binders

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| y : ℝ → ℝ | ruled | plan.md section 14: scalar differential estimate extracted from an energy estimate; independent proof below. |
| y′ : ℝ → ℝ | typing | Explicit derivative values; HasDerivWithinAt prevents arbitrary derivative defaults. |
| T : ℝ | source | Time horizon. |
| D : ℝ | ruled | plan.md section 14: extra nonnegative forcing term in the independently proved scalar estimate. |
| hT : 0≤T | ruled | plan.md section 14: T=0 adds only the identity y(0)≤y(0). |
| hD : 0≤D | ruled | plan.md section 14: needed for D exp(-W)≤D, justified by the proof below. |
| hy_deriv | source | Actual differentiation of the smooth scalar energy; every t in the closed interval has a within derivative. |
| t : ℝ (conclusion) | source | Every observation time, not a time chosen after y. |
| t ∈ Icc 0 T (conclusion hypothesis) | source | Restricts the estimate to its time interval. |
| C : ℝ | ruled | plan.md section 14: coefficient in the scalar sublinear growth condition. |
| a : ℝ | ruled | plan.md section 14: sublinear power, as opposed to the PDE density power beta. |
| hC : 0≤C | ruled | plan.md section 14: permits multiplying y^a≤y+1 without reversing the inequality. |
| ha0 : 0≤a | ruled | plan.md section 14: exponent range in the independently checked scalar reduction. |
| ha1 : a≤1 | ruled | plan.md section 14: exponent range in the independently checked scalar reduction. |
| hy_nonneg | source | A density energy is nonnegative; this supplies the genuine real-power base. |
| hy_le | ruled | plan.md section 14: scalar premise y′≤C y^a+D, verified below. |

Own proof sketch and constant dependencies: let W(t)=integral_0^t w. Continuity makes this an actual integral with derivative w on [0,T]. Nonnegativity gives W>=0. Differentiating exp(-W)y-Dt gives exp(-W)(y′-wy)-D<=D exp(-W)-D<=0. The mean-value monotonicity argument on the interval yields exp(-W(t))y(t)<=y(0)+Dt; multiplication by the positive exponential proves the exact formula for arbitrary, possibly negative y(0). No hidden bound on y, y′ or w is used. For 0<=a<=1 and z>=0, split z<=1 and z>=1 to obtain z^a<=1+z. Hence y′<=Cy+(C+D), and the linear result with w=C proves the second formula. This uses elementary scalar calculus in exactly the concrete interval setting allowed by plan.md section 14 and serves the identified Fokker–Planck energy estimate.

There is no existential constant: the bounds depend only on the stated initial value, the evaluated time, D and W(t), or C,D in the second case. In particular no constant is permitted to depend on a later choice of y. T=0 yields y(0)<=y(0), even though within derivatives on the singleton are not unique. For T>0, within derivatives on the closed interval are genuine one-sided endpoint derivatives and ordinary interior derivatives. At a=0 the convention 0^0=1 agrees with the constant-growth reading used in the proof; at a=1 the elementary estimate is less sharp but true. There is no reciprocal singularity or unintegrable integral. The slack in the sublinear bound is explicit, not a replacement for a sharper conclusion asserted in the source.

The constant function y=1 with y′=0, w=0 and C=D=0 supplies a nonvacuity witness for every T>=0 and a in [0,1]. The theorem statements contain no project structures or bundled assumptions and no weak-compactness, vector-target, scalar-duality or support traps. `mfg.py coherence` printed no warning for this note or nullary Prop; its only failure was the stale ledger and its task/upstream messages were unrelated. No build or fresh challenge receipt is claimed.
