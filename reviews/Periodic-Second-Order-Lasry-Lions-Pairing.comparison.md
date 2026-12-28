# Fidelity comparison: Periodic-Second-Order-Lasry-Lions-Pairing

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source read before the target Lean: GPV, printed p. 13, equation (1.23), with (1.1)-(1.2), and FerreiraGomesTada2021/FGT_Jan2020.tex, Section 7, especially the final classical uniqueness proposition and monotonicity assumption. GPV takes two smooth periodic solutions of the same quadratic HJB/FP system, nonnegative probability densities, common initial density and common terminal value. Subtract and cross-test; the derivative of integral (u1-u2)(m1-m2) equals the Hamiltonian difference times density difference minus the drift pairing minus coupling difference times density difference. Integration in time cancels endpoint terms. Positivity/strict monotonicity serve the later uniqueness conclusion, not this algebraic identity. FGT considers more general diffusion/Hamiltonian and additional hypotheses for uniqueness; it does not print this exact arbitrary-drift weak-FP identity.

Verdict: PASS

The signed cross-testing identity is a valid concrete generalization of GPV (1.23); the note spells out the weak-FP premises and matches Lean.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| d | standing | Finite periodic spatial dimension. |
| T | ruled | plan.md section 14; empty time interval extension discussed below. |
| ν | ruled | plan.md section 14; algebraic cancellation works for every real viscosity. |
| H₀ | ruled | plan.md section 14; general continuous concrete HJB coefficient, proof below. |
| DpH₀ | ruled | plan.md section 14; arbitrary continuous drift suffices for this identity; no derivative identification is used. |
| F | ruled | plan.md section 14; time/space-dependent coupling, proof below. |
| u₁ | source | Classical value function. |
| u₂ | source | Classical value function. |
| m₁ | ruled | plan.md section 14; continuous weak-FP densities suffice by direct testing below. |
| m₂ | ruled | plan.md section 14; continuous weak-FP densities suffice by direct testing below. |
| hu₁_per | standing | Periodic values on the torus. |
| hu₂_per | standing | Periodic values on the torus. |
| hu₁_reg | standing | Classical C2 regularity of values. |
| hu₂_reg | standing | Classical C2 regularity of values. |
| hm₁_cont | standing | Source smooth/classical quantities give this continuity; it makes integrals genuine. |
| hm₂_cont | standing | Source smooth/classical quantities give this continuity; it makes integrals genuine. |
| hH₀_cont | standing | Source smooth/classical quantities give this continuity; it makes integrals genuine. |
| hDpH₀_cont | standing | Source smooth/classical quantities give this continuity; it makes integrals genuine. |
| hF_cont | standing | Source smooth/classical quantities give this continuity; it makes integrals genuine. |
| hm₀_eq | source | Matching initial density or terminal value, for every spatial x. |
| huT_eq | source | Matching initial density or terminal value, for every spatial x. |
| hHJB₁ | source | Pointwise HJB equation for each pair. |
| hHJB₂ | source | Pointwise HJB equation for each pair. |
| hFP₁ | ruled | plan.md section 14; weak form of source FP equation, sufficient by the proof below. |
| hFP₂ | ruled | plan.md section 14; weak form of source FP equation, sufficient by the proof below. |
| t, t∈(0,T), x in HJB | source | Every interior time and every point. |
| φ in each weak-FP hypothesis | source | Universal test function, not a selected favorable test. |
| periodicity premise for φ | standing | No spatial boundary term. |
| C2 premise for φ | standing | Genuine classical test derivatives. |
| t, t∈[0,T] in slice periodicity | standing | All relevant slices. |
| IsPeriodic: lattice k and point x | standing | All integer translates and all points. |
| t and x under the integrals | standing | Lebesgue integration on (0,T) and (0,1]^d. |

## Source → note → Lean

Read `lean/MFG/Uniqueness/TimeDependent.lean:487` and its project definitions. GPV (1.23) is the quadratic classical special case, not a theorem already printed with these arbitrary coefficients. FGT Proposition 7.3 is a classical uniqueness result under additional monotonicity and regularity, not the exact standalone statement here. This note asserts only the pairing identity; it does not claim FGT's existence/uniqueness conclusion. Its weak formulation and continuous-density regularity are explicit.

The Lean coefficient named `DpH₀` is an independent vector field: it is not asserted to be the derivative of H₀. This is sufficient for the pairing identity and is not sufficient to infer Hamiltonian convexity or uniqueness. For example H₀=0 and a nonzero constant DpH₀ are admitted coefficients. The comparison approves the explicitly quantified identity, not an unstated derivative identification. Density periodicity/positivity/unit mass are also absent, openly so in the note; they are unnecessary when the weak equations themselves are assumed on the specified cell.

## Independent proof of the generalization

Set φ=u₁-u₂. Its C2 regularity and periodicity make it an admissible test in both weak equations. Subtract them. The initial terms cancel because m₁(0)=m₂(0), and the terminal terms vanish because φ(T)=0. The result is integral ((m₁-m₂)(φ_t+νΔφ) -(m₁ b₁-m₂ b₂)·Dφ)=0. The HJB difference gives φ_t+νΔφ=H₁-H₂-(F₁-F₂). Negate and substitute to obtain exactly the three terms in the note and Lean. This proof works for arbitrary real ν and continuous independent drift. It proves the concrete periodic generalization under plan.md section 14 without any monotonicity premise.

## Vacuity and definitions

For T>0, all integrands are continuous on the compact closure, and `partialDeriv`, spatial gradient and Laplacian are genuine by C2. There is no nonintegrable-zero trick. For T≤0, Lean uses the set integral on `Ioo 0 T`, which is empty. The note expressly describes this convention, so its integral must be read as that set integral, not as an oriented integral from 0 to negative T. The substantive case has witness T=1,u₁=u₂=0,m₁=m₂=1,H₀=DpH₀=F=0. No existential witnesses/constants or divisions occur. No project structure hides a premise; IsPeriodic expands to all lattice translations. The standard support, L∞ duality, and L1 compactness traps do not arise. Gradient/Laplacian now live in Spec; the omission-from-challenge explanation is obsolete.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: 989 notes, 0 problems. It emitted five unrelated proved/open-task warnings and an aggregate 388-upstream-declarations notice; no warning names this statement or a nullary Prop in its closure. The project definitions used here were also read directly. No other comparison or seeded fixture was consulted. This is a fidelity review, not a fresh kernel/build certification; no build or audit-recording command was run.
