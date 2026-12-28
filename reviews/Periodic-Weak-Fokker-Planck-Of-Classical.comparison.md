# Fidelity comparison: Periodic-Weak-Fokker-Planck-Of-Classical

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source read before the target Lean: GPV, Chapter 1, pp. 12-13, equations (1.1)-(1.2) and proof of Theorem 1.3; GomesUcer2026/main.tex, Lemma labelled strong.is.weak (2.2), read with its definitions. GPV uses classical smooth periodic solutions, whose FP equation is m_t-div(m D_p H)=epsilon Delta m. Multiplication by a smooth periodic test function, spatial integration by parts and time integration produce the endpoint terms integral m(T)phi(T)-integral m(0)phi(0). GU's lemma concerns the broader MFG-to-VI implication with its regularity and integrability assumptions; it is not a printed standalone arbitrary-drift classical-to-weak FP theorem. The elementary FP calculation itself needs true derivatives and integrable products; no convexity or monotonicity is needed.

Verdict: FAIL

The classical-to-weak identity is mathematically correct and matches Lean, but the claimed source attribution fails: neither GPV Theorem 1.3 nor GU Lemma 2.2 states this theorem, and the note does not declare it an unsourced project lemma as required by plan.md section 7.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| d | standing | Finite spatial dimension. |
| T | standing | Finite horizon. |
| hT : 0≤T | ruled | plan.md section 14; add the trivial zero horizon, proof below. |
| ν | ruled | plan.md section 14; integration by parts is valid for any real coefficient. |
| DpH₀ | ruled | plan.md section 14; general smooth periodic drift in concrete coordinates. |
| u | source | Classical value function giving the momentum argument. |
| m | source | Classical density. |
| hu_per | standing | Periodic spatial lift. |
| hm_per | standing | Periodic spatial lift. |
| hu_reg | standing | C2 classical regularity. |
| hm_reg | standing | C2 classical regularity. |
| hDpH₀_c1 | standing | C1 classical drift; enough for a genuine divergence. |
| hDpH₀_per | standing | Periodic coefficient for each fixed momentum. |
| hFP_classical | source | The pointwise FP equation. |
| φ | source | Arbitrary test function. |
| hφ_per | standing | Periodic test. |
| hφ_reg | standing | C2 classical test. |
| t, t∈(0,T), x in hFP_classical | source | Interior equation at every spatial point. |
| t, t∈(0,T), p in hDpH₀_per | standing | Every coefficient time/momentum slice. |
| t, t∈[0,T] in slice periodicity | standing | Every time slice, including traces. |
| IsPeriodic: k and x | standing | Universal integer shift and point. |
| t and x in integrals | standing | Time Lebesgue measure and periodic Euclidean unit cell. |

## Source → note → Lean

Read `lean/MFG/Uniqueness/TimeDependent.lean:301` and the spatial definitions. Its binders and conclusion agree with the note, including C2 u,m,φ, C1 drift, ν unrestricted, T≥0, and interior-time classical PDE. GPV Theorem 1.3 is uniqueness of a full classical MFG under Lasry-Lions monotonicity. GU's Lemma `strong.is.weak` is MFG-solution ⇒ VI-solution under the Hamiltonian monotonicity assumption, involving the full HJB/transport/terminal conditions. The audited result is the elementary integration-by-parts identity for an arbitrary drift, not either of those statements. This is a useful project lemma, but Fidelity neither says that no source prints it nor tags it `project-lemma`. Section 7 expressly requires that disclosure for auxiliary consequences.

**Counterexample to the claimed source match (not to the true identity):** take d=1,T=1,ν=0,DpH₀=0,u=0,m=-1, all constant. Every Lean hypothesis holds and the weak identity is valid for every periodic C2 test by the time fundamental theorem. This is not a source MFG solution: m is negative and cannot be a probability density. Thus this implication is not simply either cited theorem with the same premises/conclusion. More basically their conclusions are uniqueness and a variational inequality, respectively, not this test identity. No numerical counterexample to the actual Lean equality is asserted.

## Independent mathematical proof and generalization

For every x, integrate ∂t(mφ) over [0,T]. Substitute m_t=νΔm+div(m b), b=DpH₀(t,x,Du). Spatial periodicity cancels all opposite faces: integral Δm φ=integral m Δφ and integral div(mb)φ=-integral mb·Dφ. Fubini yields exactly the displayed endpoint identity. This proves the arbitrary-drift/real-viscosity version allowed as concrete calculus by plan.md section 14. T=0 gives equal endpoint integrals and an empty time integral. The argument needs no sign of m or ν and no identification of DpH₀ as a derivative; there is no H₀ binder.

## Definitions, vacuity and scope

C2/C1 hypotheses ensure genuine derivatives and continuity on the compact time-cell closure, so all boundary and spacetime integrals are integrable. A positive-density witness is m=1,u=0,DpH₀=0,T=1. There are no existential constants, division or arbitrary representative choices. The weak test is universally quantified, not restricted to a single test. The theorem is readable and useful but must be described as its own lemma, not as the cited source results. No density-of-compact-support, L∞-duality, or weak L1 convergence issue is involved. The claim that the derivative definitions are outside Spec is also stale. Repair concerns the source/Fidelity record, not the proved equation.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: 989 notes, 0 problems. It emitted five unrelated proved/open-task warnings and an aggregate 388-upstream-declarations notice; no warning names this statement or a nullary Prop in its closure. The project definitions used here were also read directly. No other comparison or seeded fixture was consulted. This is a fidelity review, not a fresh kernel/build certification; no build or audit-recording command was run.
