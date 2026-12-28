# Fidelity comparison: Porretta-Cross-Identity

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source read before the target Lean: GPV printed pp. 61,68, equations (6.2)-(6.3), Lemma 6.15, in Section 6.8. Fix T>0 and the unit periodic torus. All solutions/data are smooth by the chapter's standing assumptions; m and m0 are positive, integral m0=1. Set epsilon=1,V=0. The equations are -u_t-Delta u+|Du|^2/2=F(m), m_t-Delta m-div(m Du)=0 with u(T)=uT,m(0)=m0. For every pair C2 scalar functions phi,psi, the two composed equations paired with psi(m)-psi(m0) and phi(u)-phi(uT) give the displayed identity. Convexity/increasingness is mentioned in the proof but is unnecessary for this equality. No constants or solution-dependent witnesses occur.

Verdict: PASS

The complete composed-equation identity agrees with GPV Lemma 6.15, the note, and its independent challenge. The removed sign/mass assumptions are unnecessary for this equality.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| d : ℕ | standing | Finite periodic spatial dimension. |
| T : ℝ | source | Terminal time. |
| hT : 0<T | source | Positive horizon in (6.2). |
| u | source | Classical value function. |
| m | ruled | plan.md section 14; signed densities also satisfy this algebraic identity, proof below. |
| m₀ | source | Initial trace. |
| u_T | source | Terminal trace. |
| F | ruled | plan.md section 14; no continuity of F away from the density range is needed, as shown below. |
| φ | source | First arbitrary C2 scalar composition. |
| ψ | source | Second arbitrary C2 scalar composition. |
| hu_reg | standing | Chapter 6 assumes smooth functions; global lift representation. |
| hm_reg | standing | Chapter 6 assumes smooth functions; global lift representation. |
| hu_per | standing | Torus convention. |
| hm_per | standing | Torus convention. |
| hm₀ | source | Pointwise initial data. |
| hu_T | source | Pointwise terminal data. |
| hhj | source | HJB equation with epsilon=1,V=0. |
| hfp | source | FP equation with epsilon=1,V=0. |
| hφ | source | C2 regularity in Lemma 6.15. |
| hψ | source | C2 regularity in Lemma 6.15. |
| t and t∈[0,T] in hypotheses | source | All equation/periodicity slices. |
| x in PDE and trace hypotheses | source | Every spatial point. |
| IsPeriodic: k and x | standing | Every integer shift and spatial point. |
| coordinate indices i (and nested derivative indices) | typing | Enumeration of Euclidean gradient/Laplacian/divergence coordinates. |
| t and x in the integrals | standing | Time (0,T] and unit periodic cell (0,1]^d; endpoint null sets do not change the source integrals. |

## Source → note → Lean and challenge

Read the declaration in `lean/MFG/Weak/CrossEstimates.lean` and `Challenges/MFG/Weak/CrossEstimates.lean`. Their signatures are identical after whitespace normalization, independently checked by extracting from each theorem name to `:= by`. The challenge imports only Mathlib and the torus Spec, never the solution. Every source coefficient/sign is retained: -φ''+φ'/2 on the left, and -ψ'' and -(ψ-ψ'm)Δu on the right. The data differences are respectively ψ(m)-ψ(m₀) and φ(u)-φ(u_T). The note's section locator should read §6.8, not §6.7; lemma and printed page are correct.

## Independent proof of the generalization

Let A=φ(u)-φ(u_T), B=ψ(m)-ψ(m₀), L=-∂t-Δ+Du·D, and L*=∂t-Δ-div(Du·). Chain rule and the HJB equation give exactly the note's first bracket as LA. Chain rule and FP give its second bracket as L*B. Periodic spatial integration by parts and the time product rule give integral (LA)B=integral (L*B)A plus the time boundary integral. That integral vanishes since A(T)=0 and B(0)=0. This uses neither positivity nor mass of m, nor convexity or monotonicity of φ,ψ. It proves the disclosed concrete generalization under plan.md section 14, rather than presuming that a source proof's unnecessary premises are needed. In d=0 the FP equation forces m constant, so both sides are zero.
## Definitions, integrability and vacuity

Read `AnalysisBase/Spec/Domains/Torus.lean`: IsPeriodic means invariance under all integer shifts; partialDeriv is fderiv evaluated on the coordinate unit vector; euclideanCell is precisely (0,1]^d in Euclidean coordinates. No project bundle is used, so there are no hidden fields. Smoothness of u,m and their traces, and C2 regularity of φ,ψ, give every displayed derivative its classical meaning. F itself need not be continuous: on the whole closed cylinder hhj identifies F(m) with a continuous expression in derivatives of u. All other factors are continuous there. Compact closure then gives genuine integrability of each term before linearity/Fubini is used. Only division by 2 occurs.

For any real constant c and any F, m=c and u(t,x)=a+F(c)(T-t), with m₀=c,u_T=a, witness satisfiability; φ,ψ can be any C2 functions. This also explains why removing positivity/mass does not make the identity false. Smooth global lifts are a representation of smooth functions up to the compact cylinder boundary, obtainable by time extension, not a PDE premise outside the cylinder. All sums and equations are literal, and no parameter is a nullary proposition in disguise. There are no existential constants or solution-dependent witnesses. The support, L∞-duality, vector-valued target and L1 compactness traps do not apply. These are the actual identities named by the notes, not weaker stand-ins for the later estimates.

## Mechanical warnings and scope

`python3 tools/mfg.py coherence` without `--write` reported 989 notes and 0 problems; its five proved/open-task warnings concern other notes, and its 388-upstream-declarations message is aggregate. There was no target-specific or nullary-Prop warning. The definitions in this statement's project closure were inspected directly. No other comparison or seeded fixture was read, and no build or audit-record command was run.
