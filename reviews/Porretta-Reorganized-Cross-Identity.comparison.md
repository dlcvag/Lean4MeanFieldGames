# Fidelity comparison: Porretta-Reorganized-Cross-Identity

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source read before the target Lean: GPV pp. 61,70-71, Lemma 6.20 in Section 6.8, inheriting C2 phi,psi from Lemma 6.15. Same smooth periodic positive solution and initial/terminal data as (6.2)-(6.3), with epsilon=1,V=0. Universal phi,psi. The left side contains F(m)phi'(u)psi(m), one-half phi'(u)|Du|^2(psi(m)+psi(m0)), psi''(m)|Dm|^2 phi(u), and m psi''(m) Dm.Du phi(u). The right side contains the source coupling term at psi(m0), the two |Du|^2 correction terms, terminal integral (psi(m0)-psi(mT))phi(uT), and integral Delta(psi(m0))phi(u). No constants or existential witnesses.

Verdict: PASS

The full identity and terminal sign agree with the source reading supported by its proof; note, Lean, and independent challenge have the same formula.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| d : ℕ | standing | Finite periodic spatial dimension. |
| T : ℝ | source | Terminal time. |
| hT : 0<T | source | Positive horizon in (6.2). |
| u | source | Classical value function. |
| m | ruled | plan.md section 14; signed densities also satisfy this algebraic identity, proof below. |
| m₀ | source | Initial trace. |
| m_T | source | Terminal density trace used in Lemma 6.20. |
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
| hm_T | source | For every x, m(T,x)=m_T(x). |

## Source → note → Lean and challenge

Read the complete declaration in `CrossEstimates.lean` and its challenge. Extracted signatures agree after whitespace normalization. The source page 70 was visually inspected: the binary plus before the terminal boundary integral is indeed missing at the line break. Its proof and the time integration give a plus. The note expressly records this reading and the additional sign issue in display (6.20) on p.71. No GPV misprint registry file was present; that record still needs maintenance, but this audit changes only its requested comparison. The mathematical formula audited here is unambiguous.

## Independent proof and signs

Use A=φ(u), B=ψ(m)-ψ(m₀) in the adjoint calculation. The initial time term is zero; the terminal contribution is -integral φ(u_T)(ψ(m_T)-ψ(m₀)), hence the plus terminal term in the statement. Expand the HJB and FP chain rules. Integrating (ψ(m)-mψ'(m))Δu against φ(u) gives the cross-gradient contribution mψ''(m)Dm·Du φ(u) and the |Du|² correction (ψ-mψ')φ'. Combining with the divergence of ψ(m₀)Du gives the coefficient φ'/2 times ψ(m)+ψ(m₀). The remaining initial-density Laplacian enters with plus sign on the right. This yields the four left terms and four right terms individually, not merely a cancellation of undefined integrals.

The proof applies without positivity, unit mass, or convexity of the compositions, so the concrete generalization is justified under plan.md section 14. The note's explanatory phrase about nonnegative terms must not be read as saying every term is nonnegative for arbitrary φ,ψ: the mixed-gradient term in particular has no fixed sign. The Statement itself makes no such assertion. In d=0 both sides reduce to integral F(m₀)φ'(u)ψ(m₀), since the density is constant.
## Definitions, integrability and vacuity

Read `AnalysisBase/Spec/Domains/Torus.lean`: IsPeriodic means invariance under all integer shifts; partialDeriv is fderiv evaluated on the coordinate unit vector; euclideanCell is precisely (0,1]^d in Euclidean coordinates. No project bundle is used, so there are no hidden fields. Smoothness of u,m and their traces, and C2 regularity of φ,ψ, give every displayed derivative its classical meaning. F itself need not be continuous: on the whole closed cylinder hhj identifies F(m) with a continuous expression in derivatives of u. All other factors are continuous there. Compact closure then gives genuine integrability of each term before linearity/Fubini is used. Only division by 2 occurs.

For any real constant c and any F, m=c and u(t,x)=a+F(c)(T-t), with m₀=c,u_T=a, witness satisfiability; φ,ψ can be any C2 functions. This also explains why removing positivity/mass does not make the identity false. Smooth global lifts are a representation of smooth functions up to the compact cylinder boundary, obtainable by time extension, not a PDE premise outside the cylinder. All sums and equations are literal, and no parameter is a nullary proposition in disguise. There are no existential constants or solution-dependent witnesses. The support, L∞-duality, vector-valued target and L1 compactness traps do not apply. These are the actual identities named by the notes, not weaker stand-ins for the later estimates.

## Mechanical warnings and scope

`python3 tools/mfg.py coherence` without `--write` reported 989 notes and 0 problems; its five proved/open-task warnings concern other notes, and its 388-upstream-declarations message is aggregate. There was no target-specific or nullary-Prop warning. The definitions in this statement's project closure were inspected directly. No other comparison or seeded fixture was read, and no build or audit-record command was run.
