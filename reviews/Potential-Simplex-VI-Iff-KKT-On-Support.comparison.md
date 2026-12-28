# Fidelity comparison: Potential-Simplex-VI-Iff-KKT-On-Support

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source availability checked before opening target Lean. The bibliography identifies Gomes (2011), Allerton pp.998-1001; Gomes-Mohr-Souza (2013), Applied Mathematics & Optimization 68,99-143; and (for KKT) Gomes-Mohr-Souza (2010), JMPA 93,308-328. None of these papers is present anywhere under literature/ (recursive filesystem inventory, including ignored files). Their cited premises and quantifiers therefore cannot honestly be reconstructed from a local source. This is an unresolved source-verification failure, not permission to infer premises from Lean. GPV printed p.67 Proposition 6.14 was read: it concerns smooth periodic PDE solutions -u_t+H=epsilon Delta u+Phi'(m), m_t-div(m D_p H)=epsilon Delta m and conserves integral Hm-Phi(m)+epsilon Du.Dm. It does not print a finite-state ODE theorem or either simplex assertion. Any mathematical verification below is independent, not a claimed reconstruction of the missing papers.

Verdict: FAIL

The finite-sum equivalence is correct and faithfully described by the note, but all three specifically cited finite-state sources are absent; source fidelity cannot be certified.

## Binder and hypothesis accounting

The `excess` entries below mean that no checked source passage or applicable recorded ruling establishes their provenance. They are not assertions that these mathematically sensible premises are redundant. With the cited sources absent, a source-faithfulness PASS would be unjustified.

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| universe u and ι : Type u | typing | Index type for finite coordinates. |
| [Fintype ι] | standing | Finite-state setting from the cited titles. |
| F | typing | Arbitrary vector-valued map; no derivative or potential is assumed. |
| m_star | typing | Specified real coordinate vector. |
| hm : m_star∈ProbSimplex ι | excess | The exact simplex theorem in the cited papers cannot be checked. |
| hm nonnegative-coordinate conjunct | standing | Meaning of a probability vector. |
| hm unit-mass conjunct | standing | Meaning of a probability vector. |
| ν in the left side | typing | Every real coordinate vector competitor. |
| ν∈ProbSimplex ι | excess | VI ranges over all probability competitors; source statement unavailable. |
| ν nonnegative-coordinate conjunct | standing | Meaning of a probability competitor. |
| ν unit-mass conjunct | standing | Meaning of a probability competitor. |
| i in the support equality | typing | Each finite state. |
| 0<m_star i | excess | Positive support test; source complementarity formulation unavailable. |
| i in the zero-coordinate inequality | typing | Each finite state. |
| m_star i=0 | excess | Inactive-coordinate test; source complementarity formulation unavailable. |
| j in λ=Σⱼm_star j F_j(m_star) | typing | Coordinate sum defining λ, not an arbitrary existential multiplier. |
| i in VI finite sum | typing | All state coordinates. |

## Source → note → Lean

Read `lean/MFG/Potential/FiniteState.lean:115` and `ProbSimplex` in Spec. Lean asserts exactly the note's iff: VI against all simplex points iff equality to λ on strictly positive coordinates and λ≤F_i on zero coordinates. The inequality has the minimization sign, not the opposite sign. λ is the explicitly determined finite sum Σm*_j F_j(m*); it is not freely chosen after seeing a test vector. F is arbitrary, as the note's Statement says; no potential-gradient or convexity assumption is hidden. The cited 2011/2010/2013 passages are not present under literature/, and their correspondence cannot be inferred from the Lean proof.

## Independent proof

Set a_i=F_i(m*) and λ=Σm*_i a_i. For a simplex vector ν, the VI is Σν_i a_i≥λ. Test each vertex e_i to get a_i≥λ. Since Σm*_i(a_i-λ)=0 and each summand is nonnegative, m*_i>0 forces a_i=λ. At a zero coordinate the lower bound remains. Conversely, support equality and the zero-coordinate bound imply a_i≥λ for every i by m*_i≥0. Multiply by ν_i≥0 and sum; Σν_i=1 yields the VI. No global continuity, differentiability, or convexity of F is needed. There are no existential constants/witnesses and λ depends only on F and m*.

## Counterexamples and limits of the verdict

There is no counterexample to this true equivalence; the FAIL is the absent source verification. Supplying a mathematical counterexample solely to justify that documentary failure would misrepresent the mathematics. Two explicit checks distinguish it from common false variants: with m*=(1,0) and F(m*)=(0,1), VI holds but equality of all F-components fails, so support cannot be dropped. With m*=(1,0), F(m*)=(0,-1), the zero-coordinate inequality fails and the VI fails at ν=(0,1), confirming the direction of the bound. These checks are correctly captured by the actual theorem.

## Definitions, boundary cases and traps

`ProbSimplex` is exactly nonnegative coordinates and unit sum; the table accounts for both conjuncts for both probability vectors. No project structures hide additional hypotheses. If ι is empty, hm is impossible because its sum is 0; the theorem is then vacuous, as the note says. With a singleton and m*=1, both sides hold for any F, providing a nonempty instance. Boundary points are genuinely included, without a false strict-positivity premise. There are no derivatives, integrals, divisions, defaults or representative choices. This is an optimality/VI characterization, not existence of a minimizer or a finite-state MFG equilibrium. The compact-support, L∞-duality, vector-completeness and weak L1 traps do not arise. Source availability (or proper source-free project-lemma designation) must be repaired before this can pass.

## Mechanical warnings and verification scope

`python3 tools/mfg.py coherence` without `--write` completed with 989 notes, 0 problems. Its five proved/open-task warnings concern other notes; the 388 unnoted-upstream-declarations notice is aggregate. There is no target-specific/nullary-Prop warning. The project predicates were unfolded directly rather than trusting their names. No other comparison or seeded fixture was read. This is not a fresh build certificate; no build, audit-record command or Git-writing command was run.
