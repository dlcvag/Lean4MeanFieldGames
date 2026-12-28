# Fidelity comparison: Potential-Simplex-Minimizer-And-VI

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source availability checked before opening target Lean. The bibliography identifies Gomes (2011), Allerton pp.998-1001; Gomes-Mohr-Souza (2013), Applied Mathematics & Optimization 68,99-143; and (for KKT) Gomes-Mohr-Souza (2010), JMPA 93,308-328. None of these papers is present anywhere under literature/ (recursive filesystem inventory, including ignored files). Their cited premises and quantifiers therefore cannot honestly be reconstructed from a local source. This is an unresolved source-verification failure, not permission to infer premises from Lean. GPV printed p.67 Proposition 6.14 was read: it concerns smooth periodic PDE solutions -u_t+H=epsilon Delta u+Phi'(m), m_t-div(m D_p H)=epsilon Delta m and conserves integral Hm-Phi(m)+epsilon Du.Dm. It does not print a finite-state ODE theorem or either simplex assertion. Any mathematical verification below is independent, not a claimed reconstruction of the missing papers.

Verdict: FAIL

The theorem and its prose agree and have a direct proof, but neither cited paper is in literature/, so the claimed source match and the provenance of its chord-derivative replacement cannot be verified.

## Binder and hypothesis accounting

The `excess` entries below mean that no checked source passage or applicable recorded ruling establishes their provenance. They are not assertions that these mathematically sensible premises are redundant. With the cited sources absent, a source-faithfulness PASS would be unjustified.

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| universe u and ι : Type u | typing | Finite-coordinate index type. |
| [Fintype ι] | standing | Finite-state setting; source text itself absent. |
| [Nonempty ι] | excess | Essential nonempty-simplex premise; no available source passage to classify it as source/standing. |
| Φ | typing | Real potential function. |
| F | typing | Real coordinate-valued map. |
| hCont | excess | Continuity on the simplex; cited source formulation unavailable. |
| hDiff | excess | One-sided chord derivative hypothesis; exact source formulation unavailable. |
| m in hDiff | typing | Universal base probability vector. |
| m∈ProbSimplex ι | excess | Source domain to be verified; local definition unpacked below. |
| ν in hDiff | typing | Universal target probability vector. |
| ν∈ProbSimplex ι in hDiff | excess | All admissible simplex chords. |
| s in hDiff | typing | Real chord parameter. |
| Icc 0 1 and evaluation at 0 in hDiff | excess | Boundary-valid derivative convention not verified from missing source. |
| m_star in conclusion | typing | Existential minimizer vector. |
| m_star∈ProbSimplex ι | excess | Requested probability-vector witness; source statement unavailable. |
| IsMinOn Φ simplex m_star | excess | Global minimization conclusion; source comparison incomplete. |
| ν and ν∈simplex in the VI conclusion | excess | Every probability-vector competitor. |
| ProbSimplex coordinate nonnegativity field | standing | Definition of a finite probability vector: all coordinates nonnegative. |
| ProbSimplex unit-sum field | standing | Definition of a finite probability vector: sum exactly one. |
| i in nonnegativity and finite sums | typing | All finite-state coordinates. |
| competitor in IsMinOn | typing | Every point of the specified simplex, not only a neighborhood. |

## Source → note → Lean

Read `lean/MFG/Potential/FiniteState.lean:73` and `ProbSimplex` in `MFG/Spec/FiniteState/Basic.lean`. The conclusion is existence of a global minimizer together with its VI, not the converse. The note correctly includes nonempty finite ι, continuity, the derivative along every simplex chord at s=0 within [0,1], and both conclusions. The source-specific claim “Matches Gomes (2011) ... Gomes, Mohr, and Souza (2013)” is unverifiable with the supplied corpus; neither the statement nor its standing conventions may be reconstructed by trusting that sentence. No replacement `project-lemma` disclosure is present.

## Independent mathematical proof

The simplex {m_i≥0,Σm_i=1} is a closed bounded subset of finite-dimensional coordinate space, hence compact. Nonempty ι supplies a vertex e_i, so compactness and continuity give m*. Convexity of the simplex puts m*+s(ν-m*) in it for 0≤s≤1. Its potential is no smaller than Φ(m*), so every positive difference quotient at s=0 is nonnegative. The asserted genuine within derivative, taken along an interval accumulating on the right, is the limit of those quotients. Therefore Σᵢ F_i(m*)(ν_i-m*_i)≥0 for every ν in the simplex. This proves precisely the actual statement without convexity of Φ, interiority, differentiability outside the simplex, or differentiability of F. The witness m* may depend on ι and Φ (the chosen witness is allowed to depend on all supplied data); no uniform constant is claimed.

## Counterexamples and limits of this failure

No mathematical counterexample to this theorem was found: the preceding proof establishes it. The FAIL is missing mandatory source evidence, not a claim of false mathematics, so it would be dishonest to manufacture a counterexample to the conclusion. A boundary diagnostic confirms that one must not replace this conclusion by unrestricted Euler–Lagrange equalities: on two states Φ(m)=m₂ and F=(0,1), the minimizer (1,0) satisfies the stated VI but the two F-components are unequal. A nonemptiness diagnostic is ι=∅: its simplex has sum 0, not 1, so no minimizer exists. Both diagnostics are correctly handled by Lean.

## Definitions, vacuity, junk and scope

`ProbSimplex` has exactly nonnegativity and unit-sum conjuncts, both listed in the table; it is a subset of real coordinate space, not a quotient with representative choices. The chord parameter is within a genuine nondegenerate interval [0,1]. Even when ν=m gives a constant chord, it is just one of all tested directions; the hypothesis is not a zero-fallback derivative trick. Φ=0,F=0 and a singleton ι witness satisfiability. No integral, division or default value is in the statement. The proof's arbitrary vertex only establishes nonemptiness; it does not prescribe the output minimizer. `IsMinOn` is correctly global. The known support/duality/weak-L1 traps are irrelevant. The stale outside-Spec explanation is a documentation issue. A checked local source or an explicitly designated source-free project lemma is needed for a PASS.

## Mechanical warnings and verification scope

`python3 tools/mfg.py coherence` without `--write` completed with 989 notes, 0 problems. Its five proved/open-task warnings concern other notes; the 388 unnoted-upstream-declarations notice is aggregate. There is no target-specific/nullary-Prop warning. The project predicates were unfolded directly rather than trusting their names. No other comparison or seeded fixture was read. This is not a fresh build certificate; no build, audit-record command or Git-writing command was run.
