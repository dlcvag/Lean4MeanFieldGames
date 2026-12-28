# Prob-Simplex-Variational-Equilibrium-Exists-Unique-Strict-Mono

## Source premises

FGU 2025 §2.4 Theorem 2.16 takes a reflexive Banach space, nonempty convex K and monotone coercive A into the dual. Some u in K works for every v in K with A(v) paired against v−u. Remark 2.17 uses hemicontinuity to evaluate at u. The local §5.2 of docs/proposals/FINITE-STATE-MFG.md asks for unique u for every continuous strictly monotone A on any nonempty finite-state probability simplex.

| Binder or hypothesis | Classification |
|---|---|
| ι state type | source |
| Fintype ι | source |
| Nonempty ι | source |
| simplex coordinate nonnegativity for each i | source |
| simplex mass sum equals one | source |
| m₁ first vector | source |
| m₁ belongs to simplex | source |
| m₂ second vector | source |
| m₂ belongs to simplex | source |
| A ambient operator | source |
| hCont continuity on simplex | source |
| hStrictMono strict positive pairing | source |
| m₁ ≠ m₂ for strict pairing | source |
| i summation index | source |
| m_star unique equilibrium in simplex | source |
| ν comparison vector | source |
| ν belongs to simplex | source |

Verdict: PASS

FGU-monotone_revised.pdf lines 432–461 and 44 support the note’s distinction between existence and the local uniqueness addition. The finite simplex is nonempty, compact and convex in a reflexive space. Boundedness makes coercivity at infinity vacuous and continuity gives hemicontinuity. In lean/MFG/Spec/FiniteState/Basic.lean strict positivity concerns distinct simplex points only. It implies ordinary monotonicity, with equality on the diagonal. The identity map satisfies it by a sum of squares. In lean/MFG/FiniteState/Existence.lean the operator is evaluated at m_star and the sign is ν−m_star. Testing two candidates against one another gives a nonpositive pairing, excluding distinct solutions. The unique point depends on ι and A restricted to the simplex, before every ν. Even a singleton has exactly one solution. Plain monotonicity alone would allow the zero operator and every two-state mixture.

The statement is readable in the stated conventions. No additional support, duality, weak compactness or target-space assumption enters. No statement-specific warning from mfg.py coherence. Its two failures concern stale book editions.
