# Fidelity audit (claude, claude-audit-e): Lasry-Lions-Momentum-Gradient-Monotone

Fingerprint e2a64886dcc52b32f9f4d3def7fb135e338e6157aa15986156fc2a3c9b4a2acc, audited on main on 5 December 2026.

## Premises from the source
Ferreira-Gomes-Ucer 2025 (literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex), Assumption onH.monotone (hmon) and Remark rmk:cxty: H : T^d x R^d x R^+ -> R (R^+ = (0, infinity)), differentiable in p; for a.e. x in T^d and all (p1,m1), (p2,m2) in R^d x R^+, (-H(x,p1,m1) + H(x,p2,m2))(m1 - m2) + (m1 DpH(x,p1,m1) - m2 DpH(x,p2,m2)).(p1 - p2) >= 0. The remark: taking m1 = m2 gives, for a.e. x and every m > 0, convexity of H(x,.,m). Gomes-Ucer 2026 (literature/papers/GomesUcer2026/main.tex), Assumption onH.monotone and Remark rmk:cxty: same inequality for a.e. (t,x) in Q and (p_i,m_i) in R^d x [0,infinity); "taking m1 = m2 = m > 0 ... for a.e. (t,x), the map p -> DpH(t,x,p,m) is monotone; hence H(t,x,.,m) is convex". The quantifiers: the conclusion holds at every x where the hypothesis holds, for every m > 0 and every p1, p2.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | source | the dimension |
| H : R^d -> R^d -> R -> R (x in R^d instead of T^d, m in all of R) | ruled (plan.md section 14) | generalization of the torus to R^d: a periodic H is a special case, and my sketch below does not use periodicity; values at m <= 0 are never used (only 0 < m enters), so they are typing |
| DpH : R^d -> R^d -> R -> R^d, an independent field, not required to be the p-gradient of H | ruled (plan.md section 14) | generalization: the source's D_pH is the gradient; the derivation m1 = m2 never uses that DpH is a gradient, so the statement holds for any field; the conclusion is then the monotonicity of DpH (Gomes-Ucer's intermediate conclusion), not convexity |
| hLL : IsLasryLionsMonotone H DpH, the inequality (hmon) for every x (not a.e.) and all p1, p2, m1 > 0, m2 > 0 | ruled (plan.md section 7, "A stepping stone may be approved") | restricted case: the sources assume (hmon) for a.e. x only. The linked definition's Statement says "for all x", the note's Fidelity section has a bold "Scope" paragraph saying the sources' condition is a.e., giving a counterexample, and saying this note proves a pointwise case only |
| x, p1, p2 in R^d | source | universally quantified, as in the remark |
| m : R with hm : 0 < m | source | m > 0 as in Gomes-Ucer's remark (m in R^+ in Ferreira-Gomes-Ucer) |
| conclusion 0 <= sum_i (DpH(x,p1,m)_i - DpH(x,p2,m)_i)(p1_i - p2_i) | source | the monotonicity of p -> DpH(x,p,m), the Euclidean dot product written in coordinates |

## Own check of the mathematics
Put m1 = m2 = m > 0 in (hmon) at x: the first term vanishes and the second is m (DpH(x,p1,m) - DpH(x,p2,m)).(p1 - p2) >= 0; dividing by m > 0 gives the claim. Nothing uses periodicity, that DpH is a gradient, or values at m <= 0, so the two section-14 generalizations are true. The Statement is true as written.

## Note against Lean
`MFG.Uniqueness.lasryLions_dpH_monotone_in_p` takes hLL, x p1 p2, {m} with 0 < m and concludes `0 <= sum i, (DpH x p1 m i - DpH x p2 m i) * (p1 i - p2 i)`, matching the note's display (the note's `.ofLp i` is the coordinate). `IsLasryLionsMonotone` (MFG/Spec/Uniqueness/Basic.lean) is exactly (hmon) with the dot product written as a coordinate sum, for all x, p1, p2 and m1, m2 > 0; its docstring says "pointwise". Quantifiers, strictness (0 < m) and the inequality direction agree.

Vacuity: H = 0, DpH = 0 satisfies the hypothesis; so does H = |p|^2/2 - m, DpH = p. Junk values: no fderiv, integral or division occurs. Definitions: the predicate means what its docstring says. Constants: none. Weak target: the note is presented as the momentum slice of the remark, a restricted (pointwise) case, not as the sources' a.e. result. Readability: fine.

`mfg.py coherence` prints no warning for this note or its declarations.

Verdict: PASS
