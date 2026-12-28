# Codex's objections to four Gomes–Üçer definition notes, 26 November 2026

Codex's audits of the Gomes–Üçer definition notes on branch `land/gu` passed every note but four.
Antigravity passed all four. The comparisons are in `reviews/<note>.comparison.md`.

1. **GU-MFG-Solution.** Definition 1.1 of the paper (`main.tex`, l. 257–264) states the
   Hamilton–Jacobi inequality in the sense of distributions and calls it equivalent to the pair
   $u_t^{\rm s}\ge0$ and $-u_t^{\rm ac}+H(\cdot,Du,m)\le0$ a.e. The distributional inequality, and
   the equivalence, presuppose $H(\cdot,Du,m)\in L^1_{\rm loc}(Q)$, which the paper leaves implicit.
   `IsMFGSolution` states the pair without that integrability, and Codex gives a counterexample
   with $H=-1/|t-\tfrac12|$ for which the zero tuple satisfies the pair. Codex also notes that the
   note's Fidelity claimed term-by-term integrability on the right side of point 7, where only the
   combined integrand is integrable.
2. **GU-BV-Function.** The note identifies the witnesses as interior traces, unique up to null sets,
   without asking $T>0$. At $T=0$ any constant is a trace of $u=0$.
3. **GU-Initial-Traces-Agree.** The same: at $T=0$ the zero function does not agree with itself.
4. **GU-Signed-Integral.** The Statement does not say that a non-integrable Jordan part contributes
   $0$ (Mathlib's Bochner convention).

## Rulings

**26 November 2026, the owner.** (1) `IsMFGSolution` is kept as it is. The integrability of
$H(\cdot,Du,m)$, which the paper leaves implicit, is a stated restriction in the note
GU-MFG-Solution rather than a field of the definition, and it is recorded as the finding
`GU-MFG-SOLUTION-H-INTEGRABILITY` in `paper_registry/GomesUcer2026.toml`. No `Spec/` or challenge
change. (2)–(4) are wording fixes to the notes, with no Lean change.

All four notes were reworded on `land/gu`. Their fingerprints change, so both audits of each must
be redone.
