# Fidelity comparison: Annihilator-Biorthogonal-Closure

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source premises recorded first

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Proposition 1.9 and the preceding notation, printed pp. 8-10. Source checked in `literature/books/foundations/Brezis2011.pdf`, especially PDF p. 24 (printed p. 9); the displayed overbars were checked visually. Bibliography key `brezisFunctionalAnalysisSobolev2010` names this book.

E is any real normed vector space; completeness is not assumed. For every linear subspace M of E, M-perp consists of continuous real linear functionals vanishing at every x in M, and its pre-annihilator consists of x in E annihilated by every member of M-perp. The first assertion is exactly preann(ann(M))=norm-closure(M). A separate second assertion for a subspace N of E* is only ann(preann(N)) containing norm-closure(N), not equality in general. There are no quantified constants or witnesses. The source's use of pre-annihilators must not silently be changed to an annihilator in E**.

This source reconstruction was written before opening the full note, its Lean implementation, or its challenge.

Source continuation checked before reading the implementation/challenge: Remark 6, printed p. 10, explicitly identifies ann(preann(N)) with weak-star closure of N in sigma(E*,E); thus this extra conclusion also has a printed source.

## Comparison and binder inventory

Verdict: PASS

The source's Proposition 1.9 and Remark 6 jointly support every conclusion in the note. In particular Remark 6 printed p. 10 supplies weak-star closure equality; the note does not falsely replace the source's norm-closure inclusion by equality. The real normed-space setting, with no completeness or reflexivity, is exactly the source setting.

The implementation `lean/AnalysisBase/FunctionalAnalysis/Annihilators.lean:234` and challenge `Challenges/AnalysisBase/FunctionalAnalysis/Annihilators.lean:27` agree binder for binder and conjunct for conjunct. The final comap is necessary because the original subspace N lives in the norm-topologized dual, while the closure must be taken on the weak-star topologized type.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe of E. |
| `E : Type u_1` | source | Arbitrary source normed space. |
| `[NormedAddCommGroup E]` | source | Normed vector space in section 1.3. |
| `[NormedSpace ℝ E]` | standing | Source's real scalar convention. |
| `M : Submodule ℝ E` | source | Arbitrary linear subspace of E. |
| `N : Submodule ℝ (StrongDual ℝ E)` | source | Arbitrary linear subspace of the continuous dual. |

There are no other statement binders or project-defined structures/bundles. Neither M nor N is secretly required to be closed. The submodule axioms are the upstream encoding of “linear subspace,” not unprinted extra hypotheses. The universal quantifiers in orthogonality range over every member of the indicated subspace and express the source's definitions.

Definitions were checked upstream: `topDualPairing ℝ E f x = f x`; `S.orthogonalBilin B` has carrier `{y | ∀ x ∈ S, B x y = 0}`. Consequently the `.flip` applied to M forms ann(M) in E*, and the unflipped pairing applied to N forms preann(N) in E. There is no bidual substitution. `StrongDual.toWeakDual` is the identity linear equivalence on underlying continuous linear functionals. Its target topology is sigma(E*,E), so map-closure-comap is exactly weak-star closure transferred back as a set, not norm closure.

Independent mathematical check: continuous functionals vanishing on M vanish on its norm closure; Hahn-Banach separates any point outside that closure from the closed subspace, giving the reverse biorthogonal inclusion. The same continuity argument gives closure(N) ⊆ ann(preann(N)). In the weak-star locally convex space, continuous linear functionals are finite linear combinations of evaluations, hence a single evaluation at some x∈E. Separation of a functional from the weak-star closed subspace closure(N) therefore produces an x∈preann(N) at which that functional is nonzero, proving the third conjunct. This argument does not require E complete or reflexive.

Nonvacuity is concrete: E=ℝ and M=N={0} give all three equalities/inclusions; M=E and N=E* also work. The distinction between norm closure and weak-star closure is substantive: E=ℓ1, E*=ℓ∞, and N=c0 has preann(N)={0}, hence double annihilator ℓ∞, strictly larger than its norm closure c0. N is weak-star dense because it contains every finitely supported sequence. The Lean statement correctly permits this example.

No constants or existential witnesses occur in the conclusion, so there is no hidden uniformity/dependence issue. There are no integrals, derivatives, denominators, quotient representatives, or arbitrary choices in the stated constructions. The dual is continuous and scalar-valued; no claim identifies (L-infinity)* with L1. The compact-support and L1 weak-subsequence traps are irrelevant. The normed setting is readable and directly used by Hahn-Banach; the target contains all three advertised source conclusions.

Mechanical check: root's read-only `python3 tools/mfg.py coherence` exited 0, reporting 686 notes and zero problems. It emitted no warning for this statement or its closure, including no zero-argument Prop warning; unrelated GPSM open-task warnings and the 331 missing-upstream-note count do not change this comparison. No build or audit-recording command was run.
