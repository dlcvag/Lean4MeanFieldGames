# Report: ABGU-OPERATOR-COERCIVE

## Result
Proved, no `sorry`, no axiom, no new dependency. Build (in `examples/AlmadehBakaryanGomesUcer2026`):
`python3 <main>/tools/mfg.py with-slot --purpose "ABGU-OPERATOR-COERCIVE" -- lake build Papers.AlmadehBakaryanGomesUcer2026.Existence.Coercive`
-> `Build completed successfully (9081 jobs).` (one deprecation warning for `ContinuousLinearMap.add_apply`). `mfg.py check` not run.

## Proved (`Existence/Coercive.lean`, namespace `RankingMFPChallenge.Existence`)
- `coer_regOperator_eq_add_smul`: `A_ε = (𝒜_F̃ + 𝒜_g) + ε • RectW1p0.regularizer`.
- `regOperator_isCoercive` (Prop. 3.15): `IsCoerciveOperator (admissibleSet …) (regOperator … ε)`, hyps `hH hdata hg hT hq hε`.

## Proof (mirrors the paper)
`𝒜_F̃ + 𝒜_g` monotone on M0+ (`perspPart_monotone`, `rankPart_monotone`); the regularizer is coercive
(`RectW1p0.isCoerciveOperator_regularizer`, D nonempty by `zero_mem_admissibleSet`); Lemma 3.2 is
`IsMonotoneOperator.add_smul_coercive` (library).

## Comparison with the paper
The statement is the library's coercivity, `(A v - A v₀)(v - v₀)/‖v‖ → ∞`; the paper's `coercive` (l. 855)
differs by a bounded term. Agreed route: the library's form is proved directly via the library lemma.
I did NOT separately state the paper's own estimate (TASK.md lists no such item); the library statements
are the only ones proved. No deviation from the paper's argument.

## For the existence packet
`regOperator_isCoercive` plus `regOperator_isMonotone` and the hemicontinuity result feed the
Browder–Minty / VI existence theorems directly.
