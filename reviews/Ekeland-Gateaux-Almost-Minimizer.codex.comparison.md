# Fidelity comparison: Ekeland-Gateaux-Almost-Minimizer

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source premises reconstructed before the note and Lean

This section was written before opening the note body, implementation, or challenge. I inspected the local source `literature/books/foundations/EkelandTemam1999.pdf` as page images, not another auditor's comparison. The citation key `Ekeland` identifies Ekeland–Témam, *Convex Analysis and Variational Problems*, SIAM 1999. Chapter I's introduction (printed p. 3, PDF p. 18) fixes real vector spaces. Definition I.5.2 (printed p. 23, PDF p. 38) defines the directional derivative by the right limit of the difference quotient; Gâteaux differentiability means all directional derivatives are represented by one continuous linear functional in the topological dual. Replacing the direction by its negative gives the corresponding two-sided line derivative. The derivative need not vary continuously with its base point, and Fréchet differentiability is not assumed.

Section I.6 begins on printed p. 28 (PDF p. 43) with the standing hypothesis that V is Banach. Theorem I.6.1 and its setup on printed pp. 29–30 (PDF pp. 44–45) assume an l.s.c. function F with finite infimum, -infinity < inf F < +infinity. Corollary I.6.1, printed p. 30 (PDF p. 45), adds real-valuedness and Gâteaux differentiability. Given epsilon>0 and u in V satisfying F(u)<=inf F+epsilon, there exists v in V such that F(v)<=F(u), ||u-v||<=sqrt(epsilon), and ||F'(v)||_*<=sqrt(epsilon). The proof uses Theorem I.6.1 with lambda=sqrt(epsilon), differentiates its variational inequality in every direction and its negative, and obtains the dual operator norm bound. The witness v may depend on V,F,epsilon,u and need not be unique; the displayed bound has the universal numerical coefficient 1. No convexity, finite dimension, attained minimum, reflexivity, or derivative-continuity assumption occurs.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe parameter `u_1` | typing | Universe polymorphism only. |
| `E : Type u_1` | source | Ambient V. |
| `[NormedAddCommGroup E]` | standing | Section I.6, printed p. 28, fixes a Banach space. |
| `[NormedSpace ℝ E]` | standing | The space is real by Chapter I's convention and Banach by §6. |
| `[CompleteSpace E]` | standing | Banach completeness from §6, essential for Ekeland's principle. |
| `F : E → ℝ` | source | Real-valued function in Corollary I.6.1. |
| `F' : E → StrongDual ℝ E` | source | Its Gâteaux derivative as a continuous functional. |
| `hlsc : LowerSemicontinuous F` | source | Lower semicontinuity. |
| `hbdd : BddBelow (Set.range F)` | standing | The setup of §6.2 assumes finite infimum; nonempty real-valued range supplies the other side. |
| `hderiv` | source | Gâteaux differentiability everywhere. |
| `x : E` inside `hderiv` | source | Every base point. |
| `v : E` inside `hderiv` | source | Every direction, independently of x. |
| `t : ℝ` inside the line function | typing | Scalar parameter for the difference-quotient derivative. |
| `ε : ℝ` | source | The approximation tolerance. |
| `hε : 0 < ε` | standing | Positive error in the Ekeland construction and its choice λ=√ε. |
| `u : E` | source | The given approximate minimizer. |
| `hu : F u ≤ sInf (Set.range F) + ε` | source | Equation (6.14). |
| Existential output `v : E` | source | The perturbation point of the corollary. |
| Output `F v ≤ F u` | source | Equation (6.15). |
| Output `‖u-v‖ ≤ √ε` | source | Equation (6.16). |
| Output `‖F' v‖ ≤ √ε` | source | Equation (6.17), operator norm in the dual. |

No project structure or bundle occurs in this statement. `StrongDual` is the upstream type of continuous linear maps into ℝ, so its linearity and continuity realize the source's dual, rather than hiding an existence hypothesis.

## Source against note; note against Lean

The citation is exact: Corollary I.6.1, printed p. 30, gives all three inequalities with the coefficient 1. The source's Banach and finite-infimum assumptions occur in the preceding section setup and are correctly made explicit in the note. The note's real-valued restriction is already in the corollary, although its parent variational principle is extended-real-valued. The note retains Gâteaux, rather than requiring Fréchet, differentiability. Its parenthetical line-derivative explanation matches Definition I.5.2: right limits in all directions represented by one linear functional imply two-sided line differentiation by using the negative direction.

I compared `ekeland_gateaux_sqrt` in `lean/AnalysisBase/Convex/EkelandTemamComplements.lean` and `Challenges/AnalysisBase/Convex/EkelandTemamComplements.lean`. Their signatures coincide and match all quantifiers, norm bounds and ordering of witnesses in the note. `sInf (Set.range F)` is exactly the real infimum under the stated nonempty bounded-below hypotheses. No equality to an unattained minimum is presumed.

## Witness dependence and proof check

For each choice of E,F,F',ε,u and proofs of the assumptions, the conclusion permits its own v. It does not assert a single v works for all ε or initial points, a uniform selection, uniqueness, or measurable dependence. The numerical coefficient 1 depends on none of those data, precisely as in the source. An independent check is to apply Ekeland with slope δ=√ε>0: F(v)+δ||u-v||<=F(u) and F(v)<=F(w)+δ||v-w||. Boundedness below gives F(v)>=inf F, hence δ||u-v||<=ε=δ². For each direction ξ, take w=v+tξ, t>0, divide by t and let t decrease to 0. This gives F'(v)(ξ)>=-δ||ξ||; applying it to -ξ gives the opposite inequality. Therefore ||F'(v)||<=δ. This proves every conjunct without convexity or stronger differentiability.

## Vacuity, junk values, definitions, and readability

The space is nonempty because it has 0; its real-valued function has nonempty range and `hbdd` prevents a junk conditional infimum. For example F≡0, F'≡0, any real Banach E, any ε>0 and any u satisfy every premise, and v=u works. There is no assumption of the desired almost-critical point.

The derivative is supplied with `HasDerivAt`, so no zero fallback from bare `fderiv` is available. `Real.sqrt ε` is positive because ε>0; divisions by δ in the mathematical argument are legitimate. No integral is present. The operator norm is the genuine norm of the continuous functional. There is no quotient representative or arbitrary choice in any statement-level definition; the existential theorem naturally need not choose a canonical v. The full local corollary is retained, including its distance bound: it has not been weakened to just a minimizing sequence or small derivative at an unrelated point.

All assumptions are standard Banach-space language. Compact support on restricted measures, L-infinity duality, vector-valued integration, and bounded-L1 weak compactness are not used. No finite-dimensionality or reflexivity assumption is smuggled in.

## Mechanical warnings and scope of checking

The parent auditor ran `python3 tools/mfg.py coherence` read-only during this review. It exited 1 because the built book edition is out of date; its named task-status warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, and it reports 331 upstream declarations without notes. It printed no warning for this declaration and no nullary `Prop` warning for its closure. This statement uses no project-defined bundle, structure, or proposition: its types and predicates are Mathlib objects. I inspected their relevant meaning and the local declaration/challenge text; I did not rebuild or record an audit. The book warning is not evidence of a defect in this statement.

Verdict: PASS — source, note, implementation, and challenge agree, including the source's standing Banach/finite-infimum assumptions, all three quantitative bounds, and the permitted dependence of the witness.
