# Fidelity comparison: Gateaux-Strict-Convex-Iff-Strictly-Monotone-Derivative

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source premises reconstructed before the note and Lean

This section was written before opening the note body, implementation, or challenge. I inspected the local source `literature/books/foundations/EkelandTemam1999.pdf` as page images, not another auditor's comparison. The citation key `Ekeland` identifies Ekeland–Témam, *Convex Analysis and Variational Problems*, SIAM 1999. Chapter I's introduction (printed p. 3, PDF p. 18) fixes real vector spaces. Definition I.5.2 (printed p. 23, PDF p. 38) defines the directional derivative by the right limit of the difference quotient; Gâteaux differentiability means all directional derivatives are represented by one continuous linear functional in the topological dual. Replacing the direction by its negative gives the corresponding two-sided line derivative. The derivative need not vary continuously with its base point, and Fréchet differentiability is not assumed.

Proposition I.5.5, printed pp. 25–26 (PDF pp. 40–41), states the NONSTRICT equivalence between convexity and monotonicity of the Gâteaux derivative on a convex subset A of real V. Proposition I.5.4 on printed pp. 24–25 gives strict convexity iff strict tangent inequalities for distinct u,v in A. The source does not print the strict monotonicity equivalence under this proposition number. A proposed strict version must therefore be identified as a consequence or project lemma. Its expected statement is: for every real-valued Gâteaux-differentiable F on convex A, strict convexity iff (F'(y)-F'(x))(y-x)>0 for all distinct x,y in A. No uniform positive modulus, derivative continuity, completeness, dimension restriction, or openness is required. Any such extension needs an independent argument, not an attribution as a verbatim source theorem.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe parameter `u_1` | typing | Universe polymorphism only. |
| `E : Type u_1` | source | Ambient real vector space V. |
| `[NormedAddCommGroup E]` | ruled | plan.md §7, “Restricted statements and project lemmas,” decision of 22 November 2026: this explicitly tagged project lemma has its own stated normed setting; the independent proof sketch below proves that setting. |
| `[NormedSpace ℝ E]` | ruled | plan.md §7, “Restricted statements and project lemmas,” decision of 22 November 2026: this explicitly tagged project lemma has its own stated normed setting; the independent proof sketch below proves that setting. |
| `C : Set E` | source | Source convex domain A. |
| `hC : Convex ℝ C` | source | The domain is convex. |
| `F : E → ℝ` | source | Real-valued function being tested; conclusions are restricted to C. |
| `F' : E → StrongDual ℝ E` | source | The continuous linear functional representing each Gâteaux differential. |
| `hderiv` | source | Genuine directional differentiation at every point of C. |
| `x : E` in `hderiv` | source | Every base point. |
| `x ∈ C` in `hderiv` | source | Differentiability is required on the domain. |
| `v : E` in `hderiv` | source | Every ambient direction. |
| `t : ℝ` in the line function | typing | Scalar parameter realizing the source's difference-quotient limit. |
| `u : E` in the right-hand side | source | First arbitrarily chosen domain point. |
| `u ∈ C` | source | Its source domain restriction. |
| `v : E` in the right-hand side | source | Second arbitrarily chosen domain point. |
| `v ∈ C` | source | Its source domain restriction. |
| `u ≠ v` in the right-hand side | source | The strict tangent source applies only to distinct points; the project consequence preserves that condition. |

## Source against note and independent proof sketch

The note has the `project-lemma` tag and candidly says Proposition I.5.5 “states only the non-strict equivalence” and “omits both directions of the strict counterpart,” which are proved here. Thus the source is background, not a claim that the strict theorem is printed there. `plan.md` §7's project-lemma ruling applies. Its chosen normed-space setting is explicit in the Statement. The source's broader locally convex setting is not being claimed as the scope of this new project theorem; §5.1 on printed p. 20 confirms that broader source convention.

Here is an independent proof in the declared setting. If F is strictly convex, the strict tangent inequalities at x and y are F(y)>F(x)+F'(x)(y-x) and F(x)>F(y)+F'(y)(x-y). Adding gives (F'(y)-F'(x))(y-x)>0. Conversely, fix x≠y in C and let d=y-x, φ(t)=F(x+td). Directional differentiability supplies the actual derivative φ'(t)=F'(x+td)(d) for 0<=t<=1, as well as endpoint continuity. For 0<s<t<1, the hypothesis applied to x+td and x+sd gives (t-s)(φ'(t)-φ'(s))>0. Hence φ' is strictly increasing. The mean-value theorem on subintervals of [0,1] then gives strict convexity of φ, and therefore F((1-t)x+ty)<(1-t)F(x)+tF(y) for 0<t<1. This proves the full claimed equivalence and uses no completeness, finite dimension, derivative continuity, or uniform convexity assumption.

## Note against Lean and challenge

The explicit Gâteaux hypothesis, domain restrictions, distinct-point condition, strict sign, and both implications in `strictConvexOn_iff_strictMono_gateaux` agree between the note, implementation, and challenge in `GateauxConvexity.lean`. The proof does not substitute injectivity for strict monotonicity: the paired difference is explicitly positive. This is the advertised complete project consequence, not a stand-in for Proposition I.5.5 itself.

## Definitions, vacuity, junk values, and readability

`StrongDual ℝ E` is Mathlib's abbreviation for continuous real-linear maps `E →L[ℝ] ℝ`, with its operator norm; it is not the algebraic dual and contains no asserted theorem. `ConvexOn` is the convexity of C together with the ordinary two-point convex-combination inequality for nonnegative coefficients summing to one. `StrictConvexOn` uses distinct points and strictly positive coefficients. Thus strictness is ordinary strict convexity, not uniform or strong convexity. There is no project-defined structure whose fields could hide another hypothesis.

`HasDerivAt` certifies the actual derivative of every scalar line restriction. The theorem does not read bare `fderiv`, a default derivative, a nonintegrable integral, or a division by zero. Right derivatives in all directions, represented by a linear functional, imply the two-sided derivative: the negative-side limit in direction v is the negative of the right-side limit in direction -v. No continuity of the derivative field is slipped in. Total F and F' are explicitly described in the notes; the conclusion only uses values on C.

The hypotheses are satisfiable: on E=ℝ take C=ℝ, F(x)=x² and F'(x)(v)=2xv. Empty and singleton convex domains are also admitted; the vacuity of distinct-pair inequalities there agrees with the standard definition of strict convexity. No nonempty-domain hypothesis is manufactured. This is scalar calculus, not vector-valued integration; restricted-measure compact-support, L-infinity duality, and bounded-L1 weak-subsequence traps are inapplicable. All analytic assumptions can be stated in ordinary mathematical language.

The result is an equivalence with no existential constants, witnesses, rates, or hidden uniformity. Both directions are quantified for every F,F' satisfying the displayed assumptions. There is no conclusion-assumption circularity.
## Mechanical warnings and scope of checking

The parent auditor ran `python3 tools/mfg.py coherence` read-only during this review. It exited 1 because the built book edition is out of date; its named task-status warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, and it reports 331 upstream declarations without notes. It printed no warning for this declaration and no nullary `Prop` warning for its closure. This statement uses no project-defined bundle, structure, or proposition: its types and predicates are Mathlib objects. I inspected their relevant meaning and the local declaration/challenge text; I did not rebuild or record an audit. The book warning is not evidence of a defect in this statement.

Verdict: PASS — this is an explicitly identified project lemma, its complete statement agrees with Lean and the independent challenge, and the proof sketch establishes the claimed strict equivalence under exactly its declared hypotheses.
