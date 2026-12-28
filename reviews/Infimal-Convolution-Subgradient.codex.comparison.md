# Fidelity comparison: Infimal-Convolution-Subgradient

Auditor: codex (OpenAI), 2026-12-08.

## Source premises reconstructed before target inspection

Brezis Exercise 1.23 pp.26–27 defines h(x)=inf_y(f(x−y)+g(y)); Ekeland–Témam I §5.1 pp.20–21 defines subgradients by finite contact and a global supporting inequality. Reconstructing their consequence: for proper f,g, any finite minimizing decomposition x=u+v gives partial h(x)=partial f(u) intersect partial g(v). The converse direction follows by adding inequalities and taking infima; the forward direction fixes one coordinate of the decomposition. No exact printed theorem with this combined statement has yet been located; do not mistake a consequence for an identified source theorem.

Sources inspected in the main checkout at `literature/`: `books/foundations/Brezis2011.pdf`, `books/foundations/EkelandTemam1999.pdf`, and `notes/ConvexDuality/convex_duality_lecture.tex`. Lecture standing conventions: real Banach spaces, continuous duals, norm topology, proper functions never −infinity and finite somewhere, sup empty = −infinity, inf empty = +infinity. Brezis uses real normed spaces in Chapter 1.

Verdict: PASS — The mathematical target matches its stated scope, with the source comparisons and rulings below.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| universe u | typing |
| E : Type u | typing |
| [NormedAddCommGroup E] | standing |
| [NormedSpace ℝ E] | standing |
| f : E → EReal | source |
| hf : IsProper f | source |
| hf.1: ∀ t, f t ≠ ⊥ | standing |
| hf.2: ∃ t, f t ≠ ⊤ | source |
| g : E → EReal | source |
| hg : IsProper g | source |
| hg.1: ∀ t, g t ≠ ⊥ | standing |
| hg.2: ∃ t, g t ≠ ⊤ | source |
| x : E | ruled (plan.md section 7, Restricted statements and project lemmas) |
| y : E, the attaining decomposition point | ruled (plan.md section 7, Restricted statements and project lemmas) |
| p : StrongDual ℝ E | source |
| hfy : f y < ⊤ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hgxy : g (x−y) < ⊤ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hmin : infConvolution f g x = f y + g (x−y) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| w : E, universal point in each subgradient inequality | source |
| z : E, arbitrary decomposition in infConvolution | source |
| subdifferential h x: h x ≠ ⊥ (h=f□g) | source |
| subdifferential h x: h x ≠ ⊤ | source |
| subdifferential f y: f y ≠ ⊥ | source |
| subdifferential f y: f y ≠ ⊤ | source |
| subdifferential g (x−y): g (x−y) ≠ ⊥ | source |
| subdifferential g (x−y): g (x−y) ≠ ⊤ | source |

## Comparison and independent checks

Source → note: this is explicitly tagged `project-lemma`; Fidelity says no located source states it and correctly identifies Brezis Exercise 1.23 as defining infimal convolution and Ekeland–Témam Definition I.5.1 as supplying the subgradient convention. The lecture does not contain this result. This satisfies the project-lemma ruling in plan.md section 7; the finite minimizing decomposition is a premise of this project lemma, not a falsely attributed book premise.

Note → Lean: x is the evaluation point, y the first component, and x−y the second. Both values are finite by hfy,hgxy and properness. The equality hmin is precisely finite attainment. The conclusion is an equivalence for every continuous p, not merely a one-sided inclusion. Neither convexity nor properness of the whole infimal convolution is silently assumed. Solution and challenge match.

Independent proof sketch required by the ruling: write h=f□g, u=y, v=x−y. If p supports h at x, then for any u′, h(u′+v)≤f(u′)+g(v); combining this with the supporting inequality for h and cancelling finite g(v) gives f(u′)≥f(u)+p(u′−u). Fix u instead to obtain the corresponding inequality for g at v. Conversely, for any w and any decomposition z+(w−z), add the two supports to get f(z)+g(w−z)≥f(u)+g(v)+p(w−x)=h(x)+p(w−x); take the infimum over z. Finite contact at x is supplied by hmin. All cancellations are of real quantities.

Nonvacuity: f=g=0 on ℝ and x=y=0 satisfies all premises, with p=0 in all three subdifferentials. The equivalence also correctly allows empty subdifferentials. If h takes bottom elsewhere, the left support condition fails; the right would supply a global finite affine lower bound and therefore also fails. There are no existential output witnesses; all x,y,p are arbitrary under the stated conditions.

## Definitions, arithmetic, readability and mechanical checks

I inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`. The project defines predicates/functions, not an additional opaque structure carrying hidden theorem assumptions. `IsProper` expands to the two fields listed in the table whenever used. Body verdict: correct (never bottom and finite somewhere). Carrier verdict: EReal is correct when paired with that predicate. Characterization verdict: equivalent to the source's proper extended-real functions. Representative-independence verdict: no quotient representatives occur. Arbitrary-choice verdict: none.

For the definitions used in this target: conjugate is the actual EReal supremum of finite evaluation minus function value; subdifferential requires finite contact and the global support inequality; infimal convolution is the actual infimum over decompositions, with top dominating an otherwise ambiguous mixed-infinity sum. Body, carrier, characterization, representative independence and absence of arbitrary choice all pass for their occurrences here. For proper inputs and their conjugates the mixed-infinity case cannot arise. `noncomputable` does not replace these extrema by `Classical.choose` witnesses. Real evaluation and real constants are explicitly coerced. In convexity assumptions, `ConvexOn` includes convexity of the domain itself as well as Jensen's inequality, and properness ensures `toReal` is evaluated only at finite values there. It cannot fabricate convexity from its infinity fallback. Standard library continuous-linear maps carry linearity and continuity, precisely the source's continuous dual and bounded operator, not project-specific extra premises.

The conclusion is the named mathematical claim, not a placeholder or a weaker bound substituted for an equality or attainment assertion. Hypotheses have standard mathematical meanings. The uses of the continuous dual never identify it with an L¹ space or assume reflexivity; no unjustified vector-valued target theorem, compact-support convention, L¹ weak compactness, derivative fallback, integral fallback, or division-by-zero is involved. Relevant extended-value and endpoint cases are checked above.

`python3 tools/mfg.py coherence` completed with 1078 notes and 0 problems. No warning was emitted for this statement or for a nullary Prop in its closure. The five emitted task-state warnings concern FGU/GPSM notes, not this audit; the aggregate notice of 426 undocumented upstream declarations does not identify a target-specific disguised assumption. This was a source/statement audit, not a new build or kernel replay. I inspected no other system's comparison and did not run audit/approve/review or any git-writing command.

Form validation: the requested absolute-path `audit-form` command accepted this comparison. Only the eleven requested comparison paths were modified in the worktree.
