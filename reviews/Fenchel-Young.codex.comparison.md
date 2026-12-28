# Fidelity comparison: Fenchel-Young

Auditor: codex. Date: 2026-11-27.

## Source premises recorded before opening Lean or challenges

Brezis Section 1.4, printed p. 11, Remark 7, equation (11) (PDF p. 26): E is a real normed space, f:E→(−infinity,+infinity] has nonempty effective domain; f*(l)=sup_x(l(x)−f(x)). For every x in E and every continuous linear l, l(x)≤f(x)+f*(l). Neither convexity nor lower semicontinuity is assumed in this definition and inequality. Ekeland–Témam I.4 pp. 16–17 and I.5 p. 21 use the same pairing and supremum. There are no existential constants.

These premises were written before reading the complete note, its Lean statement, or its challenge. Only citation lines from the notes were inspected to locate sources. Local PDFs were inspected directly (the Ekeland–Témam scan visually); no other auditor comparison was read.

Verdict: PASS — The proper-function statement and its extended-real guards match the source.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| universe u | typing | Universe levels do not impose a mathematical size restriction. |
| E : Type* | standing | Real ambient space in the cited source; normed setting under plan.md section 14. |
| [NormedAddCommGroup E] | standing | Additive group and norm of the ambient real normed space. |
| [NormedSpace ℝ E] | standing | Compatible real scalar multiplication. |
| f : E → EReal | source | Function whose conjugate is taken. |
| hf : IsProper f | standing | Source proper-function convention: no minus infinity and a nonempty finite domain. |
| hf.1 : ∀ z, f z ≠ ⊥ | standing | First conjunct of the project predicate; every z in the ambient space. |
| hf.2 : ∃ z, f z ≠ ⊤ | standing | Second conjunct; combined with the first, a finite-value witness, not an optimizer. |
| x : E | source | Every primal point, including points outside the finite domain. |
| p : StrongDual ℝ E | source | Every continuous dual functional. |
| z : E in conjugate supremum | source | All primal points, not a restricted testing class. |

The table expands the project-defined predicates used by this target. There is no additional project-defined structure with hidden fields; `StrongDual`, `ContinuousLinearMap`, `ConvexOn`, and normed-space instances are upstream types. In particular `ConvexOn` includes convexity of the domain as well as the Jensen inequality.

## Source against note; note against Lean

Brezis p. 11, Remark 7, equation (11), is exactly the inequality for every x,p and proper f. No convexity, l.s.c., attainment, or finite-dimensional condition is added. The note's Fidelity text understates Brezis's generality when it mentions l.s.c. convex functions, but the Statement and Lean both retain the general proper-function result. The target is the full Fenchel–Young inequality, not an equality or finite-domain special case.

## Definition checks

**Body: PASS.** `IsProper f` unfolds to `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`. `conjugate f p` is the complete-lattice supremum of `p x − f x` over all x. Where used, `subdifferential` explicitly requires both finite-value guards and the global affine supporting inequality. These are precisely the source formulas, not surrogate properties.

**Carrier/type: PASS.** Functions take values in EReal, and slopes are continuous real linear functionals; pairing values are finite real numbers. **Independence of representatives: PASS.** These are actual functions and functionals, with no quotient representatives. **Characterization: PASS.** The bodies give the full source definitions. **Arbitrary choice: PASS.** Supremum/infimum in EReal is mathematically specified; noncomputability is not a zero fallback or a selected optimizer.

## Quantifiers and witness dependence

There are no existential constants or witnesses. x and p are independently universally quantified. The global support test in the equality case ranges over every y.

## Vacuity, junk values, and known traps

For f=0 on R, p=0, every x satisfies equality and p is a subgradient. For an affine f(t)=at+b, p(t)=at gives equality at all x. If f(x)=+infinity, the subgradient is empty and equality with the finite pairing is false; Young remains a legitimate inequality. Properness gives a finite test point, hence f*(p)>−infinity, so f(x)+f*(p) never invokes the mixed-infinity addition convention. No toReal conversion appears in the statement.

The compact-support/restricted-measure trap, the false identification of the dual of L-infinity with L1, weak compactness from an L1 bound, and missing vector-valued integration hypotheses do not occur here. The dual is the actual continuous real dual, not a representation by integrable functions. No integral, `fderiv`, or arbitrary `Classical.choose` value occurs in the statement or its local definitions.

## Mechanical warnings and scope of verification

`python3 tools/mfg.py coherence` completed with exit code 1: the built book edition is out of date. It printed three unrelated open-task warnings (GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters) and the aggregate notice that 388 upstream declarations have no note. It printed **no warning for this statement**, including no zero-argument Prop warning. Inspection of the actual local definition closure found no fixed proposition smuggled in as a hypothesis. The book failure is not a mathematical failure of this target.

The production and challenge signatures were compared directly, with whitespace normalized, and match. This was a statement/definition audit, not a new compilation or proof certification. No other auditor comparison or seeded-test fixture was read. No audit/approval record was made.
