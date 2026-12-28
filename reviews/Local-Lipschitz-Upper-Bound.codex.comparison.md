# Fidelity comparison: Local-Lipschitz-Upper-Bound

Auditor: codex. Date: 2026-11-27.

## Source premises recorded before opening Lean or challenges

Ekeland–Témam I.2, Lemma 2.1 pp. 11–12 and Corollary 2.4 with proof pp. 12–13: a proper convex function on a real normed space, bounded above by a finite constant on a neighborhood, is locally Lipschitz. Its proof bounds |f(v2)−f(v1)| by (M−m)/(r0−r) times the distance on a smaller ball. No completeness or l.s.c. assumption is required. Quantifiers: any f, center x, radius r>0 and real upper bound M; there is a finite nonnegative Lipschitz constant on a smaller ball, uniformly for every pair of points there. The lecture guide, Lemma localLip, lines 533ff., explicitly uses the ball of radius r/4. That particular fraction is a derived quantitative choice, not a separate book hypothesis.

These premises were written before reading the complete note, its Lean statement, or its challenge. Only citation lines from the notes were inspected to locate sources. Local PDFs were inspected directly (the Ekeland–Témam scan visually); no other auditor comparison was read.

Verdict: PASS — The smaller-ball estimate is the normed-space quantitative form of the cited result.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| universe u | typing | Universe levels do not impose a mathematical size restriction. |
| E : Type* | standing | Real ambient space in the cited source; normed setting under plan.md section 14. |
| [NormedAddCommGroup E] | standing | Additive group and norm of the ambient real normed space. |
| [NormedSpace ℝ E] | standing | Compatible real scalar multiplication. |
| f : E → EReal | source | Proper convex function. |
| hf : IsProper f | standing | Source proper-function convention: no minus infinity and a nonempty finite domain. |
| hf.1 : ∀ z, f z ≠ ⊥ | standing | First conjunct of the project predicate; every z in the ambient space. |
| hf.2 : ∃ z, f z ≠ ⊤ | standing | Second conjunct; combined with the first, a finite-value witness, not an optimizer. |
| hc : ConvexOn on finite domain | source | Convexity in Corollary I.2.4. |
| x : E | source | Center of the upper-bound neighborhood. |
| r : ℝ | source | Radius of the upper-bound ball. |
| M : ℝ | source | Finite upper bound, not assumed positive. |
| hr : 0 < r | source | Nonempty genuine neighborhood. |
| hb : ∀ y ∈ ball x r, f y ≤ M | source | Local upper bound on every point of the ball. |
| ∀ y ∈ ball x r, f y ≠ ⊤ | source | Local finiteness follows from the finite upper bound. |
| ∃ L : ℝ≥0 | source | Finite Lipschitz constant on the smaller ball. |
| all y,z ∈ ball x (r/4) in LipschitzOnWith | source | Uniform estimate on the fixed smaller ball, as in the source proof. |

The table expands the project-defined predicates used by this target. There is no additional project-defined structure with hidden fields; `StrongDual`, `ContinuousLinearMap`, `ConvexOn`, and normed-space instances are upstream types. In particular `ConvexOn` includes convexity of the domain as well as the Jensen inequality.

## Source against note; note against Lean

Ekeland–Témam Lemma I.2.1 and Corollary I.2.4, including the estimate on p. 13, supply this result. The exact factor 1/4 is a harmless choice of smaller ball, with an independent estimate below. The note and Lean both require properness, convexity, a positive radius, and a real upper bound, and neither adds completeness or l.s.c. The note explicitly promises the radius-r/4 ball; Lean gives that ball, not a neighborhood of an unspecified size.

Independent quantitative check: reflection at x and convexity give m=2f(x)−M≤f(u)≤M on B(x,r). For distinct a,b in B(x,r/4), set d=norm(b−a)<r/2 and c=a+(r/(2d))(b−a). Then c lies in B(x,r), and b is the convex combination of a and c with weight 2d/r. Thus f(b)−f(a)≤[2(M−m)/r]d. Swap a,b for the reverse inequality. L=4(M−f(x))/r is finite and nonnegative, and handles the case a=b separately. This is the source ball estimate in a concrete radius choice, not an unproved new assumption.

## Definition checks

**Body: PASS.** `IsProper f` unfolds to `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`. `conjugate f p` is the complete-lattice supremum of `p x − f x` over all x. Where used, `subdifferential` explicitly requires both finite-value guards and the global affine supporting inequality. These are precisely the source formulas, not surrogate properties.

**Carrier/type: PASS.** Functions take values in EReal, and slopes are continuous real linear functionals; pairing values are finite real numbers. **Independence of representatives: PASS.** These are actual functions and functionals, with no quotient representatives. **Characterization: PASS.** The bodies give the full source definitions. **Arbitrary choice: PASS.** Supremum/infimum in EReal is mathematically specified; noncomputability is not a zero fallback or a selected optimizer. Convexity is `ConvexOn ℝ {x : f x < ⊤} (fun x => (f x).toReal)`: its first conjunct makes the finite domain convex. Properness excludes bottom there, so the second conjunct is exactly Jensen convexity for finite values. Outside the domain the extended-real inequality is automatic; coefficients zero or one cause no change.

## Quantifiers and witness dependence

L may depend on f,x,r,M and the normed structure, but must be independent of the points y,z in B(x,r/4). The theorem does not claim L depends on M and r alone. r and M are universal inputs, and the only returned datum is L.

## Vacuity, junk values, and known traps

f=0, M=0, r=1 on R gives L=0. Negative upper bounds are allowed, e.g. f=−1,M=−1. hr prevents an empty-ball proof; hf prevents bottom values; hb excludes top values on the whole original ball. Hence toReal on the smaller ball is genuine evaluation. The sole displayed division in the conclusion is r/4 with fixed nonzero denominator; the proof sketch divides by r only using hr and by d only in the distinct-point case.

The compact-support/restricted-measure trap, the false identification of the dual of L-infinity with L1, weak compactness from an L1 bound, and missing vector-valued integration hypotheses do not occur here. The dual is the actual continuous real dual, not a representation by integrable functions. No integral, `fderiv`, or arbitrary `Classical.choose` value occurs in the statement or its local definitions.

## Mechanical warnings and scope of verification

`python3 tools/mfg.py coherence` completed with exit code 1: the built book edition is out of date. It printed three unrelated open-task warnings (GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters) and the aggregate notice that 388 upstream declarations have no note. It printed **no warning for this statement**, including no zero-argument Prop warning. Inspection of the actual local definition closure found no fixed proposition smuggled in as a hypothesis. The book failure is not a mathematical failure of this target.

The production and challenge signatures were compared directly, with whitespace normalized, and match. This was a statement/definition audit, not a new compilation or proof certification. No other auditor comparison or seeded-test fixture was read. No audit/approval record was made.
