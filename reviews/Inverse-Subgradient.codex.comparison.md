# Fidelity comparison: Inverse-Subgradient

Auditor: codex. Date: 2026-11-27.

## Source premises recorded before opening Lean or challenges

Ekeland–Témam I.5, Corollary 5.2 p. 22 (PDF p. 37): for every extended-real F, u*∈∂F(u) implies u∈∂F*(u*); if F belongs to Gamma(V), the two conditions are equivalent. For proper F, Gamma means l.s.c. convex functions (I.3–4); V,V* are paired real locally convex spaces, with the canonical pairing. In a normed space the symbol u on the dual side denotes evaluation J(u):l↦l(u). No surjectivity onto the bidual or reflexivity is assumed. Both u and u* are universally quantified; no existential witness is involved.

These premises were written before reading the complete note, its Lean statement, or its challenge. Only citation lines from the notes were inspected to locate sources. Local PDFs were inspected directly (the Ekeland–Témam scan visually); no other auditor comparison was read.

Verdict: PASS — The equivalence uses the canonical bidual image and needs no reflexivity.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| universe u | typing | Universe levels do not impose a mathematical size restriction. |
| E : Type* | standing | Real ambient space in the cited source; normed setting under plan.md section 14. |
| [NormedAddCommGroup E] | standing | Additive group and norm of the ambient real normed space. |
| [NormedSpace ℝ E] | standing | Compatible real scalar multiplication. |
| f : E → EReal | source | Function in Gamma0. |
| hf : IsProper f | standing | Source proper-function convention: no minus infinity and a nonempty finite domain. |
| hf.1 : ∀ z, f z ≠ ⊥ | standing | First conjunct of the project predicate; every z in the ambient space. |
| hf.2 : ∃ z, f z ≠ ⊤ | standing | Second conjunct; combined with the first, a finite-value witness, not an optimizer. |
| hc : ConvexOn on finite domain | source | Convexity in Gamma0. |
| hl : LowerSemicontinuous f | source | Lower semicontinuity in Gamma0. |
| x : E | source | Every primal point. |
| p : StrongDual ℝ E | source | Every continuous functional. |
| Jx : evaluation at x in the conclusion | typing | Canonical embedding implements the source pairing; not an extra free variable. |
| z : E in conjugate supremum | source | All primal points. |
| subdifferential (f at x): value ≠ ⊥ | source | Finite contact value; Ekeland–Témam I.(5.2). |
| subdifferential (f at x): value ≠ ⊤ | source | Finite contact value; not a vacuous support inequality at infinity. |
| subdifferential (f at x): ∀ y, value + p(y−point) ≤ function(y) | source | Global affine supporting inequality, for every y, with the indicated slope. |
| subdifferential (conjugate f at p, slope Jx): value ≠ ⊥ | source | Finite contact value; Ekeland–Témam I.(5.2). |
| subdifferential (conjugate f at p, slope Jx): value ≠ ⊤ | source | Finite contact value; not a vacuous support inequality at infinity. |
| subdifferential (conjugate f at p, slope Jx): ∀ y, value + p(y−point) ≤ function(y) | source | Global affine supporting inequality, for every y, with the indicated slope. |

The table expands the project-defined predicates used by this target. There is no additional project-defined structure with hidden fields; `StrongDual`, `ContinuousLinearMap`, `ConvexOn`, and normed-space instances are upstream types. In particular `ConvexOn` includes convexity of the domain as well as the Jensen inequality.

## Source against note; note against Lean

Ekeland–Témam Corollary I.5.2, equation (5.8), gives the equivalence for l.s.c. convex functions; the note clearly uses Gamma0 and the canonical image Jx. Lean's `NormedSpace.inclusionInDoubleDual ℝ E x` is evaluation p↦p(x), not an arbitrary bidual element or an inverse of a surjective embedding. The use of the normed dual topology on the right does not change whether this particular Jx is a subgradient: evaluation is continuous for it and the support inequality quantifies over the same dual vectors. There is no finite-dimensional or reflexive restriction.

Independent check: Fenchel equality rewrites the left as f(x)+f*(p)=p(x), and the right as f*(p)+f**(Jx)=Jx(p). Fenchel–Moreau identifies f**(Jx)=f(x). Proper l.s.c. convex f has a proper conjugate by an affine minorant, so both applications have the necessary finite-domain guards.

## Definition checks

**Body: PASS.** `IsProper f` unfolds to `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`. `conjugate f p` is the complete-lattice supremum of `p x − f x` over all x. Where used, `subdifferential` explicitly requires both finite-value guards and the global affine supporting inequality. These are precisely the source formulas, not surrogate properties.

**Carrier/type: PASS.** Functions take values in EReal, and slopes are continuous real linear functionals; pairing values are finite real numbers. **Independence of representatives: PASS.** These are actual functions and functionals, with no quotient representatives. **Characterization: PASS.** The bodies give the full source definitions. **Arbitrary choice: PASS.** Supremum/infimum in EReal is mathematically specified; noncomputability is not a zero fallback or a selected optimizer. Convexity is `ConvexOn ℝ {x : f x < ⊤} (fun x => (f x).toReal)`: its first conjunct makes the finite domain convex. Properness excludes bottom there, so the second conjunct is exactly Jensen convexity for finite values. Outside the domain the extended-real inequality is automatic; coefficients zero or one cause no change. The canonical map is evaluation, hence independent of bases or representatives. No equality of E with its whole bidual is asserted.

## Quantifiers and witness dependence

x and p are independently universal. No witness, selected subgradient, constant, or surjective bidual identification is required. On the right the support inequality is tested at every q in E*.

## Vacuity, junk values, and known traps

For f=0 on R, f* is the indicator of {0}. At p=0 every Jx supports f*, and 0 supports f at every x. At nonzero p both sides fail. Indicators of closed convex sets also test points outside dom f; the finite-value guards remain essential. All toReal conversions in the convexity hypothesis are on the finite domain.

The compact-support/restricted-measure trap, the false identification of the dual of L-infinity with L1, weak compactness from an L1 bound, and missing vector-valued integration hypotheses do not occur here. The dual is the actual continuous real dual, not a representation by integrable functions. No integral, `fderiv`, or arbitrary `Classical.choose` value occurs in the statement or its local definitions.

## Mechanical warnings and scope of verification

`python3 tools/mfg.py coherence` completed with exit code 1: the built book edition is out of date. It printed three unrelated open-task warnings (GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters) and the aggregate notice that 388 upstream declarations have no note. It printed **no warning for this statement**, including no zero-argument Prop warning. Inspection of the actual local definition closure found no fixed proposition smuggled in as a hypothesis. The book failure is not a mathematical failure of this target.

The production and challenge signatures were compared directly, with whitespace normalized, and match. This was a statement/definition audit, not a new compilation or proof certification. No other auditor comparison or seeded-test fixture was read. No audit/approval record was made.
