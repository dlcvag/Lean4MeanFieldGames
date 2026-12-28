# Fidelity comparison: Optima-Subgradients

Auditor: codex. Date: 2026-11-27.

## Source premises recorded before opening Lean or challenges

Ekeland–Témam III.4, Proposition 4.1 and Remark 4.2 pp. 59–61 (PDF pp. 74–76): for J(u,q)=F(u)+G(q), a primal solution u and dual solution p*, with equal optimal values, satisfy A*p*∈∂F(u) and −p*∈∂G(Au). Conversely these relations certify both optima and equality. With y*=−p* the conditions become −A*y*∈∂F(u), y*∈∂G(Au). Quantify over each candidate u and y*. These are conditional optimality relations, not an assertion that arbitrary convex objectives have zero gap or attain their extrema. Finite objective values are implicit in the exact affine-support characterization and in the stable finite-value setting of Theorem 4.1.

These premises were written before reading the complete note, its Lean statement, or its challenge. Only citation lines from the notes were inspected to locate sources. Local PDFs were inspected directly (the Ekeland–Témam scan visually); no other auditor comparison was read.

Verdict: PASS — The conditional optimality conclusion is the source extremality relation with the correct signs.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| universe u (and v for F) | typing | Universe levels do not impose a mathematical size restriction. |
| E : Type* | standing | Real ambient space in the cited source; normed setting under plan.md section 14. |
| [NormedAddCommGroup E] | standing | Additive group and norm of the ambient real normed space. |
| [NormedSpace ℝ E] | standing | Compatible real scalar multiplication. |
| F : Type* | standing | Second real ambient space. |
| [NormedAddCommGroup F] | standing | Norm and additive structure on the target space. |
| [NormedSpace ℝ F] | standing | Real scalar multiplication on the target space. |
| f : E → EReal | source | First objective in III.4 Remark 4.2. |
| g : F → EReal | source | Second objective. |
| hf : IsProper f | standing | Source proper-function convention: no minus infinity and a nonempty finite domain. |
| hf.1 : ∀ z, f z ≠ ⊥ | standing | First conjunct of the project predicate; every z in the ambient space. |
| hf.2 : ∃ z, f z ≠ ⊤ | standing | Second conjunct; combined with the first, a finite-value witness, not an optimizer. |
| hg : IsProper g | standing | Source proper-function convention: no minus infinity and a nonempty finite domain. |
| hg.1 : ∀ z, g z ≠ ⊥ | standing | First conjunct of the project predicate; every z in the ambient space. |
| hg.2 : ∃ z, g z ≠ ⊤ | standing | Second conjunct; combined with the first, a finite-value witness, not an optimizer. |
| A : E →L[ℝ] F | source | Continuous linear operator. |
| x : E | source | Candidate primal minimizer. |
| q : StrongDual ℝ F | source | Candidate dual maximizer; q=−p* in the book convention. |
| hfx : f x < ⊤ | source | Finite primal point, first component. |
| hgx : g(A x) < ⊤ | source | Finite primal point, second component. |
| hmin : ∀ z, primal(x) ≤ primal(z) | source | x solves the primal problem. |
| hmax : ∀ q′, dual(q′) ≤ dual(q) | source | q solves the dual problem. |
| hstrong : inf primal = sup dual | source | Zero duality gap in Proposition III.4.1. |
| z : E in primal infimum | source | All primal competitors. |
| q′ : StrongDual ℝ F in dual supremum | source | All dual competitors. |
| subdifferential (f at x, slope −q.comp A): value ≠ ⊥ | source | Finite contact value; Ekeland–Témam I.(5.2). |
| subdifferential (f at x, slope −q.comp A): value ≠ ⊤ | source | Finite contact value; not a vacuous support inequality at infinity. |
| subdifferential (f at x, slope −q.comp A): ∀ y, value + p(y−point) ≤ function(y) | source | Global affine supporting inequality, for every y, with the indicated slope. |
| subdifferential (g at A x, slope q): value ≠ ⊥ | source | Finite contact value; Ekeland–Témam I.(5.2). |
| subdifferential (g at A x, slope q): value ≠ ⊤ | source | Finite contact value; not a vacuous support inequality at infinity. |
| subdifferential (g at A x, slope q): ∀ y, value + p(y−point) ≤ function(y) | source | Global affine supporting inequality, for every y, with the indicated slope. |

The table expands the project-defined predicates used by this target. There is no additional project-defined structure with hidden fields; `StrongDual`, `ContinuousLinearMap`, `ConvexOn`, and normed-space instances are upstream types. In particular `ConvexOn` includes convexity of the domain as well as the Jensen inequality.

## Source against note; note against Lean

Ekeland–Témam Proposition III.4.1, specialized by Remark III.4.2 equations (4.22)–(4.25), gives these relations. The note clearly claims only the forward implication for an already optimal pair under equality of values; it does not present this as an existence or strong-duality theorem. Lean carries the two primal finiteness guards and expresses optimality by inequalities against every competitor. Its sign convention is consistent: −A*q supports f and q supports g. No convexity or l.s.c. is needed for the equality argument itself.

Independent check: hmin, hmax, and hstrong identify the attained primal value with the attained dual value. The former is real by properness and the finite guards, so both conjugates at q are finite. The two Fenchel gaps are nonnegative and their sum is zero. Each vanishes, and Fenchel equality gives precisely the two subgradients. This is the same extremality proof as the book and explains why no additional qualification premise belongs in this conditional lemma. The note's reference to FR is contextual; it does not assert zero gap from qualification without the other FR assumptions.

## Definition checks

**Body: PASS.** `IsProper f` unfolds to `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`. `conjugate f p` is the complete-lattice supremum of `p x − f x` over all x. Where used, `subdifferential` explicitly requires both finite-value guards and the global affine supporting inequality. These are precisely the source formulas, not surrogate properties.

**Carrier/type: PASS.** Functions take values in EReal, and slopes are continuous real linear functionals; pairing values are finite real numbers. **Independence of representatives: PASS.** These are actual functions and functionals, with no quotient representatives. **Characterization: PASS.** The bodies give the full source definitions. **Arbitrary choice: PASS.** Supremum/infimum in EReal is mathematically specified; noncomputability is not a zero fallback or a selected optimizer.

## Quantifiers and witness dependence

x and q are universally quantified candidate optimizers. No optimizer is constructed. hmin and hmax range over all competitors separately; hstrong cannot be replaced by optimality alone. There are no constants or witnesses whose dependence could be weakened.

## Vacuity, junk values, and known traps

f=g=0, A=id on R, any x and q=0 give a finite optimal pair with no gap and both subgradients zero. If a candidate q has an infinite conjugate, it has value −infinity; it cannot meet the actual premises because hstrong and the finite primal minimizer force the maximal dual value to be real. Thus hmax is not vacuous in the all-dual-values-minus-infinity case. Properness removes the source/Lean ambiguity in mixed-infinity sums.

The compact-support/restricted-measure trap, the false identification of the dual of L-infinity with L1, weak compactness from an L1 bound, and missing vector-valued integration hypotheses do not occur here. The dual is the actual continuous real dual, not a representation by integrable functions. No integral, `fderiv`, or arbitrary `Classical.choose` value occurs in the statement or its local definitions.

## Mechanical warnings and scope of verification

`python3 tools/mfg.py coherence` completed with exit code 1: the built book edition is out of date. It printed three unrelated open-task warnings (GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters) and the aggregate notice that 388 upstream declarations have no note. It printed **no warning for this statement**, including no zero-argument Prop warning. Inspection of the actual local definition closure found no fixed proposition smuggled in as a hypothesis. The book failure is not a mathematical failure of this target.

The production and challenge signatures were compared directly, with whitespace normalized, and match. This was a statement/definition audit, not a new compilation or proof certification. No other auditor comparison or seeded-test fixture was read. No audit/approval record was made.
