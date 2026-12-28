# Closable-Operator-Sequential-Criterion: Claude audit

Verdict: FAIL. The mathematics is right, and the Lean says what the note's Statement says. It fails on one point of the stepping-stone ruling (plan.md section 7, "Restricted statements and project lemmas", decided 22 November 2026). Friedman's Definition 4.7.2 and Theorem 4.7.1 are stated over the scalar field F, which is R or C (standing convention of Section 4.1, printed p. 123). The note and the Lean cover real scalars only. The Statement says "real normed spaces", but the Fidelity section never says that Friedman's result covers complex scalars too and that this note proves less. It presents the real case as Friedman's theorem ("This is Friedman ... Definition 4.7.2 and Theorem 4.7.1"). Counterexample to coverage: a closable operator between complex normed spaces is not an instance of either Lean statement, because `E →ₗ.[ℝ] F` with `[NormedSpace ℝ E]` only covers the underlying real operator. That case is mathematically equivalent here, but the note neither proves nor claims it. To fix it, either restate over `[RCLike 𝕜]`, as the sibling notes in this chapter do, or add a Fidelity sentence saying that Friedman works over R or C and the note covers R only.

## Premises from the source (read before the Lean)

Source: Friedman, *Foundations of Modern Analysis* (Dover 1982), `literature/books/foundations/Friedman1982.pdf` (scanned, two printed pages per PDF page; printed pp. 144–147 are PDF pp. 76–77).

- Standing convention, Section 4.1, printed p. 123: "F denote[s] either R or C". All linear vector spaces in Chapter 4 are over F.
- Definition 4.7.1, p. 145: T a linear operator from a linear vector space X into Y with domain D_T. S is an extension of T if D_S ⊇ D_T and Sx = Tx on D_T.
- Definition 4.7.2, p. 145: X and Y are normed linear spaces, and T is linear with domain D_T. If there is an operator S that (i) is closed and linear, (ii) extends T, and (iii) is extended by every S' satisfying (i) and (ii), then S is the closure of T, written T̄.
- Theorem 4.7.1, p. 145: T is linear from a linear subspace D_T of a Banach space X into a Banach space Y. T has a closure if and only if x_n ∈ D_T, x_n → 0 and Tx_n → y imply y = 0. This is quantified over all sequences in D_T and all y in Y.
- The proof (pp. 145–146) uses only sequences and the norm. Completeness of X and Y is never used.

## Note against source

- Part (1) of the Statement: "T is closable (the closure of G(T) is the graph of an operator) iff there is a closed linear extension contained in every closed linear extension". The right-hand side is exactly Friedman's "T has a closure" (Definition 4.7.2). The left-hand side is Mathlib's `LinearPMap.IsClosable`. So part (1) is the bridge that makes Mathlib's notion Friedman's.
- Part (2) is Theorem 4.7.1 with "has a closure" replaced by "closable", which part (1) justifies.
- Completeness is dropped. This is a sound generalization (sketch below).
- Scalars are restricted from F ∈ {R, C} to R. This restriction is named in the Statement but not in Fidelity. That is the failure.
- The note has no `sources` key, because Friedman is only in `bibliography/proposed.bib`. I could check the citation against the PDF in `literature/`, and the page and numbers are correct.

## Note against Lean

`isClosable_iff_exists_least_closed_extension (T : E →ₗ.[ℝ] F) : T.IsClosable ↔ ∃ S, S.IsClosed ∧ T ≤ S ∧ ∀ S', S'.IsClosed → T ≤ S' → S ≤ S'`.

- `LinearPMap.IsClosable T` means there is a T' with `T.graph.topologicalClosure = T'.graph`, which is the note's "the closure of G(T) is a graph".
- `S.IsClosed` means the graph is closed in E × F, which is Friedman's "closed operator".
- `T ≤ S` means the domain is contained and S agrees with T on it, which is Friedman's "extension".
- The quantifiers match Definition 4.7.2 (i)–(iii) exactly.
- The second declaration, `isClosable_iff_tendsto_eq_zero`, quantifies over `u : ℕ → T.domain` and `y : F`, with `u n → 0` in E and `T (u n) → y`, and concludes `y = 0`. This matches Theorem 4.7.1 and part (2). Typing `u` through `T.domain` avoids evaluating T outside its domain.
- The challenge `Challenges.AnalysisBase.FunctionalAnalysis.UnboundedAdjoint` states both theorems with the same signatures, character for character.

## Binders and hypotheses

| Binder or hypothesis | Classification | Where / reason |
|---|---|---|
| `E`, `F` types | typing | Carriers of the spaces |
| `[NormedAddCommGroup E]`, `[NormedAddCommGroup F]` | source | Friedman Def. 4.7.2: X and Y normed |
| `[NormedSpace ℝ E]`, `[NormedSpace ℝ F]` (real scalars) | ruled | plan.md section 14, "Real scalars come first", and the stepping-stone ruling decided 22 November 2026. The ruling needs Fidelity to disclose the restriction from F ∈ {R, C}, and it doesn't, so the audit fails |
| No `CompleteSpace E`, `CompleteSpace F` (Theorem 4.7.1 has Banach) | ruled | Generalization allowed by plan.md section 14 (functional analysis in normed spaces as the argument requires). Sketch below |
| `T : E →ₗ.[ℝ] F` | source | Linear operator with domain D_T, a linear subspace |
| `S`, `S'` (existential and universal) | source | Def. 4.7.2 (i)–(iii) |
| `u : ℕ → T.domain`, `y : F` (second declaration) | source | Thm 4.7.1: sequences in D_T, limit y |

Proof sketch for dropping completeness. Closable means (0, y) ∈ closure(G(T)) implies y = 0, since the closure of a graph is a subspace and it is a graph iff it meets {0} × F only at 0. In the metrizable space E × F, (0, y) lies in the closure iff some sequence (u_n, Tu_n) with u_n ∈ D_T converges to (0, y). This gives part (2) with no completeness. For part (1): if T is closable, then T̄ (whose graph is the closure of G(T)) is closed, extends T, and is extended by every closed extension, because a closed extension's graph is closed and contains G(T). Conversely, a closed extension S has closed graph ⊇ closure(G(T)), so the closure is contained in a graph and is therefore a graph.

## Vacuity, junk values, readability

- No hypotheses beyond types, so vacuity cannot arise. Every bounded everywhere-defined operator is a witness.
- No `fderiv`, integral, division or `Classical.choose` appears in the statement.
- Readable: each binder is standard language.

## Constants and witnesses

The existential S may depend only on T, and it is T̄, as in Friedman. There are no constants.
