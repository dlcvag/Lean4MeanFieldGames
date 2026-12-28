# Fidelity audit (claude, claude-audit-2): Second-Adjoint-Extends-Operator

## Premises (from the source, before the Lean)

Friedman 1982, Theorem 4.13.3 (printed p. 172, page read as an image; PDF page 90; the front matter lists no sources but the Fidelity section cites it, and the file is in literature/): "Let X and Y be normed linear spaces and let T in B(X,Y). Then the second adjoint T** : X** to Y** is an extension of T. If X is reflexive, then T** = T." Here "extension" is through the natural embeddings: X is identified with its image X^ in X** by x to x^ (x^(x*) = x*(x)), T^ is T on the image, and S extends S_1 when they agree on the domain of S_1 (Section 4.13, Definition 4.13.1 and the discussion before the theorem: for y* in Y*, (T**x^)(y*) = x^(T* y*) = y*(Tx) = (Tx)^(y*)). The adjoint T* : Y* to X* is (T*y*)(x) = y*(Tx) (Definition 4.13.1). Scalars are real or complex.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| scalar field RCLike (R or C) | source | Real or complex normed linear spaces |
| X, Y normed linear spaces | source | Theorem hypothesis (no completeness) |
| T : X to Y continuous linear | source | T in B(X,Y) |
| first conclusion T** o kappa_X = kappa_Y o T | source | "T** is an extension of T" under the natural embeddings |
| surjectivity of kappa_X as hypothesis of the second part | source | X reflexive (the book's definition: the natural embedding is onto) |
| unique preimage x with kappa_X x = Phi and T** Phi = kappa_Y (T x), and range T** = kappa_Y (range T) | source | The reflexive case T** = T, written out as a statement about the embeddings, since in Lean X and X** are distinct types |

## Theorem verdicts

- T.precomp applied to a functional gives f composed with T, so the Lean T.precomp from Y* to X* is the Banach adjoint T*; applying precomp again gives T** from X** to Y**; inclusionInDoubleDual is the canonical embedding. The first conjunct is then the book's extension statement. The second part: when kappa_X is surjective each Phi has a preimage x, unique since kappa_X is injective (isometric), and T** Phi = T** (kappa_X x) = kappa_Y (T x) by the first part; the range equation follows because every element of X** is some kappa_X x. All of this is true and faithful to "T** = T" under the identifications X = X**, Y = Y** (the book's identification is available only when Y is also embedded, which the note does by kappa_Y).
- Constants: none. Junk values: none (no integrals, derivatives or division). Vacuity: holds for every continuous linear T, nothing unsatisfiable. The statement is not a weak target: the book's theorem is stated in this exact form (extension).
- Lean statement equals the challenge in Challenges.AnalysisBase.FunctionalAnalysis.AdjointComplements.

Verdict: PASS
