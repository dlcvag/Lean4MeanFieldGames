# Fidelity comparison: Lipschitz-Extension-Into-Euclidean-Space

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Evans and Gariepy, revised edition, Section 3.1.1, Definition 3.1/3.2 (Lipschitz continuity and Lip(f), the least Lipschitz constant, printed p. 102 top) and Theorem 3.1 (Extension of Lipschitz mappings), printed p. 102 (PDF p. 118; offset 16 confirmed in Chapter 3). Premises: A a subset of R^n, f : A -> R^m Lipschitz continuous (some constant). Conclusion: there is a Lipschitz f-bar : R^n -> R^m with f-bar = f on A and Lip(f-bar) <= sqrt(m) Lip(f). The book's proof: McShane's formula inf_a [f(a) + Lip(f)|x - a|] in each coordinate, then |f-bar(x) - f-bar(y)|^2 = sum of the coordinate differences squared <= m Lip(f)^2 |x - y|^2. Norms are Euclidean.

## Note Statement versus source

The Statement: (alpha, d) pseudometric space, m natural, R^m Euclidean, A subset of alpha, K >= 0 real, f : alpha -> R^m with ||f x - f y|| <= K d(x, y) for x, y in A; then there is g : alpha -> R^m equal to f on A and sqrt(m) K-Lipschitz on all of alpha.

Equivalence with the book's form: the book fixes the least constant Lip(f); the Lean quantifies over every Lipschitz constant K of f on A. Taking K = Lip(f) gives the book's conclusion; conversely if the book's theorem holds, any K >= Lip(f) gives Lip(f-bar) <= sqrt(m) Lip(f) <= sqrt(m) K. So the two forms are equivalent. For A empty or with one point both are fine (Lip = 0 by convention of the supremum; g = 0 works for A empty).

Generalization of the domain from R^n to a pseudometric space: more general, allowed by plan.md section 14 ("a normed/metric space where the source has Euclidean when the argument does not use more"). My proof sketch of truth: for each coordinate i, f_i = (f)_i satisfies |f_i(x) - f_i(y)| <= ||f(x) - f(y)|| <= K d(x, y) on A. McShane: g_i(x) = inf_{a in A} (f_i(a) + K d(x, a)) (for A nonempty; take g_i = 0 if A is empty) is K-Lipschitz on alpha and equals f_i on A. Then ||g(x) - g(y)||^2 = sum_i |g_i(x) - g_i(y)|^2 <= m K^2 d(x, y)^2. The pseudometric (d may vanish) is harmless since McShane only uses the triangle inequality and symmetry. True.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| alpha, [PseudoMetricSpace alpha] | ruled | Book: R^n. plan.md section 14; sketch above. |
| m : N | source | Target dimension (m = 0 trivial, sqrt 0 K = 0). |
| f : alpha -> EuclideanSpace R (Fin m) | typing | Book: f : A -> R^m; a total function restricted to A by the Lipschitz hypothesis; only f on A matters (EqOn on A). |
| A : Set alpha | source | Book: A subset of R^n. |
| K : R>=0 | source | A Lipschitz constant; equivalent to Lip(f) as shown above. |
| hf : LipschitzOnWith K f A | source | Book: f Lipschitz on A. |
| conclusion: exists g, LipschitzWith (sqrt m * K) g and EqOn g f A | source | Book (i) and (ii). The constant sqrt m * K depends only on m and K, as in the book. |

## Constants and witnesses

The Lipschitz constant of the extension is sqrt(m) K, explicit, matching sqrt(m) Lip(f) of the book. The witness g is existential (not unique), as in the book.

## Traps

- Junk values: `NNReal.sqrt m` is the genuine sqrt of a natural number; no division or integrals. `LipschitzOnWith` with K in NNReal has no junk. The book's Lip(f) as a supremum is avoided.
- Vacuity: satisfiable; for A empty the conclusion holds with g = 0 (not vacuous in a harmful way: it is the true statement).
- Restriction of class: none (more general domain; all constants K covered).
- Mathlib restatement: not a one-lemma restatement. The proof uses `LipschitzOnWith.extend_real` coordinatewise and a computation of the Euclidean distance (about 35 lines). Mathlib has the sup-norm version (constant K, via `LipschitzOnWith.extend_pi`) but not the Euclidean sqrt(m) K version I could see; no `restates_mathlib` needed.
- Fidelity section: accurate, including the mention of the unnoted corollary `exists_lipschitzWith_extension_euclideanSpace`.

Verdict: PASS

Reasons: the Lean states Theorem 3.1 for every Lipschitz constant, equivalent to the book's least-constant form, on a more general domain that I proved true; hypotheses and constant sqrt(m) K match binder by binder.
