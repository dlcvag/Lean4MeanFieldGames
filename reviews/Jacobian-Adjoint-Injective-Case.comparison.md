# Fidelity comparison: Jacobian-Adjoint-Injective-Case

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Evans and Gariepy, revised edition, Section 3.2: Definition 3.3 (orthogonal map: (Ox).(Oy) = x.y; symmetric map; adjoint), Theorem 3.4 (linear algebra facts, (vi): an orthogonal O : R^n -> R^m has n <= m and O* O = I), Theorem 3.5 (polar decomposition, printed pp. 109-110: for n <= m there exist symmetric S : R^n -> R^n and orthogonal O : R^n -> R^m with L = O S), Definition 3.4 (printed p. 111, note the book numbers the Jacobian definition 3.4 on the page after Theorem 3.5; [[L]] = |det S|) and Theorem 3.6(i), printed p. 111 (PDF p. 127; offset 16 confirmed): for n <= m, [[L]]^2 = det(L* L). The book's proof: L = O S, L* = S O*, so L* L = S O* O S = S^2 and det(L* L) = (det S)^2.

How [[L]] is defined in the source: through a polar decomposition L = O S whose existence is Theorem 3.5; the remark after Definition 3.4 says Theorem 3.6 shows it does not depend on the choice of (O, S). So the content of Theorem 3.6 is: for every polar decomposition (O, S) of L, |det S|^2 = det(L* L).

## Note Statement versus source

The Statement is the identity |det S|^2 = det(L* o L) for any real linear L, O : E -> F and S : E -> E with O* o O = id, S symmetric and L = O o S. How the Lean defines the Jacobian: it does not define [[L]] at all (the note says so), and it does not assert the existence of the decomposition (Theorem 3.5). The quantity compared is det of L* o L, an endomorphism of E (not a square root), so the identity is the squared form exactly as the book prints it. This is the exact content of Theorem 3.6(i) under "for every choice of (O, S)", which is also the independence-of-choice remark. The two forms L* L and L L* are the two cases (n <= m and n >= m) of the book; the other case is a separate note. Degenerate case: if L is not injective, then S is singular and both sides are 0; the statement remains true, with no junk-value dependence (the determinant of a linear endomorphism of a finite-dimensional space is a genuine determinant).

The Statement is stand-alone: adjoint, symmetric, determinant are standard and stated by formula for symmetry; the adjoint is "the Hilbert-space adjoint" without its defining identity (minor).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, F finite-dimensional real inner product spaces | ruled | Book: R^n, R^m. plan.md section 14 (inner product space where its geometry is used; finite dimension needed for det and adjoint). Proof sketch below. |
| L O : E ->l[R] F | source | Book: L and orthogonal O : R^n -> R^m. |
| S : E ->l[R] E | source | Book: symmetric S : R^n -> R^n. |
| hO : adjoint O o O = id | source | Equivalent to the book's "O orthogonal" ((Ox).(Oy) = x.y for all x, y), by polarization/definition of adjoint. Also forces dim E <= dim F, as in Theorem 3.4(vi). |
| hS : S.IsSymmetric | source | Book: S symmetric. |
| hL : L = O o S | source | Book: polar decomposition L = O S. |
| conclusion abs (det S)^2 = det(adjoint L o L) | source | Book: [[L]]^2 = det(L* L) with [[L]] = abs (det S). |

## Constants and witnesses

None; an identity between two real numbers.

## My own proof sketch (general E, F)

S* = S, L* = (O S)* = S* O* = S O*. Then L* L = S O* O S = S S (using O* O = id). det is multiplicative on endomorphisms (`LinearMap.det_comp`), so det(L* L) = det(S)^2 = |det S|^2. Nothing about R^n versus an abstract finite-dimensional inner product space enters; the statement is true.

## Traps

- Junk values: `LinearMap.det` is the genuine determinant for finite-dimensional spaces (junk only for infinite-dimensional, excluded by FiniteDimensional). No division, integral or choice.
- Vacuity: hypotheses are satisfiable (O = id, S any symmetric, L = S on E = F); O* O = id is not contradictory (isometric embeddings).
- Restriction/extension of class: more general spaces only; the book's polar decomposition existence is not part of Theorem 3.6 and is not claimed. The quantifier structure "for every (O, S)" reproduces the independence remark.
- Mathlib restatement: no single Mathlib lemma; the proof is an elementary computation with `adjoint_comp`, `IsSymmetric.adjoint_eq`, `LinearMap.det_comp` (6 lines). Not a one-lemma restatement, so no `restates_mathlib`.
- Fidelity section: accurate (Definition 3.4 and Theorem 3.5, 3.6 pages are right). The Lean file's module docstring calls the polar decomposition "Theorem 3.3"; the book's number is 3.5 (a documentation error in the Lean docstring, not in the note).

Verdict: PASS

Reasons: this is the book's Theorem 3.6(i) in the form its proof uses, valid for every polar-type factorization; the generalization to abstract finite-dimensional inner product spaces is permitted and I proved it. The Statement does not define [[L]] and does not claim existence of the factorization, which the note states plainly.
