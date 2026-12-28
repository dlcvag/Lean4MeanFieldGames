# Fidelity comparison: Jacobian-Adjoint-Surjective-Case

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Evans and Gariepy, revised edition, Section 3.2.1: Definition 3.3, Theorem 3.4, Theorem 3.5(ii) (printed pp. 109-110: for n >= m there exist symmetric S : R^m -> R^m and orthogonal O : R^m -> R^n with L = S O*; proved by applying (i) to L*), Definition 3.4(ii) ([[L]] = |det S|) and Theorem 3.6(ii), printed p. 111 (PDF p. 127; offset 16 confirmed): for n >= m, [[L]]^2 = det(L L*). The book's proof: "similar" to (i): L = S O*, L* = O S, so L L* = S O* O S = S^2.

How [[L]] is defined in the source: via the decomposition L = S O*, existence by Theorem 3.5(ii); by Theorem 3.6 it is independent of (O, S). So Theorem 3.6(ii) says: for every decomposition (O, S) of this shape, |det S|^2 = det(L L*).

## Note Statement versus source

The Statement: E, F finite-dimensional real inner product spaces, L : E -> F, O : F -> E, S : F -> F linear, O* O = id_F, S symmetric, L = S o O*; then |det S|^2 = det(L o L*), where L o L* is an endomorphism of F. The Lean does not define the Jacobian (no square root, no polar decomposition; the identity is stated in squared form as the book prints it), and does not assert existence of the decomposition. The two cases agree on the common ground n = m (both give |det S|^2 = det(L* L) = det(L L*) since then det L* = det L). Degenerate case: if L is not surjective, S is singular and both sides are 0; true, no junk.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, F finite-dimensional real inner product spaces | ruled | Book: R^n, R^m. plan.md section 14; sketch below. |
| L : E ->l[R] F | source | Book: L : R^n -> R^m. |
| O : F ->l[R] E | source | Book: orthogonal O : R^m -> R^n. |
| S : F ->l[R] F | source | Book: symmetric S : R^m -> R^m. |
| hO : adjoint O o O = id (on F) | source | Equivalent to "O orthogonal" ((Ox).(Oy) = x.y); forces dim F <= dim E (Theorem 3.4(vi)). |
| hS : S.IsSymmetric | source | Book. |
| hL : L = S o adjoint O | source | Book: L = S O*. |
| conclusion abs (det S)^2 = det(L o adjoint L) | source | Book: [[L]]^2 = det(L L*). |

## Constants and witnesses

None.

## My own proof sketch (general E, F)

L* = (S O*)* = O S* = O S, so L L* = S O* O S = S S, and det is multiplicative: det(L L*) = (det S)^2 = |det S|^2. Equivalently apply the (i) case to L*. True for abstract finite-dimensional inner product spaces.

## Traps

- Junk values: genuine determinants of endomorphisms of a finite-dimensional space; no division, integral or choice.
- Vacuity: satisfiable (O = id_F with E = F, S symmetric).
- Restriction of class: none beyond the (disclosed) absence of the existence theorem 3.5, which is not part of 3.6.
- Mathlib restatement: no single lemma. The Lean proof applies the injective-case theorem to L* (project lemma [[Jacobian-Adjoint-Injective-Case]]) with `adjoint_comp`, `adjoint_adjoint`; not a restatement of Mathlib.
- Fidelity section: accurate (Theorem 3.6(ii), Definition 3.4, Theorem 3.5 pages correct).

Verdict: PASS

Reasons: exact content of Theorem 3.6(ii) for every factorization L = S O*, in a more general (permitted) setting; hypotheses and conclusion match binder by binder, and I verified the identity directly.
