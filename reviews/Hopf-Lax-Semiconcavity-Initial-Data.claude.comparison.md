# Hopf-Lax-Semiconcavity-Initial-Data: Claude fidelity audit

Verdict: PASS. The Lean is Evans §3.3.3 Lemma 3. If g satisfies g(x + z) − 2g(x) + g(x − z) ≤ C|z|² for all x and z, then the Hopf–Lax u satisfies the same bound for every t > 0. The hypotheses are Evans's standing (11), (12) and (20), made explicit, and the semiconcavity hypothesis (34). Nothing is excess. The constant is the same C, as in the source.

Auditor: Claude (Anthropic seat). Declaration: `PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_initial` (`lean/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.lean:100`). No challenge.

## Premises from the source

Source: Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §3.3.2–3.3.3, printed pp. 120–129 (text extraction).

- Standing from §3.3.2: (11) L convex, (12) L superlinear, (20) g Lipschitz, (21) u given by the Hopf–Lax formula. (19), smoothness, convexity and superlinearity of H, is not used in Lemma 3, whose proof uses only (21) and (34). n ≥ 1.
- Lemma 3 (p. 129): suppose there exists a constant C with (34) g(x + z) − 2g(x) + g(x − z) ≤ C|z|² for all x, z ∈ ℝⁿ. Then u(x + z, t) − 2u(x, t) + u(x − z, t) ≤ C|z|² for all x, z ∈ ℝⁿ and t > 0.
- Quantifiers: ∀ C, (34) → ∀ x z, ∀ t > 0. The constant in the conclusion is the same C.

## Source against note

The note matches the lemma, and it makes the standing hypotheses explicit. Its remark that without them the real `iInf` could be junk is correct, and so is its counterexample (L = ½|q|², g = −|x|²: the infimum is −∞ at t = 1, so the real `iInf` is 0). The proof via ε-approximate minimizers replaces Evans's exact minimizer, which is equivalent.

## Note against Lean

The Lean conclusion is `hopfLax L g (x + z) t − 2 * hopfLax L g x t + hopfLax L g (x − z) t ≤ C * ‖z‖ ^ 2`, under `hL`, `hLs`, `hg`, `hg_sc` and `0 < t`. This is identical to the note.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | ℝⁿ. n = 0 is trivial |
| `L g : EuclideanSpace ℝ (Fin n) → ℝ` | source | Lagrangian and initial datum |
| `K : NNReal` | typing | the Lipschitz constant in (20) |
| `C : ℝ` | source | "a constant C" |
| `hL : ConvexOn ℝ Set.univ L` | standing | (11) |
| `hLs : Superlinear L` | standing | (12) |
| `hg : LipschitzWith K g` | standing | (20) |
| `hg_sc : ∀ x z, g (x + z) − 2 * g x + g (x − z) ≤ C * ‖z‖ ^ 2` | source | (34) |
| `t : ℝ`, `ht : 0 < t` | source | "t > 0" |
| `x z : EuclideanSpace ℝ (Fin n)` | source | "for all x, z" |

Definitions: `hopfLax` is (21) with `iInf`. For t > 0 it is a genuine minimum under the standing hypotheses (`hopfLax_isLeast`). `Superlinear` is (12).

## Constants and witnesses

The constant in the conclusion is exactly C, independent of t, L and g, as in the source.

## Vacuity and junk values

`t⁻¹` is a true reciprocal, and the `iInf` is bounded below under hL, hLs and hg, so it is not junk. The hypotheses are satisfiable (L = |q|², g = 0, C = 0), and with g = −cos on ℝ, C = 1 the conclusion is non-trivial. No `fderiv` or integral appears.
