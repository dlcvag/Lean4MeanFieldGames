# Fidelity comparison: Separable-Dual-Implies-Separable

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source: Brezis (2011), Theorem 3.26, printed p. 73 (PDF p. 88). Setting: `E` is a Banach space with separable dual `E'`. Conclusion: `E` is separable. Proof: take `(f_n)` dense in `E'`, pick `x_n` of norm 1 with `<f_n, x_n> >= |f_n|/2`, let `L` be the real span of `(x_n)`; if `f ∈ E'` vanishes on `L`, then `|f_N|/2 <= <f_N - f, x_N> <= |f_N - f|`, so `f` is small, hence `f = 0`; by Hahn-Banach (Cor. 1.8) `L` is dense; the rational span is a countable dense set. Completeness is never used.

## Statement versus source

The Statement drops completeness: "real normed vector space". My own proof sketch of this more general statement: the argument above uses only Hahn-Banach (for the existence of a nonzero functional vanishing on a non-dense closed subspace), the norm formula for `|f_n|`, and countability of the rational span; none needs completeness. (Alternatively apply the Banach case to the completion `Ê`, whose dual is isometric to `E'`, to get `Ê` separable, hence its subset `E` separable by Prop. 3.25.) So the general statement is true. It is true as mathematics and stands alone ("separable" standard).

## Binder table (`separableSpace_of_strongDual_separableSpace`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E] [NormedSpace ℝ E]` | ruled | normed instead of Banach: allowed generalization (plan.md section 14), with the proof sketch above |
| `[SeparableSpace (StrongDual ℝ E)]` | source | "`E'` separable" in the dual norm topology |

Conclusion: `SeparableSpace E`, norm topology. Matches.

## Traps

- Junk values, vacuity: none. Topology: `StrongDual ℝ E` carries the operator norm, as in the book (not weak-star, where separability would be different).
- Restriction: none; Lean is more general.
- Mathlib restatement: no Mathlib theorem found (grep for `SeparableSpace (StrongDual ...)` in Mathlib and TauCeti returns nothing). The project proves it in `ReflexiveGeneral.lean` (`separableSpace_of_separableSpace_strongDual`, following the book's proof); the challenge's solution is a one-line alias for that lemma, which is project code, not Mathlib. No `restates_mathlib`.

Verdict: PASS

Reasons: same conclusion; hypothesis weakened from Banach to normed in an allowed and verified way.
