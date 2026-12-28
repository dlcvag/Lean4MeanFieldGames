# Fidelity comparison: Projection-Convex-Nonexpansive

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Proposition 5.3, printed p. 134 (PDF p. 149; I also read the end of the proof of Theorem 5.2 on printed pp. 133-134). Standing assumption of Chapter 5: `H` is a real Hilbert space. Theorem 5.2 defines, for a nonempty closed convex `K`, the projection `P_K f` as the unique `u in K` with `|f-u| = min_{v in K}|f-v| = dist(f,K)`, characterized by `u in K` and `(f-u, v-u) <= 0` for all `v in K`. Proposition 5.3: for `K` nonempty closed convex, `|P_K f1 - P_K f2| <= |f1 - f2|` for all `f1, f2 in H`. The proof tests (f1-u1, .) at `v = u2` and (f2-u2, .) at `v = u1`, adds, obtaining `|u1-u2|^2 <= (f1-f2, u1-u2)`, then Cauchy-Schwarz.

## Statement versus source

The note's Statement is Proposition 5.3 with `P_K f_i` replaced by "any `u_i in K` attaining the infimum". Since the minimizer is unique (Theorem 5.2) this is the same statement. The Statement is true as mathematics: the infimum is a genuine infimum of a nonempty set of nonnegative reals, attained by hypothesis. It is self-contained (all symbols defined).

## Binder table (`projection_convex_nonexpansive`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `H`, `[NormedAddCommGroup H] [InnerProductSpace ℝ H]` | source | real Hilbert space, Chapter 5 standing assumption |
| `[CompleteSpace H]` | source | Hilbert = complete |
| `K : Set H` | source | the set `K` |
| `_hKne : K.Nonempty` | source | printed "nonempty" (redundant given `hu₁`, harmless) |
| `_hKc : IsClosed K` | source | printed "closed" (not used by the proof; the statement is true without it, but the source prints it, so it is not `excess`) |
| `hK : Convex ℝ K` | source | printed "convex" |
| `f₁ f₂ : H` | source | the two points |
| `u₁ u₂ : H` | source | stand for `P_K f₁`, `P_K f₂` |
| `hu₁ : u₁ ∈ K`, `hu₂ : u₂ ∈ K` | source | `P_K f ∈ K` |
| `hmin₁ : ‖f₁ - u₁‖ = ⨅ w : K, ‖f₁ - w‖` | source | the defining property of `P_K f₁` (Theorem 5.2, (2)) |
| `hmin₂ : ‖f₂ - u₂‖ = ⨅ w : K, ‖f₂ - w‖` | source | same for `f₂` |

Conclusion `‖u₁ - u₂‖ ≤ ‖f₁ - f₂‖`: matches exactly, constant 1, no witnesses.

## Traps

- Junk values: `⨅ w : K, ‖f - w‖` is a real `iInf`; the family is nonempty (`K` nonempty, and `hu_i` witnesses) and bounded below by 0, so no `sInf` junk value. Not a trap here.
- Vacuity: hypotheses are satisfiable (Theorem 5.2 gives minimizers for every `f`); conclusion not trivial.
- Restriction/extra hypotheses: none. The unique-minimizer formulation instead of a map `P_K` is a faithful reformulation (uniqueness is Theorem 5.2).
- Definitions: `Convex ℝ`, `IsClosed`, norm: all Mathlib, used with standard meaning.
- Mathlib restatement: proof is about 20 lines using `norm_eq_iInf_iff_real_inner_le_zero` (Mathlib) twice plus an algebraic identity and Cauchy-Schwarz. It is not one or two lemmas, so no `restates_mathlib` needed (a mild note: the key characterization is Mathlib's, but the nonexpansive step is original).

Verdict: PASS

Reasons: every binder is printed in the source or is the standard reformulation of `P_K`; conclusion identical; no junk-value dependence; Statement is true and stand-alone.
