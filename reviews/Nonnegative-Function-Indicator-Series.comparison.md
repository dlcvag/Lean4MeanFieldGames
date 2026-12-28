# Fidelity comparison: Nonnegative-Function-Indicator-Series

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Evans and Gariepy, revised edition, Section 1.1.3 (Lusin's and Egoroff's Theorems chapter header on the page), Theorem 1.12 (Decomposition of nonnegative measurable functions), printed p. 19 (PDF p. 35; offset 16 confirmed). Premises: mu an outer measure on a set X (the book's "measure"), f : X -> [0, infinity] mu-measurable. Conclusion: there exist mu-measurable sets A_k, k = 1, 2, ..., not necessarily disjoint, such that f = sum_{k >= 1} (1/k) chi_{A_k} (pointwise, everywhere, in [0, infinity]). Book's proof: A_1 = {f >= 1}, A_k = {f >= 1/k + sum_{j<k} (1/j) chi_{A_j}}; if f(x) = infinity then x is in every A_k, otherwise the remainder is <= 1/n for infinitely many n.

## Note Statement versus source

The Statement: (X, Sigma) a measurable space, f : X -> [0, infinity] measurable; there exist measurable sets A_k, k in N (indexed from 0), such that for every x, f(x) = sum_{k >= 0} (k + 1)^{-1} 1_{A_k}(x) in [0, infinity]. It matches the book's with the index shift (A_k here is the book's A_{k+1}, weight 1/(k+1)). Self-contained, all symbols defined.

Setting: the book works with the sigma-algebra M_mu of mu-measurable sets (Caratheodory) on X; with X equipped with that sigma-algebra, a mu-measurable function is exactly a measurable function in the Lean sense, and the "mu-measurable sets A_k" are measurable. So the Lean statement for an arbitrary measurable space contains the book's as the case Sigma = M_mu; it is more general (ruled, plan.md section 14). The converse direction (the Lean's theorem for an arbitrary Sigma from the book's) also holds via mu = any outer measure with Sigma measurable, but is not needed.

Error in the note's Fidelity section (not in the Statement): it says that the book's statement is recovered "though not for functions that are merely mu-almost-everywhere equal to a Borel measurable function without completing the sigma-algebra". This is misleading: mu-null sets belong to M_mu, so a function a.e. equal to a Borel-measurable function IS M_mu-measurable and is covered. There is no gap.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| X : Type, [MeasurableSpace X] | ruled | Book: set with an outer measure, sigma-algebra M_mu; plan.md section 14 (general measures). |
| f : X -> ENNReal | source | Book: f : X -> [0, infinity]. |
| hf : Measurable f | source | Book: f mu-measurable (= measurable w.r.t. M_mu). |
| conclusion: exists A : N -> Set X, (forall k, MeasurableSet (A k)) and forall x, f x = tsum_k indicator (A k) (fun _ => ((k : ENNReal) + 1)^{-1}) x | source | Book's conclusion with index shift; equality at every point of X, as in the book. The sets A_k are existential. |

## Constants and witnesses

The weights 1/(k+1) are fixed; the sets depend on f. Same as the book (weights 1/k, sets A_k depend on f).

## My own proof sketch

Define s_0 = 0 and A_k = {x : (k+1)^{-1} + s_k(x) <= f(x)}, s_{k+1} = s_k + (k+1)^{-1} chi_{A_k}. Induction: each s_k is measurable and s_k <= f, so each A_k is measurable. Let s = sup s_k <= f. If f(x) = infinity: (k+1)^{-1} + s_k(x) <= infinity always, so x is in every A_k and the series is the harmonic series = infinity = f(x). If f(x) < infinity and s(x) < f(x): for large k, (k+1)^{-1} <= f(x) - s(x) <= f(x) - s_k(x), so x is in A_k for all large k, and the tail of the harmonic series diverges, contradicting s(x) <= f(x) < infinity. So s = f. True.

## Traps

- Junk values: tsum over ENNReal has no junk (sums of nonnegative extended reals always converge in [0, infinity]); `(k : ENNReal) + 1` inverse is a genuine positive real.
- Vacuity: none. Not trivially true: it states a nontrivial decomposition even for non-simple f.
- Truncated subtraction: none appear in the statement (the proof avoids subtraction by comparing sums).
- Not a Mathlib restatement (greedy construction, ~100 lines).
- Restriction of class: none.

Verdict: PASS

Reasons: the Lean is Theorem 1.12 for every measurable space (which includes the book's mu-measurable case), with index shift 1/(k+1); the Statement matches the Lean binder by binder, and I proved it. The Fidelity paragraph's remark about a.e.-equal functions is wrong and should be removed.
