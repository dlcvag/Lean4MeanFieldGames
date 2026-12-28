# Fidelity comparison: Lebesgue-Points-Lp

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Evans and Gariepy, revised edition, Section 1.7.1, Theorem 1.33 (Lebesgue points for Radon measures) and Definition 1.24, printed p. 54 (PDF p. 70; offset 16 confirmed), with the definition of L^p_loc(R^n, mu) in Section 1.3. Premises: mu Radon on R^n; f in L^p_loc(R^n, mu) for some 1 <= p < infinity (f mu-measurable, [-infinity, infinity]-valued, |f|^p summable on compact sets). Conclusion: for mu-a.e. x, the average over the closed ball B(x, r) of |f - f(x)|^p tends to 0 as r -> 0. Proof: Theorem 1.32 applied to |f - r_i|^p for r_i a countable dense set of reals, and |a - b|^p <= 2^{p-1}(|a - c|^p + |c - b|^p).

## Note Statement versus source

Normalization/dimension traps do not arise. Statement: locally finite Borel mu on R^n, real p with 1 <= p, f : R^n -> R with f in L^p(mu restricted to K) for every compact K, closed balls, conclusion a.e. with the ratio read as 0 when mu(B) = 0 or infinity. This agrees with the book (Radon = locally finite Borel on R^n; p real with p >= 1 is automatically finite, so "1 <= p < infinity" is the same). The division convention affects only a null set (as for [[Lebesgue-Besicovitch-Closed-Balls]]: with mu locally finite mu(B) < infinity; points with a null ball form a null open set), so the printed statement is true.

Real versus extended-valued f: a locally p-summable f is finite a.e.; the conclusion is invariant under null modifications (the average integrand changes only on a null set, f(x) off it), so the real-valued statement is equivalent. Typing, flagged as a judgment in the report. "f in L^p(mu|K) for each compact K" in Lean is `MemLp f (ofReal p) (mu.restrict K)`, which includes a.e. strong measurability on each K; because R^n is a countable union of compacts K_i and mu is sigma-finite on them, this gives global a.e. measurability, equivalent to the book's mu-measurable f (modulo null sets).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : N, EuclideanSpace R (Fin n) | source | R^n. |
| mu with [IsLocallyFiniteMeasure mu] | source | Radon measure on R^n (same class). |
| p : R, hp : 1 <= p | source | Book: 1 <= p < infinity; real p >= 1 is finite. |
| f : EuclideanSpace R (Fin n) -> R | typing | Extended-valued f is finite a.e. (null modification). |
| hf : forall compact K, MemLp f (ofReal p) (mu.restrict K) | source | Book: f in L^p_loc(R^n, mu), i.e. |f|^p summable on compact sets and f measurable. Equivalent. |
| conclusion: a.e. x, Tendsto (fun r => average over closedBall x r of ‖f y - f x‖^p) (nhdsWithin 0 (Ioi 0)) (nhds 0) | source | Book (star). |

## Constants and witnesses

None.

## Traps

- Junk values: the average divides by `mu.real` of the ball (0 where mu(B) = 0, only a null set of x); integrals of ‖f y - f x‖^p over compact balls are of integrable functions, since |f - c|^p <= 2^{p-1}(|f|^p + |c|^p) is integrable on compacts (the Lean proves this: `integrableOn_norm_sub_rpow`). No `eLpNorm` junk, because hf is MemLp, which includes measurability.
- Vacuity: none (any bounded continuous f works).
- Restriction of the class: none beyond the typing identifications above.
- Mathlib restatement: no. The proof (about 90 lines) uses the project theorem for the differentiation theorem, countably many rationals, and an elementary inequality; not a one- or two-lemma restatement.
- Fidelity section: accurate; the claim "equivalent to membership on bounded Borel sets" is correct since closed balls are compact in R^n. Definition 1.24 (Lebesgue point) is indeed not introduced.
- Statement stand-alone: it uses the closed ball and the L^p(mu|K) notation, all defined or standard in the Statement.

Verdict: PASS

Reasons: matching hypotheses and conclusion for Theorem 1.33; the only identifications are standard (Radon = locally finite Borel on R^n; extended-valued summable functions are a.e. finite), and the Statement discloses and the mathematics validates the average convention.
