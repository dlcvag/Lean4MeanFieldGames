# Fidelity audit (claude): Simple-Function-Integrability-Equivalence

## Premises from the source
Friedman, Foundations of Modern Analysis (1982), Chapter 2, section 2.6, Definition 2.6.1 and Theorem 2.6.1 (printed p. 42; I read the scanned page). On a measure space (X, A, mu): an extended real-valued measurable function f is integrable if there is a sequence {f_n} of integrable simple functions with (a) {f_n} Cauchy in the mean (integral of abs(f_n - f_m) -> 0 as n, m -> infinity) and (b) f_n(x) -> f(x) a.e.; Definition (b') replaces (b) by f_n -> f in measure. Theorem 2.6.1: f is integrable according to (a),(b) iff it is integrable according to (a),(b'). Lemma 2.5.2 and Theorems 2.4.3, 2.3.1 give a.e. real-valuedness and a subsequence converging a.e. The source does not mention Bochner integrability (Friedman's integral is defined by this limit).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| (alpha, mu) measure space (MeasurableSpace alpha, arbitrary Measure mu) | source | an arbitrary measure space (X, A, mu), no sigma-finiteness |
| f : alpha -> R real-valued, no measurability assumption | ruled | restricted/generalized case decided by the owner on 22 November 2026 (stepping-stone ruling, plan.md section 7 Review rules): the source allows extended-real measurable f, which is a.e. finite when integrable; Lean's real-valued f is a restriction in the target type that loses nothing for integrable functions, and the dropped measurability hypothesis is implied by each of the three conditions (limits of measurable functions a.e. or in measure), so the Lean statement is stronger; the note's Fidelity section states both differences plainly |
| s : N -> simple functions alpha -> R with each s n integrable | source | integrable simple functions |
| Cauchy in the mean: Tendsto of the integral of abs(s p.1 - s p.2) along atTop on N x N to 0 | source | (a), as n and m both tend to infinity |
| a.e. convergence to f (condition 2) | source | (b) |
| TendstoInMeasure to f (condition 3) | source | (b') |
| condition 1: Integrable f mu (Mathlib) | ruled | the added equivalence with Mathlib's Bochner integrability, a project bridge result (no printed counterpart; Friedman defines the integral by this construction): decided by the owner on 22 November 2026 (stepping stones and project lemmas); the Fidelity section says so, and I give the proof below |

## Proof of the extra equivalence (own)
(1) -> (2): replace f by an AEStronglyMeasurable representative; the Mathlib simple approximations s_n converge pointwise (a.e.) to f and in L^1 (dominated convergence), hence are mean-Cauchy. (2) -> (1): mean-Cauchy simple functions form a Cauchy sequence in L^1, hence converge in L^1 to some g; a subsequence converges a.e. to g, so g = f a.e. and f is integrable. (3) -> (1): the sequence is again Cauchy in L^1 with L^1 limit g; L^1 convergence implies convergence in measure, so g = f a.e. by uniqueness of limits in measure; hence f is integrable. (2) <-> (3): both are equivalent to (1). This agrees with Friedman's Theorem 2.6.1 (which is (2) <-> (3)). The statement is true.

## Note against Lean
integrable_tfae is the TFAE of three explicit conditions exactly as listed in the Statement (the three Lean propositions match the note's three items), and exists_simpleFunc_cauchy_ae_iff_tendstoInMeasure is the direct (2) <-> (3). Integrals of abs(s_n - s_m) are Bochner integrals of integrable functions (each s_n is integrable, so their difference is), so no junk zero from non-integrable integrands. Mean Cauchyness is encoded by Tendsto along atTop on the product, which is the double limit n, m -> infinity.

## Weak target
Not weak: the whole of Theorem 2.6.1 is stated (both directions) and in addition the bridge. Vacuity: satisfiable (f = 0 with s_n = 0).

Verdict: PASS
