# Claude audit of Vitali-Convergence-Theorem

## Premises (source first)
Vitali's convergence theorem (Bogachev Thm 4.5.4 / Brezis Ex. 4.14): on a finite measure space, for 1 <= p < infinity and f_n, g in L^p, ||f_n - g||_p -> 0 iff f_n -> g in measure and (f_n) is uniformly integrable (in the L^p sense: uniformly small L^p norms on sets of small measure). p = infinity fails (constants converge in L^infinity but have no small-set control).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| alpha MeasurableSpace, mu with IsFiniteMeasure | source |  |
| p : ENNReal, hp : 1 <= p | source |  |
| hp_top : p != top | source | the theorem fails at infinity, counterexample in the note |
| f : N -> alpha -> R, g : alpha -> R | source |  |
| hf : forall n, MemLp (f n) p mu | source | the f_n are in L^p |
| hg : MemLp g p mu | source | the limit is in L^p; in Brezis it is concluded, here assumed; the equivalence is stated for g in L^p, which is the standard Vitali statement |

## Source against note / Lean
Statement: Tendsto (eLpNorm (f n - g) p mu) atTop (nhds 0) iff TendstoInMeasure mu f atTop g and UnifIntegrable f p mu. UnifIntegrable in Mathlib is: for every eps > 0 there is delta > 0 such that every measurable set s with mu s <= delta has eLpNorm (s.indicator (f i)) p mu <= eps for every i: exactly the small-set formulation. This is Mathlib's tendstoInMeasure_iff_tendsto_Lp_finite and is true. Note that Mathlib's UnifIntegrable carries no global uniform bound; together with convergence in measure on a finite measure space it implies one, so the equivalence remains correct.

## Vacuity / junk
MemLp makes all norms finite and all measure statements about measurable sets; the eLpNorm values are genuine. Satisfiable (f_n = g).

## Weak targets
Full equivalence, both directions.

Verdict: PASS
