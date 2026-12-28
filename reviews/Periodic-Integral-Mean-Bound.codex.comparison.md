# Fidelity comparison: Periodic-Integral-Mean-Bound

## Source reconstruction (written before opening the note or Lean)

Source: literature/books/Tran2021/chapter-convextorus.tex:1308–1333, Lemma 6.24. For every continuous nonnegative real-valued function f on the unit circle (equivalently, a continuous 1-periodic lift on R) and every L>0, the absolute discrepancy between the integral from 0 to L and L times the integral from 0 to 1 is at most the integral from 0 to 1. The bound is exactly the mean, with no unspecified constant. Nonnegativity is essential. The source proof decomposes L into its integer and fractional parts.

## Binders and hypotheses

Rows apply to each named target in which the binder occurs. Nested rows expand the predicates rather than adding assumptions.

| Binder or hypothesis | Classification |
|---|---|
| `f : ℝ → ℝ` (both targets) | source |
| `T : ℝ` (general-period target) | ruled (plan.md section 14, The setting; proof sketch below) |
| `hT : 0 < T` | ruled (plan.md section 14, The setting; proof sketch below) |
| `hf_cont : Continuous f` | source |
| `hf_per : Function.Periodic f T` (general-period target) | ruled (plan.md section 14, The setting; proof sketch below) |
| `hf_per : Function.Periodic f 1` (unit-period target) | standing |
| `hf_nonneg : ∀ x, 0 ≤ f x` | source |
| `x : ℝ` in nonnegativity and periodicity | source |
| `L : ℝ` | source |
| `hL : 0 < L` | source |
| Integration variable `y : ℝ` | typing |

## Source against note; note against Lean

Verdict: PASS

The unit-period result is exactly Lemma 6.24, including the nonnegative codomain, continuity, L>0, the absolute value, and the coefficient one on the right. The note explicitly labels the arbitrary-period version as an extension. It follows by rescaling the source and serves the same periodic averaging use, so section 14 applies.

`lean/AnalysisBase/FunctionalAnalysis/PeriodicIntegralBound.lean:36` and `:109` match `Challenges/AnalysisBase/FunctionalAnalysis/PeriodicIntegralBound.lean:28` and `:40`: in particular the second coefficient is L/T, not L, and the right side is the integral over a whole period, not the average divided by T. There are no extra bundled hypotheses. The note's proof idea has a minor prose typo, “L=N+s”: with N=floor(L/T) it should read L=NT+s. Its immediately following formulas, both Statement formulas, and Lean all use the correct NT. This is not a source misprint or a false target.

## Independent argument and dependence

Let A=∫₀ᵀf≥0, N=floor(L/T), and s=L−NT∈[0,T). Periodicity and finite-interval integrability give ∫₀ᴸf=NA+∫₀ˢf. Thus the discrepancy is B−(s/T)A with 0≤B≤A and 0≤(s/T)A≤A. Its absolute value is at most A. Equivalently, substitute y=Tt into the source's unit-period result and multiply by T>0. This proves the extension without a new assumption. There is no existential constant; the numerical factor one is independent of f, T and L. N and s are proof auxiliaries determined by L/T.

## Definitions, vacuity, junk values and readability

Body/carrier checks: PASS. `Function.Periodic` says f(x+T)=f(x); real interval integrals have the correct orientation for the positive endpoints in the statement. Representative independence and characterization: PASS. Actual continuous functions represent continuous torus functions, and their Lebesgue interval integrals equal the ordinary integrals used by the book. Choice check: PASS. No arbitrary chosen object enters the result.

Continuity on compact intervals supplies integrability for every integral displayed; no nonintegrable integral is used as zero. T>0 excludes division by zero. L>0 is the source's duration range; L=0 would give the immediate zero discrepancy and does not conceal a missing analytic endpoint. Witness f=1 works for every positive period. A nonconstant witness is 1+cos(2πy/T). Nonnegativity matters: for T=1, f=cos(2πy), L=1/4 the mean is zero but the discrepancy is 1/(2π)>0. This countercheck rules out a signed-function misreading. The target is the complete quantitative estimate and is readable without Lean conventions.


## Mechanical checks and scope

The citation key `tranHamiltonJacobiEquationsTheory2021` resolves in `bibliography/mfgv10_nn.bib:16365`. The source LaTeX files used above match their SHA-256 entries in `paper_registry/inventory/Tran2021-sources.sha256`; locators refer to the author’s source, as specified in `paper_registry/Tran2021.toml`.

The existing export was checked current against this tree. Its challenge checks record PASS for every target of this note; no new compilation or kernel replay was run for this audit. `mfg.py coherence` reported no statement-specific warnings and the same `disguised_theorems` check on these declarations' exported closures returned none. The command did report an out-of-date `docs/ledger.csv` and the project-wide count of 459 upstream declarations lacking notes. Those are bookkeeping findings, not extra premises or a mathematical refutation; no ledger was changed.

The compact-support/density, scalar-dual identification, and weak compactness of L¹ traps do not occur in these targets. Every differentiation or Rademacher argument used here takes place in finite-dimensional real Euclidean spaces; the bounded-continuous-function spaces, where used, have their standard complete uniform norm. There is no unsupported Banach-valued differentiation claim. Source files were read independently, and no other system's comparison of this note was consulted. This comparison changes no statement or audit record. The completed file is checked with `mfg.py audit-form`.
