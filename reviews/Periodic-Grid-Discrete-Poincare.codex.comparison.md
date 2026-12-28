# Fidelity comparison: Periodic-Grid-Discrete-Poincare

## Premises recorded before reading the statement or Lean

Only source metadata and source-disclaimer lines were inspected at this stage. The note lists `sources: []` and explicitly disclaims a printed source. Thus there are no cited passages or source standing assumptions to reconstruct from `literature/`. The accessible literature inventory was checked; no invented citation is substituted. Section 7 of `plan.md` permits project lemmas with an independent proof sketch. The following is the auditor's mathematical baseline, not an attribution to an external source.

For every integer N>=2 and every real cyclic grid function y with sum_j y_j=0, expect lambda_N (1/N) sum_j y_j² <= (1/N) sum_j [N(y_(j+1)-y_j)]², where lambda_N=4 N² sin²(pi/N). Discrete Fourier modes diagonalize the cyclic Laplacian; the zero mode is excluded and all other eigenvalues are at least lambda_N. The constant depends only on N and is attained by a first nonconstant mode.

Verdict: PASS — with N≥2 and zero sum, the declared forward-difference energy controls the weighted squared norm with exactly 4N²sin²(π/N).

## Source against note; note against Lean

The note is explicitly a source-free project lemma, and the premise-first discrete Fourier argument proves exactly its statement. The solution at `lean/NumericsBase/Schemes/PeriodicGridPoincare.lean:281` and challenge at `Challenges/NumericsBase/Schemes/PeriodicGridPoincare.lean:68` have identical types. They quantify arbitrary real functions on `ZMod N`, assume `2 ≤ N` and vanishing unweighted sum, and give the displayed weighted inequality. Since h>0, vanishing unweighted sum is equivalent to zero discrete mean.

The declaration uses `[NeZero N]` in addition to `2 ≤ N` solely so the finite sums elaborate. It adds no mathematical restriction: hN already implies N≠0. The conclusion is not assumed indirectly. Existing challenge evidence records the target as passed. The omission of N=1 is explained in the note: there is no nonzero spectral mode, and mean zero forces y=0. N=0 has no finite grid. The definition note's separate unqualified eigenvalue claim at N=1 does not affect this theorem, whose domain is explicitly N≥2.

## Binder and hypothesis classification

There is no printed source. Mathematical parameters are classified under the project-lemma/definition ruling in section 7, supported by the checks below. No source premise is invented.

| Binder or hypothesis | Classification |
|---|---|
| `N : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `[NeZero N]`, implied by `hN` and required for finite sums | typing |
| `hN : 2 ≤ N` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `y : ZMod N → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `hy : ∑ i : ZMod N, y i = 0` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `i : ZMod N` bound by the zero-mean sum | typing |
| Definition closure `periodicForwardDiff`: natural parameter N | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicForwardDiff`: grid-function argument | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicForwardDiff`: grid-index argument | typing |
| Definition closure `periodicGridInner`: natural parameter N | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicGridInner`: `[NeZero N]` | typing |
| Definition closure `periodicGridInner`: first grid-function argument | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicGridInner`: second grid-function argument | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicGridInner`: finite summation index | typing |
| Definition closure `periodicGridGap`: natural parameter N | ruled (plan.md, section 7, Restricted statements and project lemmas) |

## Definition closure and independent proof sketch

The full project-defined closure consists of the explicit forward difference, inner product and gap in `lean/NumericsBase/Spec/Schemes/PeriodicGridDifference.lean:34`, `:42`, `:46`. Each body matches the note. Their carriers are real cyclic arrays and real scalars; shifts are intrinsic in `ZMod N`, not chosen representatives. The h-weight makes the inner product positive definite for N≥2. The gap formula is the actual first positive eigenvalue in this regime by the Fourier argument below. None uses `Classical.choose` or a zero fallback in the admitted regime. There is no project structure with unexamined fields.

Let ζ=exp(2πi/N) and ŷₖ=Σⱼyⱼζ^(−jk), for k=0,...,N−1. Orthogonality yields Σₖ|ŷₖ|²=NΣⱼyⱼ². The transform of δyⱼ=yⱼ₊₁−yⱼ is (ζᵏ−1)ŷₖ, so Σⱼ(δyⱼ)²=(1/N)Σₖ4sin²(πk/N)|ŷₖ|². The mean condition is ŷ₀=0. For 1≤k≤N−1, the angle lies between π/N and π−π/N, where sine is at least sin(π/N). It follows that Σ(δy)²≥4sin²(π/N)Σy². Multiplication by N gives the precise weighted statement because

inner(D₊y,D₊y)=NΣ(δy)², and λ₁,N inner(y,y)=4N sin²(π/N)Σy².

There is no loss in passing from complex coefficients back to real functions, since the transform is only a proof device and the squares are real squares. A real first cosine mode is a nonzero equality case for every N≥2 (at N=2 use y=(1,−1)). Thus the constant depends only on N and is optimal; there is no y-dependent constant or hidden witness. The target itself states the inequality at that coefficient, not a separate optimality quantifier.

## Vacuity, junk values, readability, and traps

For N=2 and y=(1,−1), the zero sum holds, λ=16, inner(y,y)=1, and inner(D₊y,D₊y)=16, giving nonzero equality. For every admissible N the zero function is also a witness. The sum is finite and h=1/N is positive; the gap is positive since 0<π/N≤π/2. There is no derivative or integral fallback. All conditions are elementary finite-dimensional real mathematics. The theorem gives the full named inequality, rather than only a nonnegative bound or an assumed spectral estimate. The compact-support, L∞-duality, vector-target and weak-L¹-compactness traps do not arise.

Coherence warned that this theorem is proved while task `SCHEMES-PERIODIC-GRID-SBP-POINCARE` remains claimed. That is bookkeeping, not a missing hypothesis; no task record was changed.

## Mechanical evidence and scope

`mfg.py coherence` was run without `--write`. It reported no argument-free `Prop` warning for these statements. It failed because `docs/ledger.csv` is out of date; that is a generated-record discrepancy, not a counterexample to the mathematics, and was left untouched. Its two note-specific task warnings are addressed below where applicable. The global summary also reports 378 upstream declarations without notes; that is documentation coverage, not an extra hypothesis. The inspected statement closure has no project-defined structure, bundled assumptions, or fixed proposition assumed as a theorem. Upstream typeclass instances supply the usual real analysis or finite sums, not an additional mathematical premise.

This is a fidelity review, not a new kernel replay. Existing current export/check records were read, and the solution and challenge signatures were inspected directly. No other auditor's comparison or seeded-test answer was read. Only the seven requested comparisons were written. The final form is checked with `mfg.py audit-form`.
