# Fidelity comparison: Hilbert-Schmidt-Abstract-Compact

Auditor: codex (OpenAI), 2026-11-24. No other comparison or audit fixture was read.

## Source premises recorded before inspecting the statement and Lean

Citation metadata calls this a companion without a separately checked source.
The cited related material was nevertheless checked first:
`literature/books/foundations/Brezis2011.pdf`, printed p. 169 (PDF page 184),
Comment 2 on Chapter 6, visually verified. It explicitly assumes a separable
Hilbert space H and a bounded linear endomorphism T. A Hilbert basis (e_n) with
sum_n ||T e_n||² finite makes T Hilbert–Schmidt, and every such T is compact.
The real scalar convention is consistent with Chapter 4 and the surrounding
chapter. Compactness means the image of the unit ball has compact closure
(Chapter 6.1, p. 155). The basis, operator, and Hilbert space are arbitrary
within these assumptions. The sum is a convergent nonnegative series, not a
totalized value. There is no conclusion asserting a chosen eigenbasis,
eigenvalues, or a numerical rate of approximation. A generalization beyond
separable H must receive its own proof sketch under plan.md section 14.

## Binder and hypothesis inventory

Read after the source reconstruction:
`lean/AnalysisBase/FunctionalAnalysis/SpectralCompact.lean:381` and
`Challenges/AnalysisBase/FunctionalAnalysis/SpectralCompact.lean:45`.
They have identical target signatures. No project-defined structure or
bundle is used; `HilbertBasis` and `ContinuousLinearMap` are upstream objects.

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| Universe levels | typing | Type bookkeeping only. |
| `H : Type*` | source | The Hilbert space on which T acts. |
| `ι : Type*` with no countability constraint | ruled | plan.md section 14 permits useful Hilbert-space generality; the arbitrary-index proof is given below. |
| `[NormedAddCommGroup H]` | standing | Normed additive structure underlying the Hilbert space. |
| `[InnerProductSpace ℝ H]` | source | Real Hilbert geometry; the source's real convention. |
| `[CompleteSpace H]` | source | Completeness in the Hilbert-space assumption. |
| `T : H →L[ℝ] H` | source | Arbitrary bounded linear endomorphism, including linearity and continuity. |
| `b : HilbertBasis ι ℝ H` | source | Orthonormal family with dense closed span, equivalently a full Hilbert basis. |
| `h_sum : Summable (fun i => ‖T (b i)‖ ^ 2)` | source | Finiteness of the actual nonnegative sum. |
| `i : ι` in the summand | typing | Index of the specified family. |

## Source against note; note against Lean

The source states compactness of Hilbert–Schmidt operators explicitly in
Comment 2, immediately before Theorem 6.12. The note's Fidelity paragraph is
overly cautious in calling it a companion without a separately checked
statement; it nevertheless identifies precisely this argument and identifies
the change from a countable basis to an arbitrary index set. The source is
now checked here. The result can be audited as a generalization of a printed
result under section 14; it need not rely on the separate exception for
unprinted project lemmas.

The Statement makes the real scalar field, full basis, bounded linear T and
genuine summability explicit. Its neighborhood formulation of compactness is
equivalent to relatively compact unit-ball image by rescaling in a normed
space. The Lean uses `Summable`, not merely an inequality involving a
totalized `tsum`. The conclusion is actual `IsCompactOperator T`. There is no
assumption that H or the basis is finite dimensional or separable, and no
assumption of the desired compactness.

## Independent proof of the allowed generalization

For a finite set F of indices define
T_F x = sum_{i in F} <b_i,x> T b_i. Each T_F has finite-dimensional range,
so is compact. The Hilbert-basis expansion and continuity of T give its
pointwise limit T. For any finite tail, Cauchy–Schwarz and Bessel give

|| (T-T_F)x || <= ||x|| (sum_{i notin F} ||T b_i||²)^(1/2).

Pass through finite partial sums to obtain this bound for the whole tail.
Genuine summability forces the tail to tend to zero as F increases, hence
T_F tends to T in operator norm. Compact operators are closed in this norm
because the range Hilbert space is complete. This argument uses nets of
finite sets, so no separability is hidden. Equivalently the nonzero family
has countable support. This is useful for the following kernel-compactness
theorem on arbitrary sigma-finite spaces whose L² need not be separable.

No constant is asserted in the conclusion. In the proof, F may depend on
T, b and the requested error, and the tail estimate is uniform in x on the
unit ball. No basis-dependent coefficient is promoted to a universal bound.

## Definitions, vacuity, and traps

No definition is the audit target. The `HilbertBasis` body means a full
orthonormal expansion, not just an orthonormal family, and its type is H over
ℝ; the compactness predicate has its standard operator meaning. There are
no quotient representatives or arbitrary chosen functions to validate.

T=0 satisfies the hypotheses on every Hilbert space with every Hilbert basis,
including the empty basis of {0}. A nonzero example is a rank-one projection
onto a basis vector. In ℓ², diagonal T e_n=(n+1)^(-1)e_n is a non-finite-rank
example. The identity on infinite-dimensional ℓ² has divergent squared
image norms and is excluded by `Summable`, even though Lean's bare `tsum`
of a divergent family would otherwise be zero. Thus the intended key junk
value cannot make the premise true. There are no integrals, derivatives or
division operations in the statement.

Completeness and inner-product geometry supply the target-space hypotheses;
no L∞ duality, L¹ weak-compactness shortcut, or relative-measure compact
support convention is used. The theorem is a substantive compactness
criterion with a stated application, rather than a lemma assuming the hard
conclusion. The source's separability assumption is removed by the explicit
valid proof above, not silently inserted into an upstream instance.

## Mechanical warnings and verification limits

`python3 tools/mfg.py coherence` (without `--write`) produced no warning or
problem for this target and no nullary-Prop warning. It exited 1 only for
out-of-date built book and status editions; three unrelated GPSM15/16
open-task warnings and an aggregate of 388 upstream declarations without
notes were also printed. No build or audit-recording command was run.

Verdict: PASS
The statement is the printed Hilbert–Schmidt compactness criterion in the
section-14-permitted nonseparable setting, with an independent proof of that
generality. The note, challenge and Lean agree and there is no excess premise.

