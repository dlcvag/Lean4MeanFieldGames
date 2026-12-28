# Claude audit of Hilbert-Schmidt-Expansion

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Audited on `main` at 46e0035d.

## Premises (source first)

Friedman (1982), *Foundations of Modern Analysis*, §6.9, printed pp. 237-239, read in `literature/books/foundations/Friedman1982.pdf` (two printed pages per PDF page; PDF 122-123).

- Setting (pp. 237-238): Ω a bounded open set in R^n, Lebesgue measure; K measurable on Ω × Ω with ∫∫ |K|^2 < ∞; (Af)(x) = ∫ K(x, y) f(y) dy on L^2(Ω) (complex); A compact; K symmetric, K(x, y) = conj K(y, x), so A self-adjoint; and (6.9.2) sup_{x ∈ Ω} ∫ |K(x, y)|^2 dy < ∞, a supremum over every x.
- The eigenfunctions φ_m with non-zero eigenvalues λ_m are arranged with |λ_m| ≥ |λ_{m+1}|; finitely or infinitely many.
- Theorem 6.9.1: if f = Ag with g ∈ L^2(Ω), then Σ c_m φ_m, c_m = (f, φ_m), converges uniformly and absolutely to f(x).
- Read at every x, the conclusion is false under these hypotheses (counterexample in the note: K = 1 exactly when one of x, y is 1/2; I checked it: K satisfies the hypotheses with C = 1, A = 0, but ∫ K(1/2, y) dy = 1). Row 1 of `paper_registry/misprints/Friedman1982.md` records it; the meaningful reading is convergence uniformly and absolutely, with sum equal to f = Ag almost everywhere.
- No constants or witnesses beyond the eigen-system, which depends only on K.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `X`, `MeasurableSpace X`, `μ`, `SigmaFinite μ` | ruled (plan.md section 14: a σ-finite measure space in place of a bounded open Ω ⊂ R^n with Lebesgue measure; own proof sketch below) |
| `𝕜`, `RCLike 𝕜` | ruled (plan.md section 14: real or complex scalars, the book's being complex; own proof sketch below) |
| `K : X × X → 𝕜` | source |
| `hK : MemLp K 2 (μ.prod μ)` | source (K measurable, ∫∫ K^2 finite) |
| `hK_symm`: K = conj ∘ K ∘ swap almost everywhere | source (symmetry; required only almost everywhere, weaker than the book's) |
| `hK_sec : ∀ x, MemLp (K (x, ·)) 2 μ` | source (consequence of the book's measurable K and (6.9.2); needed in Lean because `hK` gives only almost-everywhere measurability) |
| `hK_bdd : ∃ C, ∀ x, ∫ ‖K (x, y)‖^2 ≤ C` | source ((6.9.2), supremum over every x) |
| conclusion: S = Iio N or univ; λ_m ≠ 0 real; the moduli of λ_m antitone; φ_m in L^2 orthonormal; A φ_m = λ_m φ_m | source (the eigen-system of p. 238) |
| conclusion: for every x, y ↦ K(x, y) φ_m(y) integrable and ∫ K(x, y) φ_m(y) = λ_m φ_m(x) | source (choice of representatives, which the book uses implicitly in "Σ c_m φ_m(x)") |
| conclusion: for f = Ag and c_m = ⟪φ_m, f⟫: absolute convergence at each x, uniform convergence of the sum of the moduli of c_m φ_m(x) and of Σ c_m φ_m(x) | source (Theorem 6.9.1; uniform over finite subsets, which is stronger than over initial segments) |
| conclusion: Σ c_m [φ_m] = f in L^2, K(x, ·) g integrable for every x, sum = f and = ∫ K(x, y) g(y) almost everywhere | source (Theorem 6.9.1 under the recorded misprint reading) |

## Proof sketch for the generalizations (section 14)

Nothing uses the geometry of Ω. On a σ-finite (X, μ) with K ∈ L^2(μ × μ), A is Hilbert-Schmidt, hence compact, and self-adjoint by a.e. Hermitian symmetry and Fubini. The spectral theorem for compact self-adjoint operators (over R or C) gives an orthonormal family e_m of eigenvectors with non-zero real eigenvalues, |λ_m| non-increasing, whose closed span is (ker A)^⊥. Set φ_m(x) = λ_m^{-1} ∫ K(x, y) e_m(y) dμ(y), defined for every x by Cauchy-Schwarz since K(x, ·) ∈ L^2; φ_m = e_m a.e. because A e_m = λ_m e_m. Bessel for K(x, ·) against the e_m gives Σ |λ_m φ_m(x)|^2 ≤ ∫ |K(x, y)|^2 dμ(y) ≤ C. With c_m = ⟪φ_m, Ag⟫ = λ_m ⟪e_m, g⟫, Cauchy-Schwarz bounds every tail Σ_{m ∉ s} |c_m φ_m(x)| by √C (Σ_{m ∉ s} |⟪e_m, g⟫|^2)^{1/2}, uniformly in x, so the series converges absolutely and uniformly. Its L^2 sum is the projection of Ag on (ker A)^⊥, which is Ag; a uniform limit agrees a.e. with the L^2 limit; and Ag(x) = ∫ K(x, y) g(y) a.e. by the definition of A. Real scalars change nothing. So the general statement is true. The use: eigenfunction expansions on tori and other measure spaces in the library, as the note's "Why it matters" says.

## Definitions

`hilbertSchmidtOperator μ μ K hK` (`Spec/FunctionalAnalysis/HilbertSchmidtKernel.lean`) sends f to the L^2 class of x ↦ ∫ K(x, y) f(y) dμ(y): the book's (6.9.1). Its carrier is `Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ`, independent of the representative of f. The inner product ⟪φ_m, f⟫ is conjugate-linear in φ_m, which is Friedman's (f, φ_m).

## Source against note, note against Lean

The note states the theorem with the misprint reading, says what the book prints and why it is false at every point, and points to the continuous variant for the every-point conclusion. The Lean matches the Statement item by item. Observation, not a fidelity defect: the front matter has `sources: []` because Friedman's key is only in `bibliography/proposed.bib`; the source is named in the Fidelity section and is in `literature/`.

## Vacuity, junk values, traps

Satisfiable: K = 0, or K(x, y) = 1 on a probability space. Every Bochner integral in the conclusion comes with an `Integrable` clause, and `hK_bdd`'s integral is genuine because `hK_sec` makes ‖K(x, ·)‖^2 integrable. `∑'` is applied to summable families. No zero-argument `Prop` in the closure. Not a weak target: it is the theorem, with the a.e. reading forced by the misprint.

Verdict: PASS
