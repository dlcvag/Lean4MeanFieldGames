# Fidelity comparison: Riesz-Thorin-Interpolation

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis (2011), Theorem 4.32 (Schur, M. Riesz, Thorin), printed p. 117 (PDF 132, read as an image). Setting: a measure space $\Omega$ with $|\Omega| < \infty$; real-valued $L^p$ spaces. Hypotheses: $T : L^1(\Omega) \to L^1(\Omega)$ is a bounded linear operator with norm $M_1$; in addition $T : L^\infty(\Omega) \to L^\infty(\Omega)$ is a bounded linear operator (the same $T$, restricted to $L^\infty \subset L^1$) with norm $M_\infty$. Conclusion: for every $1 < p < \infty$, $T$ is a bounded operator from $L^p$ into $L^p$ and $M_p \le M_1^{1/p} M_\infty^{1/p'}$ (constant $1$; $p'$ the conjugate exponent). The theorem is stated for real scalars; the constant $1$ in the real case is correct (complexification of a real operator keeps its norm on $L^1$ and on $L^\infty$, since the exponents on both sides agree, by Marcinkiewicz–Zygmund; then the complex Riesz–Thorin theorem restricts to real functions).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `α`, `MeasurableSpace α`, `μ`, `[IsFiniteMeasure μ]` | source | $\vert \Omega\vert  < \infty$. |
| `p q : ℝ≥0∞`, `[ENNReal.HolderConjugate p q]` | source | $q = p'$ (typing for the conjugate exponent in the bound). |
| `[Fact (1 ≤ p)]` | typing | Instance needed for `Lp` structure on `Lp ℝ p μ`; implied by `hp`. |
| `hp : 1 < p` | source | $1 < p$. |
| `hp_top : p ≠ ∞` | source | $p < \infty$. |
| `T₁ : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ` | source | $T : L^1 \to L^1$ bounded linear. |
| `T_top : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ` | source | $T : L^\infty \to L^\infty$ bounded linear. |
| `hT : ∀ f, MemLp f 1 μ → MemLp f ∞ μ → T₁ f =ᵐ T_top f` | source | The book's $T$ is one operator acting on $L^1 \supset L^\infty$ (finite measure); the Lean has two operators and requires them to agree on $L^\infty$. This is equivalent: from the book's $T$ put $T_1 = T$, $T_\infty = T\vert _{L^\infty}$; conversely $T_\infty$ is determined by $T_1$ on $L^\infty$. Not a restriction. |
| conclusion `∃ Tₚ : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` | source | $T$ bounded from $L^p$ to $L^p$. |
| conclusion `∀ f, MemLp f 1 μ → MemLp f p μ → Tₚ f =ᵐ T₁ f` | source | $T_p$ is $T$ on $L^p \subset L^1$. |
| conclusion `‖Tₚ‖ ≤ ‖T₁‖ ^ (1/p.toReal) * ‖T_top‖ ^ (1/q.toReal)` | source | $M_p \le M_1^{1/p} M_\infty^{1/p'}$. Real powers of nonnegative reals with positive exponents $1/p, 1/q \in (0,1)$, so no `0 ^ 0` or junk. |

Constants: none beyond the displayed bound; sharp constant $1$ as in the book.

## Traps

- Junk values: `rpow` exponents are strictly positive ($1 < p < \infty$, so $1 < q < \infty$); `Lp` elements are classes, so a.e. equalities are the right notion. Operator norm of a continuous linear map is the genuine operator norm.
- Vacuity: the hypotheses (finite measure, two compatible bounded operators, e.g. $T_1 = \mathrm{id}$) are satisfiable; the conclusion is not trivial (existence plus norm bound). The note's Statement states the agreement hypothesis on functions belonging to both spaces, matching `hT`.
- Class restriction: none. The Lean is for real scalars, the book's scalar field; finite measure, the book's hypothesis; $1 < p < \infty$, the book's range. The two endpoints $p = 1, \infty$ are the hypotheses.
- Statement stands alone: yes; defines both operators, the agreement, and the bound; operator norms and $L^p$ spaces are standard.
- Mathlib restatement: no (Mathlib has Hadamard's three-lines theorem for the complex case but no Riesz–Thorin theorem; the project builds it).
- Fidelity section: accurate (Theorem 4.32, printed p. 117). One looseness: "exact match" glosses over the book having a single operator $T$ where the Lean has two compatible operators; shown equivalent above.

Verdict: PASS

Theorem 4.32 for real scalars on a finite measure space, with the book's sharp constant $1$, correctly formalized.
