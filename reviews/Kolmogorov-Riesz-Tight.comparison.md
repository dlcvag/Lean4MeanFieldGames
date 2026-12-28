# Fidelity comparison: Kolmogorov-Riesz-Tight

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Corollary 4.27, printed p. 113 (PDF 128), with the preceding Theorem 4.26 on printed p. 111 (PDF 126). I read both pages. Setting: real-valued functions on $\mathbb{R}^N$ with Lebesgue measure. Hypotheses of Corollary 4.27: $F$ is a bounded subset of $L^p(\mathbb{R}^N)$, $1 \le p < \infty$; (22) $\|\tau_h f - f\|_p \to 0$ as $|h| \to 0$ uniformly in $f \in F$ (for every $\varepsilon$ there is $\delta$ with $\|\tau_h f - f\|_p < \varepsilon$ for all $f \in F$, $|h| < \delta$); (27) for every $\varepsilon > 0$ there is a bounded measurable $\omega \subset \mathbb{R}^N$ with $\|f\|_{L^p(\mathbb{R}^N \setminus \omega)} < \varepsilon$ for all $f \in F$. Conclusion: $F$ has compact closure in $L^p(\mathbb{R}^N)$ (norm topology). No other hypothesis. $F$ is a set; the Lean indexes it by a family, which has the same range.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | typing | Dimension $N$. $d = 0$ is a one-point space where the statement is trivially true; it only enlarges the source's class. |
| `p : ℝ≥0∞`, `[Fact (1 ≤ p)]` | source | $p \ge 1$. |
| `hp_top : p ≠ ⊤` | source | $p < \infty$. |
| `ι`, `f : ι → ℝᵈ → ℝ` | typing | A family of real functions standing for the set $F$ (equivalent: $F$ = range). |
| `hf : ∀ i, MemLp (f i) p volume` | source | $F \subset L^p(\mathbb{R}^N)$. |
| `h_bdd : IsBounded (range (toLp (f i)))` | source | $F$ bounded in $L^p$ (the bornology of the normed space `Lp`). |
| `h_trans`: `ε`, `0 < ε` | source | the $\varepsilon$ of (22). |
| `h_trans`: `δ`, `0 < δ` | source | the $\delta$ of (22). |
| `h_trans`: `h`, `‖h‖ < δ`, `i` | source | all $h$ with $\vert h\vert  < \delta$ (Euclidean norm), all members of $F$. |
| `h_trans`: `eLpNorm (x ↦ f i (x+h) - f i x) p volume < ofReal ε` | source | $\Vert \tau_h f - f\Vert _p < \varepsilon$; the function is in $L^p$, so no junk value. |
| `h_tight`: `ε`, `0 < ε` | source | the $\varepsilon$ of (27). |
| `h_tight`: `Ω`, `IsBounded Ω`, `MeasurableSet Ω` | source | bounded measurable set. |
| `h_tight`: `eLpNorm (f i) p (volume.restrict Ωᶜ) < ofReal ε` | source | $\Vert f\Vert _{L^p(\mathbb{R}^N \setminus \Omega)} < \varepsilon$ for all $i$. |
| conclusion `IsCompact (closure (range (toLp (f i))))` | source | compact closure in `Lp ℝ p volume`, norm topology, as in the book. |

Constants and witnesses: none in the conclusion; the existence quantifiers sit in the hypotheses ($\delta(\varepsilon)$, $\Omega(\varepsilon)$), as in the book.

## Traps

- Junk values: `eLpNorm` of $f_i(\cdot + h) - f_i$ and of $f_i$ on the restricted measure are finite and genuine because $f_i \in L^p$; nothing degenerate. The `closure` is taken in `Lp ℝ p volume`, a normed space, so it is the norm closure, as in the book.
- Vacuity: hypotheses are satisfiable (a single function, or any finite family, satisfies all three). Not trivially true.
- Class restriction: none. Real values as in the book; `volume` on `EuclideanSpace ℝ (Fin d)` is Lebesgue measure.
- Extra hypotheses: none. Statement stands alone; the symbols $\|\cdot\|_{L^p(\mathbb{R}^d \setminus \Omega)}$ and "closure ... compact" are standard and the three conditions are spelled out.
- Mathlib restatement: no. The proof uses the project's `totallyBounded_iff_kolmogorov_riesz` and a short geometric step (a bounded set lies in a closed ball); Mathlib has no Kolmogorov–Riesz theorem. No `restates_mathlib`.
- Fidelity section: accurate (Corollary 4.27, pp. 113 to 114). Minor: it says "exact match" with $d \in \mathbb{N}$, whereas the book has $N \ge 1$; harmless as noted above.

Verdict: PASS

The Lean statement says what Corollary 4.27 says, binder by binder, on the book's own setting.
