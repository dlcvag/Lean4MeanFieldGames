# Fidelity comparison: Lp-Limit-Dominated-AE-Subsequence

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis (2011), Theorem 4.9, printed p. 94 (PDF 109; proof continues on printed p. 95, PDF 110). I read both. Standing: $L^p$ for $1 \le p \le \infty$ on a ($\sigma$-finite) measure space; real-valued. Theorem 4.9: $(f_n)$ a sequence in $L^p$, $f \in L^p$, $\|f_n - f\|_p \to 0$. Then there are a subsequence $(f_{n_k})$ and $h \in L^p$ with (a) $f_{n_k}(x) \to f(x)$ a.e.; (b) $|f_{n_k}(x)| \le h(x)$ for all $k$, a.e. The proof: "obvious when $p = \infty$"; for $1 \le p < \infty$ it reuses the proof of Theorem 4.8 (a subsequence with $\|f_{k+1} - f_k\|_p \le 2^{-k}$, $g = \sum |f_{k+1} - f_k|$, $|f - f_k| \le g$, so $|f_k| \le |f| + g$).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `α`, `MeasurableSpace α`, `μ` | ruled | Book: $\sigma$-finite. Any measure is more general (plan.md line 995 (section 14)). Sketch: the proof only uses completeness of $L^p$ and monotone convergence, valid on any measure space; for $p = \infty$ take $h = \vert f_0\vert  + c$ with $c = \sup_k \Vert f_{\varphi(k)} - f_0\Vert _\infty$ (a constant is in $L^\infty$). |
| `p : ℝ≥0∞`, `hp : 1 ≤ p` | source | $1 \le p \le \infty$, includes the endpoint $\infty$ that the book includes. |
| `f : ℕ → α → ℝ`, `f₀ : α → ℝ` | typing | Representatives. |
| `hf : ∀ n, MemLp (f n) p μ` | source | $f_n \in L^p$. |
| `hf₀ : MemLp f₀ p μ` | source | $f \in L^p$. |
| `hlim : eLpNorm (f n - f₀) p μ → 0` | source | $\Vert f_n - f\Vert _p \to 0$ (finite quantities). |
| conclusion `∃ φ h, StrictMono φ` | source | the subsequence. |
| conclusion `MemLp h p μ` | source | $h \in L^p$. |
| conclusion a.e. convergence of `f (φ k)` to `f₀` | source | (a). |
| conclusion `∀ k, ∀ᵐ x, \vert f (φ k) x\vert  ≤ h x` | source | (b), null set may depend on $k$ (the book's "for all $k$, a.e." quantifier order). |

Witnesses: $\varphi$ and $h$ depend on the sequence, as in the book.

## Traps

- Junk values: `hf`, `hf₀`, `hlim` make all `eLpNorm`s finite and genuine. For $p = \infty$ `eLpNorm` is the essential supremum. No `∫`, no `tsum` in the statement (the proof uses `Lp.hasSum_coeFn_tsum` internally; the statement is unaffected).
- Vacuity: constant sequences satisfy the hypotheses; not vacuous. The conclusion is not trivial (a dominating $h \in L^p$ is required).
- Class restriction: none; all $p \in [1, \infty]$ covered, as in the book.
- Statement stands alone: yes.
- Mathlib restatement: no single Mathlib theorem. Mathlib has the a.e. subsequence part (`MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae` after `tendstoInMeasure_of_tendsto_eLpNorm`) but not the $L^p$ domination; the project proves it directly. Not `restates_mathlib`.
- Fidelity section: accurate (Theorem 4.9, printed p. 94). It says the result duplicates `Dominated-Subsequence` (`exists_subseq_ae_tendsto_dominated`), which is a project-hygiene matter, not a fidelity one.

Verdict: PASS

Matches Theorem 4.9 for all $1 \le p \le \infty$, with only the permitted generalization of the measure space.
