# Misprints in Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*

The rules are in section 10 of `plan.md`, "Misprints".

**Record:** `paper_registry/Brezis2011.toml`. **Source version:** `literature/books/foundations/Brezis2011.pdf`, SHA-256 beginning `1575d1bf3791`. Places are printed pages.

Every misprint found so far, in the book's order. The list is not complete for the book: it has only what was found while formalizing and auditing the notes that cite it, and no proofreading of the book has been done. None of the rows below changes what a statement says, so none is a `[[finding]]`.

| No. | Item | Place | Printed | Meant | How the reading was checked | Found | Finding |
|---|---|---|---|---|---|---|---|
| 1 | Corollary 4.27, equation (27) | printed p. 113 | the tail norm is taken over $\mathbb{R}^n\setminus\Omega$ | $\mathbb{R}^N\setminus\Omega$. The note `Kolmogorov-Riesz-Tight` uses $\mathbb{R}^N$ | The printed page was read. The ambient space is $\mathbb{R}^N$ throughout Section 4.5 | 5 December 2026, packet `P-ENDPOINT-KOLMOGOROV-RIESZ-TIGHT`, and seen again by the Claude audit of 6 December 2026 | |
| 2 | Proposition 9.3, proof of (i) $\Rightarrow$ (iii), right after equation (4) | printed p. 268 | a reference to (ii) | (iii). The step just proved is the bound on translates, which is assertion (iii) | The printed page was read | 5 December 2026, packet `P-INFTY-TORUS-DIFFERENCE-QUOTIENTS`, and seen again by the Claude audits of 6 December 2026 | |
| 3 | Proposition 9.3, proof of (i) $\Rightarrow$ (iii), right before equation (4) | printed p. 268 | $\operatorname{dist}(\omega\ \partial\Omega)$, with no comma | $\operatorname{dist}(\omega,\partial\Omega)$ | The printed page was read. It is the distance from $\omega$ to $\partial\Omega$, which takes two arguments | 5 December 2026, packet `P-INFTY-TORUS-DIFFERENCE-QUOTIENTS`, and seen again by the Claude audits of 6 December 2026 | |
| 4 | Proposition 8.14, last paragraph of the proof (bounded interval) | printed p. 220 | The derivative map is written with domain $W^{1,p}$, after the norm of $W_0^{1,p}$ has been changed to the norm of the derivative | The domain $W_0^{1,p}$: on a bounded interval the nonzero constants have zero derivative, so the map is injective only on $W_0^{1,p}$ | The printed page was read in the Codex audit of Interval-Sobolev-Zero-Dual-Bounded; the note and the Lean use $W_0^{1,p}$ | 16 December 2026, from that audit | |
