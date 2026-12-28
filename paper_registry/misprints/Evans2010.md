# Misprints in Evans, *Partial Differential Equations*, second edition

The rules are in section 10 of `plan.md`, "Misprints".

**Record:** `paper_registry/Evans2010.toml`. **Source version:** `literature/books/foundations/Evans2010.pdf`, SHA-256 beginning `88d510234ece`. Places are printed pages of the second edition (2010). The offset to PDF pages varies through the book, as the record says: printed p. 540 is PDF page 552.

Every misprint found so far, in the book's order. The list is not complete for the book: it has only what was found while auditing the notes that cite it, and no proofreading of the book has been done. The row below was found on 28 November 2026 by a Claude audit of the note `Schaefer-Fixed-Point-Convex`, whose Fidelity section already uses the corrected reading.

| No. | Item | Place | Printed | Meant | How the reading was checked | Found | Finding |
|---|---|---|---|---|---|---|---|
| 1 | Section 9.2.2, "A fixed point theorem for convex sets" | printed p. 540 | $K$ a convex subset of $X$ with $0\in K$, and $A:K\to K$ continuous and compact | $K$ a closed convex subset. The formal statement assumes `IsClosed K` | The printed page was read. Without closedness the statement is false: $X=\mathbb{R}$, $K=[0,1)$, $A(u)=\frac{1}{2}(u+1)$ maps $K$ into $K$, is continuous and compact, its homotopy set lies in $K$ and is bounded, and its only fixed point $u=1$ is not in $K$ | 28 November 2026, Claude audit of `Schaefer-Fixed-Point-Convex` | |
