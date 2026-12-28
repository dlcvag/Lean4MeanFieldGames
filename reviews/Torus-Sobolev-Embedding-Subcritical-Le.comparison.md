# Fidelity comparison: Torus-Sobolev-Embedding-Subcritical-Le

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean)

Brezis, Corollary 9.10, printed p. 281 ($\mathbb R^N$, $1\le p<N$: $W^{1,p}(\mathbb R^N)\subset L^q$ for all $q\in[p,p^*]$, continuous injection) and Corollary 9.14, printed p. 284 (domains of class $C^1$). Read (PDF 296, 299). **No torus statement is printed**; the note says "Adapted to $\mathbb T^d$ from Brezis", which discloses the change of setting. The exponent range printed is $q\in[p,p^*]$, not $[1,p^*]$.

## How the Lean encodes it

As in Torus-Sobolev-Embedding-Subcritical: `Torus.W1p d p`, max norm of $(u,\nabla u)$ on $L^p(\mathbb T^d)$ with normalized Haar measure `torusMeasure d`.

## Binder table (`torus_sobolev_embedding_subcritical_le`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ} {p r : ℝ≥0∞} [Fact (1 ≤ p)]` | typing | `Fact` to form `W1p d p`. |
| `hpd : p < d` | source | $1\le p<N$. |
| `hr : 1 ≤ r` | ruled | Brezis has $q\ge p$; the Lean allows all $r\ge1$, a more general range, allowed under plan.md section 14 (more general statements are allowed when true). Sketch: $\mathbb T^d$ has Haar measure 1 so $\|f\|_r\le\|f\|_q$ for $r\le q$ (Hölder/Jensen), in particular $r\le p^*$ follows from the case $r=p^*$. |
| `hr_le : r ≤ d*p/(d-p)` | source | $q\le p^*$; $p^*$ is the genuine finite exponent as in the previous note. |
| `∃ C, 0 < C, ∀ u : W1p d p` | source | $C$ depends only on $d,p$ here (not on $r$, a uniform strengthening: the same $C$ as for $r=p^*$ works for all $r\le p^*$ on a probability space). |
| conclusion `MemLp (value u) r` and `eLpNorm … ≤ ofReal C * ofReal ‖u‖` | source | $u\in L^r$ with $\|u\|_r\le C\|u\|_{W^{1,p}}$ (equivalent max norm). |

## Traps

- junk values: none (see the subcritical note; the exponent is genuine).
- vacuity: none.
- more general than source: yes on the range of $r$ and on uniformity in $r$; true by the sketch above. The proof in `lean/` is `MemLp.mono_exponent` and `eLpNorm_le_eLpNorm_of_exponent_le` applied to the project's own `torus_sobolev_embedding_subcritical`; it is not a restatement of a Mathlib theorem (the content is the previous theorem).
- Statement stands alone given the linked notes.

Verdict: PASS

Reason: correct hypotheses and conclusion for the torus analogue of Cor. 9.10; the statement is true (consequence of the subcritical embedding and monotonicity of $L^r$ norms on a probability space) and covers a superset of Brezis's exponent range.
