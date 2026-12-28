# Fidelity comparison: Smooth-Compact-Support-Dense-Lp

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis (2011), Corollary 4.23, printed p. 109 (PDF 124), with the notation $C_c^\infty(\Omega) = C^\infty(\Omega) \cap C_c(\Omega)$ on printed p. 107 (PDF 122). I read both pages. Statement: for an open set $\Omega \subset \mathbb{R}^N$ and $1 \le p < \infty$, $C_c^\infty(\Omega)$ is dense in $L^p(\Omega)$. Here $C_c(\Omega)$ is the continuous functions on $\Omega$ vanishing outside a compact set $K \subset \Omega$; Lebesgue measure; real-valued. Density means: for every $f \in L^p(\Omega)$ and $\varepsilon > 0$ there is $g \in C_c^\infty(\Omega)$ with $\|f - g\|_{L^p(\Omega)} < \varepsilon$. No restriction on $\Omega$ (not bounded, not regular).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | typing | $N$ ($d = 0$ is a trivial point). |
| `p`, `hp_one : 1 ≤ p`, `hp_top : p ≠ ∞` | source | $1 \le p < \infty$. |
| `Ω`, `hΩ : IsOpen Ω` | source | open $\Omega \subset \mathbb{R}^N$. |
| `f`, `hf : MemLp f p (volume.restrict Ω)` | source | $f \in L^p(\Omega)$, represented by a function on $\mathbb{R}^d$ (values off $\Omega$ are irrelevant, the statement only sees `volume.restrict Ω`). |
| `ε`, `hε : 0 < ε` | source | $\varepsilon > 0$. |
| `g : ℝᵈ → ℝ` | typing | A function on $\mathbb{R}^d$ standing for the extension by zero of an element of $C_c^\infty(\Omega)$. |
| `ContDiff ℝ ⊤ g` | source | smoothness; with the two conditions below, equivalent to $g\vert _\Omega \in C^\infty(\Omega)$ with compact support in $\Omega$ (extension by zero of a $C^\infty$ function whose support is a compact subset of the open $\Omega$ is $C^\infty$ on $\mathbb{R}^d$, and conversely). |
| `HasCompactSupport g` | source | compact support. |
| `tsupport g ⊆ Ω` | source | support is a compact subset of $\Omega$ (the book's "vanish outside some compact $K \subset \Omega$"). |
| `MemLp g p (volume.restrict Ω)` | typing | automatic (continuous with compact support); harmless redundancy. |
| `eLpNorm (x ↦ f x - g x) p (volume.restrict Ω) < ofReal ε` | source | $\Vert f - g\Vert _{L^p(\Omega)} < \varepsilon$; finite quantities, genuine $L^p(\Omega)$ norm. |

Witnesses: $g$ depends on $f$ and $\varepsilon$, as in density.

## Traps

- Junk values: `eLpNorm` is the genuine seminorm because both $f$ and $g$ are in $L^p(\Omega)$. No `∫`. $\Omega = \emptyset$ is allowed (then everything is trivially true); the book also allows it vacuously.
- Vacuity: no; for nonempty $\Omega$ the conclusion has content; hypotheses are satisfiable.
- Class restriction: none; every open $\Omega$ and all $1 \le p < \infty$.
- The "density" formulation (for all $f$, $\varepsilon$, exists $g$) is exactly "dense".
- Statement stands alone: the note uses $\operatorname{tsupport}$ without defining it (topological support, the closure of $\{g \ne 0\}$); a reader can guess it. Finding, not a failure.
- Mathlib restatement: no single theorem; the proof uses `MemLp.induction_dense` plus inner regularity and mollification. Mathlib has `ContDiffBump`-mollifier lemmas but no density of $C_c^\infty(\Omega)$ in $L^p(\Omega)$ for arbitrary open $\Omega$ that I could find in this pin; I did not find a one-line citation, so no `restates_mathlib`.
- Fidelity section: accurate (Corollary 4.23, printed p. 109).

Verdict: PASS

Exact formalization of the density statement, with the standard identification of $C_c^\infty(\Omega)$ with smooth functions on $\mathbb{R}^d$ supported in $\Omega$.
