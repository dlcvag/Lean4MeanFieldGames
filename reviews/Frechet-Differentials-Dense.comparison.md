# Independent comparison for `Frechet-Differentials-Dense`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Proposition 1.10(d) (`chapter1-HJ.tex`, lines 491–507):
For an open set $\Omega \subseteq \mathbb{R}^n$ (implicitly nonempty for the nonemptiness claim) and a continuous function $f \in C(\Omega)$:
- $\{x \in \Omega : D^+ f(x) \neq \emptyset\}$ is dense in $\Omega$ (and nonempty when $\Omega \neq \emptyset$),
- $\{x \in \Omega : D^- f(x) \neq \emptyset\}$ is dense in $\Omega$ (and nonempty when $\Omega \neq \emptyset$).

## Constants and witnesses

No constants appear in the conclusions. In the nonemptiness statements, the witness $x \in \Omega$ depends on $\Omega$ and $f$, as in Tran.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Dimension $n$ of Euclidean space $\mathbb{R}^n$. |
| `{Ω : Set (EuclideanSpace ℝ (Fin n))}` | source | Open domain $\Omega \subseteq \mathbb{R}^n$. |
| `(hΩ : IsOpen Ω)` | source | $\Omega$ is open in $\mathbb{R}^n$. |
| `(hΩ_ne : Ω.Nonempty)` (in the two `nonempty_*` theorems only) | standing | Nonemptiness of $\Omega$, implicitly assumed in Tran Proposition 1.10(d) for the nonemptiness claim (logged in `paper_registry/misprints/Tran2021.md`, row 24); not required for the two density theorems. |
| `{f : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Real-valued function $f$ (only values on $\Omega$ enter). |
| `(hf : ContinuousOn f Ω)` | source | Continuity $f \in C(\Omega)$. |

## Note vs. Lean and Challenge check

The note accurately describes all four declarations in `Challenges.AnalysisBase.Convex.FrechetDifferentialsDensity`, including the split into density and nonemptiness and the logged misprint for `hΩ_ne`. No discrepancies or coherence warnings.
