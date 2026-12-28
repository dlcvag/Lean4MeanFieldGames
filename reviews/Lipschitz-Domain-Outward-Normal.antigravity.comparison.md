# Audit comparison: `Lipschitz-Domain-Outward-Normal`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (2015), §4.3 (p. 157) and §5.8, Theorem 5.16 (p. 236); L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.1.
- **Premises in source:**
  - Bounded open set $\Omega \subseteq \mathbb{R}^{n+1}$ ($n \ge 0$) with Lipschitz boundary $\partial\Omega$ (or $C^1$ boundary in Evans Appendix C.1).
- **Conclusions in source:**
  - There exists a Borel-measurable outward unit normal field $\nu$ on $\partial\Omega$ (with $\|\nu(x)\| = 1$).
  - Every outward unit normal has unit length $\mathcal{H}^n$-a.e. on $\partial\Omega$, and any two outward unit normals agree $\mathcal{H}^n$-a.e. on $\partial\Omega$.

## Binder table

Target declarations in `Challenges.AnalysisBase.Domains.LipschitzGaussGreen`:
1. `AnalysisBase.Domains.exists_isOutwardNormal`
2. `AnalysisBase.Domains.IsOutwardNormal.ae_norm_eq_one`
3. `AnalysisBase.Domains.IsOutwardNormal.ae_eq`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $m = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$ with $n$-dimensional boundary. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $\Omega$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary $\partial\Omega$ (Evans–Gariepy §4.3, §5.8). |
| `{ν : Ambient (n + 1) → Ambient (n + 1)}`, `(hν : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν)` (target 2) | `source` | An outward unit normal of $\Omega$. |
| `{ν₁ ν₂ : Ambient (n + 1) → Ambient (n + 1)}`, `(h₁ : IsOutwardNormal ... ν₁)`, `(h₂ : IsOutwardNormal ... ν₂)` (target 3) | `source` | Two outward unit normals of $\Omega$ whose a.e. equality is proved. |

## Theorem verdicts (constants and witnesses)

- In `exists_isOutwardNormal`, the witness `ν : Ambient (n + 1) → Ambient (n + 1)` depends only on `n` and `Ω`, satisfies `‖ν x‖ = 1` everywhere, and is unique `boundaryMeasure Ω`-a.e. by `IsOutwardNormal.ae_eq`.
- Targets 2 and 3 have no existential witnesses.

## Source vs. note vs. Lean

- **Source against note:** Faithfully cites Evans Appendix C.1 and Evans–Gariepy §4.3 / §5.8, noting how chart independence is proved via the local Gauss–Green formula.
- **Note against Lean:** All three declarations match the note's Statement and `Challenges.AnalysisBase.Domains.LipschitzGaussGreen` verbatim.
- **Vacuity and junk values:** Non-vacuous (e.g., unit ball in $\mathbb{R}^{n+1}$). No partial operations or junk values.

## Mechanical warnings

`mfg.py coherence` reports `1069 notes, 0 problems` and no warnings for `Lipschitz-Domain-Outward-Normal`.
