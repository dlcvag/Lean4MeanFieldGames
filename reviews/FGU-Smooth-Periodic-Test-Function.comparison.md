# Fidelity Comparison: `FGU-Smooth-Periodic-Test-Function`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Definition 1.2 (`def:strong`), line 274):

- **Parameters:**
  - Spatial dimension $d \in \mathbb{N}$ and torus $\mathbb{T}^d$.
  - Test function $\varphi : \mathbb{T}^d \to \mathbb{R}$.
- **Definition:**
  The test function space $C^\infty(\mathbb{T}^d)$ consists of all infinitely differentiable ($C^\infty$, not restricted to analytic $C^\omega$) 1-periodic functions $\varphi : \mathbb{R}^d \to \mathbb{R}$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (line 244). |
| `(φ : (Fin d → ℝ) → ℝ)` | `source` | Real-valued test function on the coordinate space $\mathbb{R}^d$. |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):** `SmoothPeriodic (φ : (Fin d → ℝ) → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ IsPeriodic φ` directly conjoins $C^\infty$ smoothness (`ContDiff ℝ ∞ φ` with `scoped ContDiff`, so `∞ = (⊤ : ℕ∞)` means $C^\infty$ rather than analytic `ω`) and integer-lattice periodicity (`IsPeriodic φ`).
2. **Verdict on Carrier/Type (`PASS`):** The predicate takes `(φ : (Fin d → ℝ) → ℝ)` and returns `Prop`. Because all norms on the finite-dimensional space `Fin d → ℝ` are equivalent, `ContDiff ℝ ∞ φ` on `Fin d → ℝ` is identical to $C^\infty$ smoothness on `EuclideanSpace ℝ (Fin d)`.
3. **Verdict on Representative Independence (`PASS`):** `SmoothPeriodic` is a pointwise predicate on functions `(Fin d → ℝ) → ℝ`, not on equivalence classes.
4. **Verdict on Characterizing the Source Concept (`PASS`):** Because the quotient map $\mathbb{R}^d \to \mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$ is a smooth local diffeomorphism, a function on $\mathbb{T}^d$ belongs to $C^\infty(\mathbb{T}^d)$ if and only if its periodic lift $\varphi : \mathbb{R}^d \to \mathbb{R}$ satisfies `ContDiff ℝ ∞ φ ∧ IsPeriodic φ`.
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** The definition uses only `ContDiff ℝ ∞` and `IsPeriodic`, involving no `Classical.choose` or junk values.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
