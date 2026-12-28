# Fidelity Comparison: `FGU-Partial-Derivative`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, lines 272–274 (`def:transport-strong`) and line 367):

- **Parameters:**
  - Spatial dimension $d \in \mathbb{N}$ and coordinate index $i \in \{1, \dots, d\}$.
  - Smooth periodic test function $\varphi \in C^\infty(\mathbb{T}^d)$ and spatial point $x \in \mathbb{T}^d$.
- **Definition:**
  The $i$-th classical partial derivative $\partial_i \varphi(x) = D\varphi(x) \cdot e_i$ is the directional derivative of $\varphi$ at $x$ along the $i$-th standard basis vector $e_i$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (line 244). |
| `(i : Fin d)` | `source` | Spatial coordinate index $i \in \{1, \dots, d\}$. |
| `(φ : (Fin d → ℝ) → ℝ)` | `source` | Real-valued function on the coordinate space $\mathbb{R}^d$ (applied in the specification exclusively to smooth periodic test functions `SmoothPeriodic φ`). |
| `(x : Fin d → ℝ)` | `source` | Spatial evaluation point $x \in \mathbb{R}^d$. |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):** `partialDeriv i φ x := fderiv ℝ φ x (Pi.single i 1)` evaluates the Fréchet derivative of $\varphi$ at $x$ in the direction of the $i$-th standard basis vector `Pi.single i 1`, which coincides with the classical partial derivative $\partial_i \varphi(x)$ whenever $\varphi$ is differentiable at $x$.
2. **Verdict on Carrier/Type (`PASS`):** The definition takes `(i : Fin d)`, `(φ : (Fin d → ℝ) → ℝ)`, and `(x : Fin d → ℝ)` and returns `ℝ`. Because all norms on the finite-dimensional space `Fin d → ℝ` are equivalent, `fderiv ℝ φ x` on `Fin d → ℝ` is identical to the Fréchet derivative on `EuclideanSpace ℝ (Fin d)`.
3. **Verdict on Representative Independence (`PASS`):** `partialDeriv` is a pointwise operation on genuine functions `(Fin d → ℝ) → ℝ` (specifically smooth periodic test functions), not on equivalence classes.
4. **Verdict on Characterizing the Source Concept (`PASS`):** On its domain of use (`SmoothPeriodic φ`, where `ContDiff ℝ ∞ φ` holds), `partialDeriv i φ x` equals the exact classical partial derivative $\partial_i \varphi(x)$ used in `HasWeakDerivPer` and `IsStrongSolutionTransport` (`def:transport-strong`, line 272).
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** Although `fderiv ℝ φ x` returns `0` where `φ` is not differentiable at `x`, every occurrence of `partialDeriv i φ` in `Spec/` and `Challenges/` (`HasWeakDerivPer` in `Spec/Periodic.lean` and `IsStrongSolutionTransport` in `Spec/Solutions.lean`) is guarded by `SmoothPeriodic φ` (`ContDiff ℝ ∞ φ ∧ IsPeriodic φ`), which implies `DifferentiableAt ℝ φ x` at every point $x$. Thus the `fderiv = 0` junk value is never reached.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
