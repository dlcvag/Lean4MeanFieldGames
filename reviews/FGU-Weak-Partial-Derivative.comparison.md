# Fidelity Audit: FGU-Weak-Partial-Derivative

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Subsection 2.1 of Ferreira, Gomes, and Ucer (2025), *Solving mean-field games with monotone operators: existence and convergence of weak solutions* (`ferreiraSolvingMeanFieldGames2025`), for a function $f \in L^1(\mathbb{T}^d)$, its $i$-th weak partial derivative (the $i$-th component of the Sobolev gradient $Df : \mathbb{T}^d \to \mathbb{R}^d$ in $W^{1,1}(\mathbb{T}^d)$) is a function $g \in L^1(\mathbb{T}^d)$ such that for every smooth periodic test function $\varphi \in C^\infty(\mathbb{T}^d)$,
$$
\int_{\mathbb{T}^d} g(x) \, \varphi(x) \, dx = - \int_{\mathbb{T}^d} f(x) \, \partial_i \varphi(x) \, dx.
$$

## 2. Comparison of Source, Note, and Lean

- **Source vs. Note**: The note (`vault/Papers/FerreiraGomesUcer2025/FGU-Weak-Partial-Derivative.md`) defines $g$ as the weak $i$-th partial derivative of $f$ on the unit cube $Q = [0, 1)^d$ when $f \in L^1(Q)$, $g \in L^1(Q)$, and for every smooth $\mathbb{Z}^d$-periodic test function $\varphi$,
  $$
  \int_Q g \, \varphi \, dx = - \int_Q f \, \partial_i \varphi \, dx.
  $$
- **Note vs. Lean**: The Lean definition `Papers.FerreiraGomesUcer2025.HasWeakDerivPer` in `lean/Papers/FerreiraGomesUcer2025/Spec/Periodic.lean` is:
  ```lean
  def HasWeakDerivPer (i : Fin d) (f g : (Fin d → ℝ) → ℝ) : Prop :=
    MemLp f 1 (volume.restrict (UnitCube d)) ∧
      MemLp g 1 (volume.restrict (UnitCube d)) ∧
      ∀ φ : (Fin d → ℝ) → ℝ, IsSmoothPeriodic φ →
        ∫ x in UnitCube d, g x * φ x = - ∫ x in UnitCube d, f x * partialDeriv i φ x
  ```
  This matches the note and the recorded ruling in `docs/SPEC_CHANGES.md` (4 November 2026).

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$. |
| `(i : Fin d)` | `source` | Coordinate index $i \in \{1, \dots, d\}$. |
| `(f : (Fin d → ℝ) → ℝ)` | `source` | Function $f$ on the fundamental domain $Q = [0, 1)^d$. |
| `(g : (Fin d → ℝ) → ℝ)` | `source` | Candidate weak $i$-th partial derivative $g$ on $Q = [0, 1)^d$. |

## 4. Definition Checks

- **Body**: Conjoins `MemLp f 1 (volume.restrict (UnitCube d))` and `MemLp g 1 (volume.restrict (UnitCube d))` with the integration-by-parts identity against every `φ` satisfying `IsSmoothPeriodic φ`. As recorded in `docs/SPEC_CHANGES.md` (4 November 2026), since any smooth periodic $\varphi$ and its partial derivatives $\partial_i \varphi$ are continuous and bounded on the compact closure $[0, 1]^d$, `MemLp f 1` and `MemLp g 1` guarantee that both `g * φ` and `f * partialDeriv i φ` are genuinely Bochner integrable on `UnitCube d`, preventing any vacuous equality via `0 = -0` default values.
- **Carrier or type**: `Prop` predicate on `i : Fin d` and `f g : (Fin d → ℝ) → ℝ`.
- **Well-definedness independent of representatives**: Both `MemLp _ 1 (volume.restrict (UnitCube d))` and the set integrals over `UnitCube d` are invariant under almost-everywhere equality on `UnitCube d`.
- **Characterizes what the source means**: Yes, it characterizes the periodic weak partial derivative on $\mathbb{T}^d$ (viewed on the fundamental domain $Q = [0, 1)^d$) in $W^{1,1}(\mathbb{T}^d)$.
- **Dependence on arbitrary choice**: None. Uses no `Classical.choose` and avoids Bochner integral junk values via the explicit $L^1(Q)$ hypotheses on $f$ and $g$, and smooth periodic $\varphi$ is differentiable everywhere so `partialDeriv i φ` never hits `fderiv` junk values.

## 5. Mechanical Warnings (`mfg.py coherence`)

No mechanical warnings are reported for `FGU-Weak-Partial-Derivative` (`coherence: 244 notes, 0 problems`).
