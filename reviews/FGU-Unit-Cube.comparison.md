# Fidelity Audit: FGU-Unit-Cube

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Section 1 of Ferreira, Gomes, and Ucer (2025), *Solving mean-field games with monotone operators: existence and convergence of weak solutions* (`ferreiraSolvingMeanFieldGames2025`), periodic functions on the $d$-dimensional flat torus $\mathbb{T}^d \cong \mathbb{R}^d / \mathbb{Z}^d$ are integrated over a fundamental domain of the $\mathbb{Z}^d$-lattice, represented in coordinates as the half-open unit cube $[0, 1)^d = \{ x \in \mathbb{R}^d \mid \forall i \in \{1, \dots, d\},\; 0 \le x_i < 1 \}$.

## 2. Comparison of Source, Note, and Lean

- **Source vs. Note**: The note (`vault/Papers/FerreiraGomesUcer2025/FGU-Unit-Cube.md`) defines the half-open unit cube $Q = [0, 1)^d \subseteq \mathbb{R}^d$ as the fundamental domain over which integrals and $L^p$ conditions for $\mathbb{Z}^d$-periodic functions on $\mathbb{T}^d$ are taken.
- **Note vs. Lean**: The Lean definition `Papers.FerreiraGomesUcer2025.UnitCube` in `lean/Papers/FerreiraGomesUcer2025/Spec/Periodic.lean` is:
  ```lean
  def UnitCube (d : ℕ) : Set (Fin d → ℝ) :=
    { x | ∀ i : Fin d, 0 ≤ x i ∧ x i < 1 }
  ```
  This matches the note and the source fundamental domain.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `(d : ℕ)` | `source` | Spatial dimension $d$. |

## 4. Definition Checks

- **Body**: `{ x | ∀ i : Fin d, 0 ≤ x i ∧ x i < 1 }`, which is the exact set-comprehension definition of $[0, 1)^d$.
- **Carrier or type**: `Set (Fin d → ℝ)`, the standard subset type for coordinate space $\mathbb{R}^d$ in the FGU coordinate presentation.
- **Well-definedness independent of representatives**: The definition operates on concrete coordinate vectors `x : Fin d → ℝ` and does not depend on equivalence class representatives; as a fundamental domain of $\mathbb{R}^d / \mathbb{Z}^d$, every $\mathbb{Z}^d$-coset has a unique representative in `UnitCube d`.
- **Characterizes what the source means**: Yes, $[0, 1)^d$ is the standard half-open fundamental cell of $\mathbb{T}^d \cong \mathbb{R}^d / \mathbb{Z}^d$ with unit Lebesgue measure.
- **Dependence on arbitrary choice**: None. Uses no `Classical.choose` or junk values.

## 5. Mechanical Warnings (`mfg.py coherence`)

No mechanical warnings are reported for `FGU-Unit-Cube` (`coherence: 244 notes, 0 problems`).
