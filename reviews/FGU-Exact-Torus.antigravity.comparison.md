Verdict: PASS

# Audit comparison: `FGU-Exact-Torus`

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Torus.md`
- **Lean declarations:** `StationaryMFGExact.Point`, `Field`, `Gradient`, `euclNorm`, `IsPeriodic`, `UnitCube`, `cubeMeasure`
- **File:** `examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean:33-57` (and `Spec/Exact.lean`)
- **Source:** `ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Section 2.1 Notation (lines 360–368)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

Section 2.1 uses $\mathbb{R}^d$ with the Euclidean norm $\lvert q\rvert = (\sum_{i=1}^d q_i^2)^{1/2}$, the $d$-dimensional torus $\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$ with Lebesgue measure (one representative per point in the half-open unit cube $[0, 1)^d$), $\mathbb{Z}^d$-periodic functions $f(x + k) = f(x)$, scalar fields $\mathbb{R}^d \to \mathbb{R}$, and vector/gradient fields $\mathbb{R}^d \to \mathbb{R}^d$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(d : ℕ)` (`Point`, `Field`, `Gradient`, `UnitCube`, `cubeMeasure`) | ruled (plan.md section 14) | Arbitrary dimension `d ∈ ℕ`, including `d = 0` |
| `{d : ℕ}` (`euclNorm`, `IsPeriodic`) | ruled (plan.md section 14) | Implicit dimension `d ∈ ℕ` |
| `(q : Point d)` (`euclNorm`) | source | Vector `q ∈ ℝ^d` |
| `(f : Field d)` (`IsPeriodic`) | source | Scalar field `f : ℝ^d → ℝ` |
| `k : Fin d → ℤ`, `x : Point d` (in body of `IsPeriodic`) | source | Lattice shift `k ∈ ℤ^d` and evaluation point `x ∈ ℝ^d` |

## Separate verdicts for the definitions

1. **Body:** `Point d := Fin d → ℝ`, `Field d := Point d → ℝ`, `Gradient d := Point d → Point d`, `euclNorm q := Real.sqrt (∑ i, q i ^ 2)`, `IsPeriodic f := ∀ k : Fin d → ℤ, ∀ x, f (x + fun i => (k i : ℝ)) = f x`, `UnitCube d := Set.pi Set.univ fun _ => Set.Ico 0 1`, `cubeMeasure d := volume.restrict (UnitCube d)`. Each matches Section 2.1 verbatim.
2. **Carrier / type:** Standard `abbrev`/`def` aliases over `Fin d → ℝ` and `Measure (Point d)`; `IsPeriodic` is a `Prop`.
3. **Well-definedness independent of representatives:** `UnitCube d = [0, 1)^d` contains exactly one representative of every coset in `ℝ^d / ℤ^d` and has Lebesgue measure `1` (including at `d = 0`, where `UnitCube 0 = {0}` has mass `1`). Values outside `UnitCube d` do not affect `cubeMeasure d`.
4. **Characterization vs consistency:** Exact formalization of the Euclidean norm, $\mathbb{Z}^d$-periodicity, and the cube model of $\mathbb{T}^d$.
5. **Arbitrary choices / junk values:** None. `∑ i, q i ^ 2 ≥ 0`, so `Real.sqrt` is always taken of a nonnegative real (and is `0` at `d = 0`).

## Checks

- **Vacuity:** Non-vacuous for every `d : ℕ`.
- **Note vs Lean:** Note explicitly warns that Mathlib's `‖·‖` on `Fin d → ℝ` is the sup norm and that growth bounds use `euclNorm` instead.
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `FGU-Exact-Torus`.
