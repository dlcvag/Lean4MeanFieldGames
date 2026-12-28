# Report: CONVEX-FOUNDATIONS

## Summary of Proofs

Implemented `lean/AnalysisBase/Convex/Duality.lean` proving both target theorems in `Challenges/AnalysisBase/Convex/Duality.lean`:

1. **`AnalysisBase.Convex.exists_subgradient_of_continuousAt`**:
   - Defined the restricted epigraph `E = {p : X × ℝ | p.1 ∈ U ∧ f p.1 ≤ p.2}` and verified `Convex ℝ E` from `ConvexOn ℝ U f`.
   - Used `IsOpen U` and `ContinuousAt f x` to show `(x, f x + 1) ∈ interior E` via a product neighborhood in `X × ℝ`, while `(x, f x) ∉ interior E`.
   - Separated `(x, f x)` from the open convex set `interior E` using `geometric_hahn_banach_point_open` (`Convex.interior` and `isOpen_interior`), obtaining `L : StrongDual ℝ (X × ℝ)` decomposed as `L (y, t) = ψ y + α * t`.
   - Showed `0 < α` by evaluating at `(x, f x + 1) ∈ interior E`, and showed `L (x, f x) ≤ L (y, f y)` for every `y ∈ U` by taking convex combinations of `(x, f x + 1) ∈ interior E` and `(y, f y) ∈ E` via `Convex.combo_interior_self_mem_interior`.
   - Constructed the continuous linear subgradient `φ := (-α⁻¹) • ψ : StrongDual ℝ X`.

2. **`AnalysisBase.Convex.eq_iSup_affine_minorants`** (Fenchel–Moreau):
   - Proved the upper bound `rhs ≤ f x` directly from `iSup_le` by evaluating each minorant at `x`.
   - For the lower bound `f x ≤ rhs`, showed that for every `t : ℝ` with `(t : EReal) < f x`, there exists a continuous affine minorant `(φ, c)` of `f` satisfying `t < φ x + c`:
     - When the epigraph `epi = {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}` is empty, `f ≡ ⊤` (since `f y ≠ ⊥`), so the constant affine function `(0, t + 1)` minorizes `f` and exceeds `t`.
     - When `epi` is nonempty, separated `(x, t) ∉ epi` from `epi` via `geometric_hahn_banach_point_closed` into `L (y, s) = ψ y + α * s` and `u : ℝ` with `L (x, t) < u < L (y, s)` on `epi`.
     - Established `0 ≤ α` by upward recession along `(y₀, r₀ + k) ∈ epi` for `k ≥ 0`.
     - When `0 < α`, rescaled directly to `φ = (-α⁻¹) • ψ` and `c = α⁻¹ * u` (`affine_minorant_of_pos_vertical`).
     - When `α = 0` (vertical separating hyperplane), first obtained a baseline continuous affine minorant `(φ₀, c₀)` by separating `(y₀, s₀ - 1) ∉ epi` from `(y₀, s₀) ∈ epi` (where verticality is impossible since the first coordinate is fixed, `exists_affine_minorant_of_nonempty_epi`), and then added a large positive multiple `M` of the strict domain separator `u - ψ` so that `φ = φ₀ - M • ψ` and `c = c₀ + M * u` minorizes `f` and satisfies `t < φ x + c`.

## Mathlib Lemmas Used

- `geometric_hahn_banach_point_open`
- `geometric_hahn_banach_point_closed`
- `Convex.interior`
- `Convex.combo_interior_self_mem_interior`

## Verification

- `lake build AnalysisBase.Convex.Duality Challenges.AnalysisBase.Convex.Duality check_challenge check_axioms`
- `lake exe check_challenge Challenges/AnalysisBase/Convex/Duality.json`
- `lake exe check_axioms AnalysisBase.Convex.Duality`
