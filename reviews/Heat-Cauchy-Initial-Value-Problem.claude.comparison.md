# Heat-Cauchy-Initial-Value-Problem: Claude fidelity audit

Verdict: PASS. The note and its five Lean declarations (`heatCauchy_integrable`, `heatCauchy_contDiffOn`, `heatCauchy_heat_eq`, `heatCauchy_tendsto`, and their conjunction `heatCauchy_initial_value_problem`) state Evans's Theorem 1 of §2.3.1 exactly, plus an explicit integrability clause that rules out the junk value of the Bochner integral. Allowing n = 0 is a harmless generalization. A housekeeping remark, not affecting the verdict: the note's last paragraph says `heatKernel` and `heatCauchy` live outside `Spec/` in `HeatKernel.lean` and `HeatCauchy.lean`; both are now in `lean/PDEBase/Spec/Parabolic/Heat.lean` (moved per `docs/SPEC_CHANGES.md`), and `Heat-Kernel` and `Heat-Cauchy-Convolution` have notes.

## Premises, from the source

Source: Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §2.3.1, printed pp. 45–48.

- Definition p. 45–46: Φ(x, t) = (4πt)^{−n/2} e^{−|x|²/(4t)} for x ∈ ℝⁿ, t > 0 (and 0 for t < 0).
- (9), p. 47: u(x, t) = ∫_{ℝⁿ} Φ(x − y, t) g(y) dy for x ∈ ℝⁿ, t > 0.
- Theorem 1, p. 47: assume g ∈ C(ℝⁿ) ∩ L^∞(ℝⁿ) and define u by (9). Then (i) u ∈ C^∞(ℝⁿ × (0, ∞)); (ii) u_t − Δu = 0 for x ∈ ℝⁿ, t > 0; (iii) lim u(x, t) = g(x⁰) as (x, t) → (x⁰, 0) with x ∈ ℝⁿ, t > 0, for each x⁰ ∈ ℝⁿ.
- n ≥ 1 implicitly.

## Comparison of source and note

The note's four bullets are integrability (extra, explicit), (i), (ii), (iii). Nothing restricted or lost.

## Comparison of note and Lean

- `heatKernel n x t = (4 * π * t) ^ (-(n : ℝ) / 2) * rexp (-‖x‖ ^ 2 / (4 * t))` and `heatCauchy g x t = ∫ y, heatKernel n (x - y) t * g y` (`lean/PDEBase/Spec/Parabolic/Heat.lean`). For t > 0 the base of `rpow` is positive and 4t ≠ 0, so the formula is Evans's.
- Hypotheses `Continuous g` and `MemLp g ⊤ volume`: g ∈ C ∩ L^∞. A continuous essentially bounded function is bounded everywhere, so this is exactly Evans's class.
- `heatCauchy_integrable`: integrability of y ↦ Φ(x − y, t) g(y) for t > 0, so `heatCauchy g x t` is never the junk 0.
- `heatCauchy_contDiffOn`: `ContDiffOn ℝ (⊤ : ℕ∞)` on the open set {p : 0 < p.2}. `(⊤ : ℕ∞)` is C^∞ (smooth), not analytic, which is (i).
- `heatCauchy_heat_eq`: `deriv (fun s => heatCauchy g x s) t - ∑ i, fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y t)) x eᵢ eᵢ = 0` for t > 0. By the smoothness on an open set, `deriv` and the iterated `fderiv` are genuine; the sum is the Laplacian. This is (ii).
- `heatCauchy_tendsto`: `Tendsto (fun p => heatCauchy g p.1 p.2) (𝓝[{p | 0 < p.2}] (x₀, 0)) (𝓝 (g x₀))`, which is (iii) with the approach restricted to t > 0. The filter is nontrivial since (x₀, 0) is in the closure of the half-space.
- `heatCauchy_initial_value_problem` is the conjunction of the four, with the same hypotheses.

Vacuity: g ≡ 1 (or any bounded continuous g).

## Binders (same for all five declarations)

| Binder or hypothesis | Classification | Note |
|---|---|---|
| `n : ℕ` | standing | dimension; n = 0 is an allowed harmless extension (ℝ⁰ is a point, u(x, t) = g(x)) |
| `g : EuclideanSpace ℝ (Fin n) → ℝ` | source | initial datum |
| `hg : Continuous g` | source | g ∈ C(ℝⁿ) |
| `hgb : MemLp g ⊤ volume` | source | g ∈ L^∞(ℝⁿ) |
| `x : EuclideanSpace ℝ (Fin n)` (integrability, heat equation) | source | x ∈ ℝⁿ |
| `t : ℝ`, `ht : 0 < t` | source | t > 0 |
| `x₀ : EuclideanSpace ℝ (Fin n)` (limit) | source | x⁰ ∈ ℝⁿ |

## Constants and witnesses

None; the conclusions are about the explicitly defined u.

## Readability and known traps

Standard. Junk values excluded as above. No challenge exists (none expected).
