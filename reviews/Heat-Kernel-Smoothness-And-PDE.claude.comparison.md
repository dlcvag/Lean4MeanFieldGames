# Heat-Kernel-Smoothness-And-PDE: Claude fidelity audit

Verdict: PASS. The note and its five declarations (`heatKernel_pos`, `heatKernel_nonneg`, `integrable_heatKernel`, `heatKernel_contDiffOn`, `heatKernel_heat_eq`) state the basic facts Evans records about the fundamental solution Φ in §2.3.1: positivity for t > 0, integrability in x (Evans's Lemma gives ∫Φ = 1), smoothness on ℝⁿ × (0, ∞), and Φ_t − ΔΦ = 0 there. All are true and correctly restricted to t > 0. Housekeeping remark, not affecting the verdict: the Fidelity section says `heatKernel` resides in `lean/PDEBase/Parabolic/HeatKernel.lean`, outside `Spec/`, with no vault note; it is now in `lean/PDEBase/Spec/Parabolic/Heat.lean` and has the note `Heat-Kernel`. That paragraph, and the stated home of `integral_heatKernel`, should be refreshed.

## Premises, from the source

Source: Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §2.3.1, printed pp. 45–47.

- Derivation p. 45–46: the self-similar ansatz yields (4πt)^{−n/2} e^{−|x|²/(4t)}, which "solves the heat equation (1)".
- Definition p. 46: Φ(x, t) = (4πt)^{−n/2} e^{−|x|²/(4t)} for x ∈ ℝⁿ, t > 0, and 0 for t < 0; singular at (0, 0).
- Lemma p. 46: ∫_{ℝⁿ} Φ(x, t) dx = 1 for each t > 0.
- Proof of Theorem 1, p. 47: Φ is infinitely differentiable on ℝⁿ × [δ, ∞) for each δ > 0, and "Φ itself solves the heat equation".
- Positivity is evident from the formula (and is used on p. 48–49, "infinite propagation speed").

## Comparison of source and note

The note lists: Φ > 0 and Φ ≥ 0 for t > 0 (the second is redundant but true); x ↦ Φ(x, t) integrable for t > 0 (weaker than, and implied by, the Lemma); Φ ∈ C^∞(ℝⁿ × (0, ∞)); Φ_t − ΔΦ = 0 for t > 0. Each is a statement Evans makes or uses on pp. 45–47. Lean's single formula for all t differs from Evans's convention for t ≤ 0, but every conclusion is restricted to t > 0, as the Fidelity section says.

## Comparison of note and Lean

- `heatKernel n x t = (4 * π * t) ^ (-(n : ℝ) / 2) * rexp (-‖x‖ ^ 2 / (4 * t))`. For t > 0 there is no nonpositive `rpow` base and no division by zero.
- `heatKernel_pos`, `heatKernel_nonneg`: `0 < heatKernel n x t`, `0 ≤ heatKernel n x t` for t > 0.
- `integrable_heatKernel`: `Integrable (fun x => heatKernel n x t) volume` for t > 0.
- `heatKernel_contDiffOn`: `ContDiffOn ℝ (⊤ : ℕ∞)` on {p : 0 < p.2}, which is C^∞ (smooth), on an open set.
- `heatKernel_heat_eq`: `deriv (fun s => heatKernel n x s) t - ∑ i, fderiv ℝ (fderiv ℝ (fun y => heatKernel n y t)) x eᵢ eᵢ = 0` for t > 0; derivatives are genuine because of the smoothness on an open set.

## Binders (all five declarations)

| Binder or hypothesis | Classification | Note |
|---|---|---|
| `n : ℕ` | standing | dimension; n = 0 gives Φ ≡ 1 and an empty Laplacian, harmless |
| `x : EuclideanSpace ℝ (Fin n)` | source | x ∈ ℝⁿ |
| `t : ℝ` | source | time |
| `ht : 0 < t` | source | Φ is considered for t > 0 |

## Constants and witnesses

None.

## Readability and known traps

Standard. No junk value can enter. No challenge exists (none expected).
