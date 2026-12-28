# Heat-Duhamel-Nonhomogeneous-Problem: Claude fidelity audit

Verdict: PASS. `heatDuhamel_nonhomogeneous_problem` states Evans's Theorem 2 of §2.3.1 with f ∈ C²₁(ℝⁿ × [0, ∞)) of compact support unpacked into explicit slice regularity and joint continuity of f, D_x f, D²_x f and f_t, and with u ∈ C²₁(ℝⁿ × (0, ∞)) unpacked the same way. Explicit integrability clauses rule out junk integrals. Allowing n = 0 is harmless. Housekeeping remark, not affecting the verdict: the note's last paragraph says `heatKernel` and `heatDuhamel` live outside `Spec/`; both are now in `lean/PDEBase/Spec/Parabolic/Heat.lean`.

## Premises, from the source

Source: Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §2.3.1, printed pp. 49–51.

- (12): u_t − Δu = f in ℝⁿ × (0, ∞), u = 0 on ℝⁿ × {t = 0}.
- (13), p. 49: u(x, t) = ∫₀ᵗ ∫_{ℝⁿ} Φ(x − y, t − s) f(y, s) dy ds, x ∈ ℝⁿ, t > 0.
- Standing for Theorem 2 (p. 49): "assume f ∈ C²₁(ℝⁿ × [0, ∞)) and f has compact support".
- Theorem 2, p. 50: (i) u ∈ C²₁(ℝⁿ × (0, ∞)); (ii) u_t − Δu = f for x ∈ ℝⁿ, t > 0; (iii) lim u(x, t) = 0 as (x, t) → (x⁰, 0), x ∈ ℝⁿ, t > 0, for each x⁰.
- C²₁ (Appendix A.3): u, D_x u, D²_x u, u_t continuous.

## Comparison of source and note

The note's hypothesis list is C²₁ on the closed half-space, unpacked, plus compact support (closure of {t ≥ 0, f ≠ 0} compact); its conclusions are integrability (extra), (i) unpacked, (ii), (iii). Nothing restricted or lost.

## Comparison of note and Lean

- `heatDuhamel f x t = ∫ s in 0..t, ∫ y, heatKernel n (x - y) (t - s) * f y s` is (13).
- `hfx`: x ↦ f(x, t) is C² for t ≥ 0. `hft`: t ↦ f(x, t) is C¹ within [0, ∞) for every x. `hf_cont`, `hfx_cont`, `hfxx_cont`, `hft_cont`: joint continuity on {t ≥ 0} of f, ∂ᵢf, ∂ᵢ∂ⱼf (as `fderiv (fderiv …)` applied to eᵢ, eⱼ), and the within-[0, ∞) time derivative. The `fderiv` terms are genuine because of `hfx`, and the `derivWithin` is genuine because `Ici 0` has unique derivatives and `hft` holds. Values of f for t < 0 are never read. This is f ∈ C²₁(ℝⁿ × [0, ∞)).
- `hsupp : IsCompact (closure {p | 0 ≤ p.2 ∧ f p.1 p.2 ≠ 0})`: compact support on the closed half-space (the set {t ≥ 0} is closed, so ambient and relative closures agree).
- Conclusions: inner integrability for s ∈ (0, t) and interval integrability of the slice integral on [0, t] (so `heatDuhamel` is not junk); C² slices in x for t > 0, C¹ in t on (0, ∞), joint continuity of u, ∂ᵢu, ∂ᵢ∂ⱼu, ∂ₜu on {t > 0} (that is (i)); the heat equation with `deriv` and iterated `fderiv`, genuine by (i) (that is (ii)); `Tendsto … (𝓝[{p | 0 < p.2}] (x₀, 0)) (𝓝 0)` (that is (iii)).
- The note's Statement matches these clause by clause.

Vacuity: f = 0, or φ(x)ψ(t) with φ, ψ smooth compactly supported.

## Binders

| Binder or hypothesis | Classification | Note |
|---|---|---|
| `n : ℕ` | standing | dimension; n = 0 harmless |
| `f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ` | source | forcing |
| `hfx` | source | C² in x, part of C²₁ |
| `hft` | source | C¹ in t, part of C²₁ |
| `hf_cont` | source | f continuous, part of C²₁ |
| `hfx_cont` | source | D_x f continuous, part of C²₁ |
| `hfxx_cont` | source | D²_x f continuous, part of C²₁ |
| `hft_cont` | source | f_t continuous, part of C²₁ |
| `hsupp` | source | compact support |
| `x`, `t`, `0 < t` (first and third conjuncts) | source | x ∈ ℝⁿ, t > 0 |
| `s ∈ Ioo 0 t` (inner integrability) | typing | integrability clause only |
| `x₀` (limit) | source | x⁰ ∈ ℝⁿ |

## Constants and witnesses

None; all conclusions concern the explicitly defined u.

## Readability and known traps

Long but standard: each hypothesis is a piece of "f ∈ C²₁ with compact support". No junk values reach the statement. No challenge exists (none expected).
