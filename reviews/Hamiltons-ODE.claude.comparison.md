# Fidelity comparison: Hamiltons-ODE

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Evans, Theorem 2 of §3.3.1: a `C^2` solution of the Euler–Lagrange system with momentum (8), under the Legendre inversion hypothesis (9) and the definition of `H`, solves Hamilton's ODE (10) and conserves `H`. Smoothness of `L` and `v` is weakened to `C^2` and `C^1` (true, sketched below); the conclusions are on `(0,t)`, where the momentum is defined and two-sided derivatives make sense. No `excess` hypothesis, no junk derivative.

## Source premises (read before the Lean)

Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §3.3.1(b), printed pp. 118–119.

- Standing: `L : ℝ^n × ℝ^n → ℝ` smooth (p. 115).
- `x(·)` is a `C^2` critical point of the action, so it solves the Euler–Lagrange equations (4).
- (8) `p(s) := D_vL(ẋ(s), x(s))` (text extraction reads `0 < s < t`).
- (9) For all `x, p ∈ ℝ^n` the equation `p = D_vL(v, x)` can be uniquely solved for `v` as a smooth function `v = v(p, x)`.
- Definition: `H(p, x) := p · v(p, x) − L(v(p, x), x)`.
- Theorem 2: `ẋ(s) = D_pH(p(s), x(s))`, `ṗ(s) = −D_xH(p(s), x(s))` for `0 < s < t` (as extracted), and `s ↦ H(p(s), x(s))` is constant.
- Quantifiers: for all `n`, `L`, `v` as in (9), `t > 0`, critical `x`; no constants.

## Note against source

The note states exactly these premises with `H` and `v` as given functions tied by hypotheses, `L ∈ C^2`, `v ∈ C^1`, everything on `(0,t)`, and adds explicit differentiability of `p` and of the partial maps of `H`, and `(d/ds) H(p, x) = 0`. All differences are disclosed. Restricting to `(0,t)` loses nothing of substance: `p` is only constrained where (8) holds, and constancy on `(0,t)` is constancy on `[0,t]` by continuity whenever `p` is the continuous momentum there.

## Lean against note

Challenge and `lean/PDEBase/Control/EulerLagrange.lean` (line 601) have identical signatures.

- `h_inv : ∀ p₀ q₀ w, p₀ = gradient (fun u => L (u, q₀)) w ↔ w = v (p₀, q₀)`: existence (right-to-left at `w = v(p₀,q₀)`) and uniqueness (left-to-right) of the solution of `p₀ = D_vL(w, q₀)`, i.e. (9).
- `hH_def`: the definition of `H` with the Euclidean inner product.
- `hx_el` uses `deriv` of the momentum on `(0,t)`. Since `L ∈ C^2` and `x` is `C^2` near each `s ∈ (0,t)`, the momentum is `C^1` there, so this `deriv` is genuine and the hypothesis is exactly (4), not a junk-weakened version.
- `hp_def` on the open set `(0,t)` fixes `p` on a neighbourhood of every `s`, so `deriv p s` in the conclusion is genuine (and the conclusion also asserts `DifferentiableAt ℝ p s`).
- The conclusion asserts differentiability of both partial maps of `H` before using their gradients, and `HasDerivAt (fun r => H (p r, x r)) 0 s`, then constancy on `(0,t)`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | dimension; `n = 0` trivial |
| `L`, `H : ℝ^n × ℝ^n → ℝ` | source | Lagrangian and Hamiltonian |
| `v : ℝ^n × ℝ^n → ℝ^n` | source | the inverse map of (9) |
| `hL : ContDiff ℝ 2 L` | ruled | plan.md section 14 (most general version, weakest hypotheses); source: smooth; sketch below |
| `hv : ContDiff ℝ 1 v` | ruled | plan.md section 14 as above; source: `v` smooth; sketch below |
| `h_inv` | source | (9), unique solvability of `p = D_vL(v, x)` |
| `hH_def` | source | definition of `H` |
| `t`, `ht : 0 < t` | source | time horizon |
| `x`, `p : ℝ → ℝ^n` | source | position and momentum |
| `hx_reg : ContDiffOn ℝ 2 x (Set.Icc 0 t)` | source | `x` is `C^2` |
| `hx_el` | source | (4) on `(0,t)` |
| `hp_def` | source | (8) |
| `s ∈ Set.Ioo 0 t`, `s₁`, `s₂` | source | range of (10) and of constancy |

Proof sketch for the weakened regularity: with `v ∈ C^1` and `L ∈ C^2`, `H(p,q) = ⟨p, v(p,q)⟩ − L(v(p,q), q)` is `C^1`, and by the chain rule `D_pH = v + (D_pv)^T (p − D_vL(v, q)) = v` and `D_qH = (D_qv)^T (p − D_vL(v, q)) − D_qL(v, q) = −D_qL(v, q)`, since `p = D_vL(v(p,q), q)` by `h_inv`. From `hp_def` and `h_inv`, `ẋ(s) = v(p(s), x(s)) = D_pH(p(s), x(s))`. The momentum is `C^1` on `(0,t)`, so `ṗ(s) = D_qL(ẋ(s), x(s)) = −D_qH(p(s), x(s))` by (4). The chain rule gives `(d/ds) H(p(s), x(s)) = D_pH·ṗ + D_qH·ẋ = 0`, and a function with zero derivative on the connected open set `(0,t)` is constant. Only these regularities are used, so the general statement is true; the declaration also compiles.

## Constants and witnesses

None; all conclusions are pointwise or equalities, matching the source.

## Vacuity

Satisfiable: `L(v,q) = ½|v|^2`, `v(p,q) = p`, `H(p,q) = ½|p|^2`, `x ≡ 0`, `p ≡ 0`, `t = 1`. No division, no `Classical.choose`, no project definitions.
