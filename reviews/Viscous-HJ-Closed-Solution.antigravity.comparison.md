# Fidelity audit: Viscous-HJ-Closed-Solution

Rechecked on 13 December 2026 against fingerprint `2970f5c9af623395ce74cb79b8d012e526ebad78e0e6817a0c6fde508626da22`: `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean` is unchanged since `435770f8`, and `vault/PDEBase/Parabolic/Viscous-HJ-Closed-Solution.md` only clarified Lean's totalized `fderiv` convention for standalone `dx1`/`dx2` (line 14) and tightened the `## Behaviour` examples for `ε < 0`, `λ ≠ 0`, `T ≥ 0`, and `u ≡ 0` (line 34). Every binder row and all five definition verdicts remain PASS.

- **Note:** `Viscous-HJ-Closed-Solution` (`vault/PDEBase/Parabolic/Viscous-HJ-Closed-Solution.md`)
- **Lean declarations:** `PDEBase.Parabolic.dx1`, `PDEBase.Parabolic.dx2`, `PDEBase.Parabolic.IsClosedHJSolution`, `PDEBase.Parabolic.IsClosedHJSolution.mk` (`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:78-119`)
- **Challenge:** none (definition note)
- **Source:** H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `\eqref{Lec7-Cvarepsilon}` (`chapter1-HJ.tex`, lines 1266–1271 and line 1295), extended with the zeroth-order term `\lambda u` per the owner's decision of 7 December 2026 (`docs/TRAN2021_PLAN.md`, section 16); moved unchanged to `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean` on 11 December 2026 (`docs/SPEC_CHANGES.md`).
- **Auditor:** `antigravity` (`antigravity-audit-1`)
- **Fingerprint:** `2970f5c9af623395ce74cb79b8d012e526ebad78e0e6817a0c6fde508626da22` (earlier audits at `4311eec4`: `d0892faed09d3b482830cddacae47e80075a8110cd90215e0fc6f85ef9cd3d0b`, at `435770f8`: `834a67abe380575864974eb6f87cc5d3e75af1253c24fb5476c62078de78cdf6`)

## Reconstructed premises from source

In Section 1.6 of Tran (2021) (`\eqref{Lec7-Cvarepsilon}`, `chapter1-HJ.tex`, lines 1266–1271), the viscous Hamilton–Jacobi Cauchy problem is
`u_t^\varepsilon + H(x, Du^\varepsilon) = \varepsilon \Delta u^\varepsilon` in `\mathbb{R}^n \times (0, \infty)`.
Tran leaves the precise finite-horizon classical function space implicit ("smooth enough", line 1295). By the owner's decisions of 29 November 2026 (`docs/TRAN2021_PLAN.md`, section 14: construct solutions from scratch via Duhamel's formula) and 7 December 2026 (`docs/TRAN2021_PLAN.md`, section 16: add a zeroth-order term `\lambda u`, with `\lambda = 0` recovering the book's Cauchy problem and `\lambda = 1` generating the static solution as `t \to \infty`), the library defines the finite-horizon closed classical solution class on `\mathbb{R}^n \times [0, T']`: functions `u` having `IsHeatRegular T' u`, `C^2` in space up to `t = 0`, satisfying `u_t - \varepsilon \Delta u + \lambda u + H(x, \nabla u) = 0` on `\mathbb{R}^n \times (0, T')`, with `u`, `D_x u`, and `D^2_x u` continuous and bounded by `A_0, A_1, A_2` on `\mathbb{R}^n \times [0, T']`.

## Binder and hypothesis audit

Covers every parameter of `dx1`, `dx2`, and `IsClosedHJSolution`, and all eight fields of `IsClosedHJSolution` (with the six fields of `IsHeatRegular` audited in `Heat-Regular-Function`).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` (`dx1`, `dx2`, `IsClosedHJSolution`) | typing | Ambient spatial dimension of `Eucl n = EuclideanSpace ℝ (Fin n)`. |
| `(w : Eucl n × ℝ → ℝ)`, `(x : Eucl n)`, `(t : ℝ)` (`dx1`, `dx2`) | typing | Space-time function and evaluation point for spatial slice derivatives `D_x w(x, t)` and `D^2_x w(x, t)`. |
| `(ε : ℝ)` (`IsClosedHJSolution`) | source | Viscosity coefficient `\varepsilon` in `u_t + \lambda u + H(x, Du) = \varepsilon \Delta u` (`\eqref{Lec7-Cvarepsilon}`). |
| `(lam : ℝ)` (`IsClosedHJSolution`) | ruled (docs/TRAN2021_PLAN.md, section 16, decision of 7 December 2026) | Zeroth-order damping coefficient `\lambda` added to unify the Cauchy (`\lambda = 0`) and static (`\lambda = 1`, `t \to \infty`) viscous equations. |
| `(H : Eucl n → Eucl n → ℝ)` (`IsClosedHJSolution`) | source | Hamiltonian `H(x, p)` in `\eqref{Lec7-Cvarepsilon}`. |
| `(T' : ℝ)` (`IsClosedHJSolution`) | source | Finite time horizon `T'` of the strip `\mathbb{R}^n \times [0, T']`. |
| `(u : Eucl n × ℝ → ℝ)` (`IsClosedHJSolution`) | source | Candidate solution `u(x, t)` (space first). |
| `(A0 A1 A2 : ℝ)` (`IsClosedHJSolution`) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) | Uniform bounds on `u`, `D_x u`, `D^2_x u` on `\mathbb{R}^n \times [0, T']` for the Duhamel contraction construction. |
| `heat : IsHeatRegular T' u` (`IsClosedHJSolution` field) | source | Classical parabolic regularity `C^2_1(\mathbb{R}^n \times (0, T']) \cap C(\mathbb{R}^n \times [0, T'])` (six fields: `x_smooth`, `t_smooth`, `dx_cont`, `dxx_cont`, `dt_cont`, `cont`). |
| `smooth : ∀ t ∈ Icc 0 T', ContDiff ℝ 2 (fun x => u (x, t))` (`IsClosedHJSolution` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) | Spatial `C^2` regularity up to `t = 0` for the Duhamel contraction space. |
| `eq : ∀ p ∈ univ ×ˢ Ioo 0 T', deriv (fun s => u (p.1, s)) p.2 - ε * ∑ i, fderiv (fderiv (fun y => u (y, p.2))) p.1 (e_i) (e_i) + lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0` (`IsClosedHJSolution` field) | source | Pointwise PDE `u_t + \lambda u + H(x, Du) = \varepsilon \Delta u` on `\mathbb{R}^n \times (0, T')`. |
| `dx1_cont : ContinuousOn (fun p => dx1 u p.1 p.2) (univ ×ˢ Icc 0 T')` (`IsClosedHJSolution` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) | Continuity of `D_x u` on `\mathbb{R}^n \times [0, T']` up to `t = 0`. |
| `dx2_cont : ContinuousOn (fun p => dx2 u p.1 p.2) (univ ×ˢ Icc 0 T')` (`IsClosedHJSolution` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) | Continuity of `D^2_x u` on `\mathbb{R}^n \times [0, T']` up to `t = 0`. |
| `bound0 : ∀ x, ∀ t ∈ Icc 0 T', ‖u (x, t)‖ ≤ A0` (`IsClosedHJSolution` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) | Uniform bound on `u` on `\mathbb{R}^n \times [0, T']`. |
| `bound1 : ∀ x, ∀ t ∈ Icc 0 T', ‖dx1 u x t‖ ≤ A1` (`IsClosedHJSolution` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) | Uniform bound on `D_x u` on `\mathbb{R}^n \times [0, T']`. |
| `bound2 : ∀ x, ∀ t ∈ Icc 0 T', ‖dx2 u x t‖ ≤ A2` (`IsClosedHJSolution` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) | Uniform bound on `D^2_x u` on `\mathbb{R}^n \times [0, T']`. |

## Definition audit (five required verdicts)

1. **Body:**
   - `dx1 w x t` and `dx2 w x t` are the first and second spatial Fréchet derivatives of the slice `y ↦ w (y, t)` at `x`.
   - `IsClosedHJSolution ε lam H T' u A0 A1 A2` bundles `IsHeatRegular T' u`, `C^2` spatial regularity on `Icc 0 T'`, the exact PDE `u_t - \varepsilon \Delta u + \lambda u + H(x, \nabla u) = 0` on `\mathbb{R}^n \times (0, T')`, joint continuity of `dx1` and `dx2` on `\mathbb{R}^n \times [0, T']`, and uniform bounds `(A0, A1, A2)` on `\mathbb{R}^n \times [0, T']`.
   - For `T' > 0`, `Ioo 0 T'` is an open subset of `Ioc 0 T'`, so `heat.t_smooth` guarantees `deriv (fun s => u (p.1, s)) p.2` is a genuine two-sided time derivative at every `p ∈ univ ×ˢ Ioo 0 T'`, and `smooth` guarantees every spatial derivative (`dx1`, `dx2`, `gradient`, and the Hessian trace) is genuine throughout `\mathbb{R}^n \times [0, T']`. For `T' \ge 0`, evaluating at `(0, 0)` forces `0 \le A_0, A_1, A_2`. (For `T' \le 0`, `Ioo 0 T'` is empty; every consumer assumes `0 < T'`.)
   - **Verdict on body:** Sound.

2. **Carrier / type:**
   - `dx1 : {n : ℕ} → (Eucl n × ℝ → ℝ) → Eucl n → ℝ → (Eucl n →L[ℝ] ℝ)`,
   - `dx2 : {n : ℕ} → (Eucl n × ℝ → ℝ) → Eucl n → ℝ → (Eucl n →L[ℝ] Eucl n →L[ℝ] ℝ)`,
   - `IsClosedHJSolution : {n : ℕ} → ℝ → ℝ → (Eucl n → Eucl n → ℝ) → ℝ → (Eucl n × ℝ → ℝ) → ℝ → ℝ → ℝ → Prop`.
   - Clean, appropriately typed specification definitions.
   - **Verdict on carrier / type:** Sound.

3. **Representative independence:**
   - No quotient is involved. Every field of `IsClosedHJSolution` (`heat`, `smooth`, `eq` on open `Ioo 0 T'`, `dx1_cont`, `dx2_cont`, and `bound0..2` on `Icc 0 T'`) depends strictly on the values of `u` on `\mathbb{R}^n \times [0, T']` and is completely invariant under modifying `u` outside `[0, T']`.
   - **Verdict on representative independence:** Sound.

4. **Characterization of the source:**
   - Characterizes the finite-horizon classical solution class of `u_t + \lambda u + H(x, Du) = \varepsilon \Delta u` on `\mathbb{R}^n \times [0, T']` with `u`, `Du`, `D^2 u` continuous and bounded up to `t = 0` (matching the Duhamel construction of `docs/TRAN2021_PLAN.md` §§14, 16 and specializing to Tran's `\eqref{Lec7-Cvarepsilon}` at `\lambda = 0`). Matches `vault/PDEBase/Parabolic/Viscous-HJ-Closed-Solution.md` (`## Statement`, items 1–5) clause for clause.
   - **Verdict on characterization:** Sound.

5. **Arbitrary choices and junk values:**
   - Standalone `dx1` and `dx2` use Mathlib's totalized `fderiv` (returning `0` on non-differentiable slices, standard for differential operators). Inside `IsClosedHJSolution`, `smooth` and `heat.t_smooth` guarantee every derivative in `eq`, `dx1_cont`, `dx2_cont`, `bound1`, and `bound2` is a genuine Fréchet or real derivative, so no junk value can satisfy the PDE or bounds. No `Classical.choose`, integral, division, or `sSup`/`sInf` occurs.
   - **Verdict on arbitrary choices / junk values:** Sound.

## Mechanical warnings from `mfg.py coherence`

`mfg.py coherence` reports `1371 notes, 0 problems` with zero warnings and no zero-argument `Prop` in the closure of `Viscous-HJ-Closed-Solution`.

Verdict: PASS
