# Fidelity audit: Viscous-HJ-Bounded-Classical-Solution

Rechecked on 12 December 2026; the statement is unchanged. (Updated fingerprint `d32b62a766f6b21d00face4c9f07ca1b4946107da0c982c378caf85d8913e25c`; `git diff 1909c9e8 HEAD` confirms that only the auto-generated constructor `"PDEBase.Parabolic.IsViscousHJSolutionL.mk"` was added to the `lean:` list of `vault/PDEBase/Parabolic/Viscous-HJ-Bounded-Classical-Solution.md`, leaving the mathematical statement and Lean definitions unchanged.)

- **Note:** `Viscous-HJ-Bounded-Classical-Solution` (`vault/PDEBase/Parabolic/Viscous-HJ-Bounded-Classical-Solution.md`)
- **Lean declaration:** `PDEBase.Parabolic.IsViscousHJSolutionL` (`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:132-144`)
- **Challenge:** none (definition note)
- **Source:** H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `\eqref{Lec7-Cvarepsilon}` (`chapter1-HJ.tex`, lines 1266–1271 and line 1295), extended with the zeroth-order term `\lambda u` per the owner's decision of 7 December 2026 (`docs/TRAN2021_PLAN.md`, section 16); moved unchanged to `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean` on 11 December 2026 (`docs/SPEC_CHANGES.md`).
- **Auditor:** `antigravity` (`antigravity-audit-1`)
- **Fingerprint:** `ab1c57460129b53628af25e4f07276ed97217d24fd5e2e14555b5829bdf6ba73`

## Reconstructed premises from source

In Section 1.6 of Tran (2021) (`\eqref{Lec7-Cvarepsilon}`, `chapter1-HJ.tex`, lines 1266–1271 and 1295), the viscous Cauchy problem
`u_t^\varepsilon + H(x, Du^\varepsilon) = \varepsilon \Delta u^\varepsilon` in `\mathbb{R}^n \times (0, \infty)`
has a unique classical solution with bounded gradient (quoted from the literature without naming a minimal function space). Under the owner's decisions of 29 November 2026 (`docs/TRAN2021_PLAN.md`, section 14: whole-space parabolic comparison principle and proved existence/uniqueness) and 7 December 2026 (`docs/TRAN2021_PLAN.md`, section 16: add `\lambda u`, with `\lambda = 0` recovering the book's Cauchy problem), `IsViscousHJSolutionL` defines the broad uniqueness class on `\mathbb{R}^n \times [0, T]`: functions `u` that are `C^2` in `x` and `C^1` in `t` on `\mathbb{R}^n \times (0, T]`, continuous and bounded on `\mathbb{R}^n \times [0, T]`, have bounded spatial gradient on `\mathbb{R}^n \times (0, T]`, and satisfy `u_t - \varepsilon \Delta u + \lambda u + H(x, \nabla u) = 0` on `\mathbb{R}^n \times (0, T]` (with one-sided time derivative at `t = T`).

## Binder and hypothesis audit

Covers every parameter and all six fields of `IsViscousHJSolutionL`.

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | typing | Ambient spatial dimension of `Eucl n = EuclideanSpace ℝ (Fin n)`. |
| `(ε : ℝ)` | source | Viscosity coefficient `\varepsilon` in `\eqref{Lec7-Cvarepsilon}`. |
| `(lam : ℝ)` | ruled (docs/TRAN2021_PLAN.md, section 16, decision of 7 December 2026) | Zeroth-order damping coefficient `\lambda` unifying the Cauchy (`\lambda = 0`) and static (`\lambda = 1`, `t \to \infty`) viscous equations. |
| `(H : Eucl n → Eucl n → ℝ)` | source | Hamiltonian `H(x, p)` in `\eqref{Lec7-Cvarepsilon}`. |
| `(T : ℝ)` | source | Finite time horizon `T` of the strip `\mathbb{R}^n \times [0, T]`. |
| `(u : Eucl n × ℝ → ℝ)` | source | Candidate solution `u(x, t)` (space first). |
| `x_smooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t))` (`IsViscousHJSolutionL` field) | source | Spatial `C^2` regularity on `\mathbb{R}^n` for each `t \in (0, T]`. |
| `t_smooth : ∀ x, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T)` (`IsViscousHJSolutionL` field) | source | Temporal `C^1` regularity on `(0, T]` (left-hand derivative at `t = T`) for each `x \in \mathbb{R}^n`. |
| `cont : ContinuousOn u (univ ×ˢ Icc 0 T)` (`IsViscousHJSolutionL` field) | source | Joint continuity of `u` on `\mathbb{R}^n \times [0, T]` up to `t = 0`. |
| `bdd : ∃ C : ℝ, ∀ p ∈ univ ×ˢ Icc 0 T, \lvert u p \rvert ≤ C` (`IsViscousHJSolutionL` field) | source | Uniform bound on `u` over `\mathbb{R}^n \times [0, T]` for whole-space parabolic comparison. |
| `grad_bdd : ∃ G : ℝ, ∀ p ∈ univ ×ˢ Ioc 0 T, ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G` (`IsViscousHJSolutionL` field) | source | Uniform bound on `Du` over `\mathbb{R}^n \times (0, T]` (matching line 1295 of `chapter1-HJ.tex`). |
| `eq : ∀ p ∈ univ ×ˢ Ioc 0 T, derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 - ε * ∑ i, fderiv (fderiv (fun y => u (y, p.2))) p.1 (e_i) (e_i) + lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0` (`IsViscousHJSolutionL` field) | source | Pointwise PDE `u_t + \lambda u + H(x, Du) = \varepsilon \Delta u` on `\mathbb{R}^n \times (0, T]` (one-sided time derivative at `t = T`). |

## Definition audit (five required verdicts)

1. **Body:**
   - Captures all six requirements of a bounded classical solution with bounded gradient on `\mathbb{R}^n \times [0, T]`, without imposing boundedness of `D^2 u`, `C^2` regularity at `t = 0`, or joint continuity of derivatives — keeping the uniqueness class genuinely broad relative to `IsClosedHJSolution`.
   - For `T > 0`, `Ioc 0 T` satisfies `UniqueDiffOn`, so `t_smooth` guarantees `derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2` is the genuine two-sided time derivative on `(0, T)` and the genuine left-hand derivative at `t = T`, while `x_smooth` guarantees `gradient` and the second `fderiv` in `grad_bdd` and `eq` are genuine Fréchet derivatives throughout `\mathbb{R}^n \times (0, T]`. (For `T \le 0`, `Ioc 0 T` is empty; every consumer theorem quantifies over `0 < T`.)
   - **Verdict on body:** Sound.

2. **Carrier / type:**
   - `IsViscousHJSolutionL : {n : ℕ} → ℝ → ℝ → (Eucl n → Eucl n → ℝ) → ℝ → (Eucl n × ℝ → ℝ) → Prop`.
   - Clean `Prop` structure on space-first functions matching `IsClosedHJSolution` and `IsGlobalHJSolution`.
   - **Verdict on carrier / type:** Sound.

3. **Representative independence:**
   - No quotient is involved. Because `t_smooth` and `eq` use `ContDiffOn` and `derivWithin` strictly within `Ioc 0 T`, and `cont`/`bdd` use `Icc 0 T`, the predicate depends strictly on the values of `u` on `\mathbb{R}^n \times [0, T]` and is invariant under modifying `u` outside `[0, T]`.
   - **Verdict on representative independence:** Sound.

4. **Characterization of the source:**
   - Characterizes the bounded classical solution class with bounded gradient for `u_t + \lambda u + H(x, Du) = \varepsilon \Delta u` on `\mathbb{R}^n \times [0, T]` (specializing to Tran `\eqref{Lec7-Cvarepsilon}` at `\lambda = 0`, matching `docs/TRAN2021_PLAN.md` §§14, 16). Matches `vault/PDEBase/Parabolic/Viscous-HJ-Bounded-Classical-Solution.md` (`## Statement`, items 1–6) clause for clause.
   - **Verdict on characterization:** Sound.

5. **Arbitrary choices and junk values:**
   - None. For `T > 0`, `x_smooth` and `t_smooth` ensure every derivative evaluated in `grad_bdd` and `eq` is genuine; for `T \le 0`, `univ ×ˢ Ioc 0 T` is empty so no derivative is evaluated. No `Classical.choose`, integral, division, or `sSup`/`sInf` occurs.
   - **Verdict on arbitrary choices / junk values:** Sound.

## Mechanical warnings from `mfg.py coherence`

Adding `PDEBase.Parabolic.IsViscousHJSolutionL.mk` to `lean:` cleared the earlier `.mk` constructor notice; `mfg.py coherence` now reports `1160 notes, 0 problems`, and there is no zero-argument `Prop` in its closure.

Verdict: PASS
