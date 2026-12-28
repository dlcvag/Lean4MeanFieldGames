# Fidelity audit: Heat-Regular-Function

Rechecked on 11 December 2026; the statement is unchanged. (Updated fingerprint `7e540c19e3d1a89c027db14e19f4b8ddfb9b7b2871dddf7ea5cc1e21e21fe8d0`; `git diff 5dec031f HEAD` confirms that only `"PDEBase.Parabolic.IsHeatRegular.mk"` was added to the note's `lean:` front-matter list, leaving the prose statement and `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean` unchanged and clearing the `.mk` coherence warning for `Heat-Regular-Function`.)

- **Note:** `Heat-Regular-Function` (`vault/PDEBase/Parabolic/Heat-Regular-Function.md`)
- **Lean declaration:** `PDEBase.Parabolic.IsHeatRegular`, `PDEBase.Parabolic.IsHeatRegular.mk` (`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:89-102`)
- **Challenge:** none (definition note)
- **Source:** Classical parabolic regularity class `C^2_1(\mathbb{R}^n \times (0, T]) \cap C(\mathbb{R}^n \times [0, T])` of L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3 (matching the six regularity hypotheses of `PDEBase.Parabolic.heat_cauchy_uniqueness`); moved unchanged to `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean` on 11 December 2026 (`docs/SPEC_CHANGES.md`).
- **Auditor:** `antigravity` (`antigravity-audit-1`)
- **Fingerprint:** `bcfb95bac87759d7aff66f97452ee2f180cfad0697612350c0d6f28919e839ba`

## Reconstructed premises from source

In Evans §2.3 (the Cauchy problem for the heat equation on `\mathbb{R}^n \times [0, T]` with `T > 0`), the classical parabolic regularity class `C^2_1(\mathbb{R}^n \times (0, T]) \cap C(\mathbb{R}^n \times [0, T])` consists of functions `u(x, t)` that are continuous on `\mathbb{R}^n \times [0, T]`, twice differentiable in `x` and once differentiable in `t` on `\mathbb{R}^n \times (0, T]` (with one-sided time derivative at `t = T`), and whose spatial derivatives `D_x u`, `D^2_x u` and time derivative `u_t` are jointly continuous on `\mathbb{R}^n \times (0, T]`. This is the exact regularity bundle used by `PDEBase.Parabolic.heat_cauchy_uniqueness` and by `IsClosedHJSolution`.

## Binder and hypothesis audit

Covers every parameter and all six fields of `IsHeatRegular`.

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | typing | Ambient spatial dimension of `EuclideanSpace ℝ (Fin n)`. |
| `(T : ℝ)` | source | Horizon `T` of the parabolic strip `\mathbb{R}^n \times [0, T]` (degenerate when `T \le 0`, documented in `## Behaviour`). |
| `(u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)` | source | Space-time function `u(x, t)` (space first, matching Evans §2.3 and `heat_cauchy_uniqueness`). |
| `x_smooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t))` (`IsHeatRegular` field) | source | Spatial `C^2` regularity on `\mathbb{R}^n` for each `t \in (0, T]`. |
| `t_smooth : ∀ x, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T)` (`IsHeatRegular` field) | source | Temporal `C^1` regularity on `(0, T]` (left-hand derivative at `t = T`) for each `x \in \mathbb{R}^n`. |
| `dx_cont : ∀ i : Fin n, ContinuousOn (fun p => fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) (Set.univ ×ˢ Ioc 0 T)` (`IsHeatRegular` field) | source | Joint continuity of spatial first partial derivatives `\partial_{x_i} u` on `\mathbb{R}^n \times (0, T]`. |
| `dxx_cont : ∀ i j : Fin n, ContinuousOn (fun p => fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (Set.univ ×ˢ Ioc 0 T)` (`IsHeatRegular` field) | source | Joint continuity of spatial second partial derivatives `\partial_{x_i x_j} u` on `\mathbb{R}^n \times (0, T]`. |
| `dt_cont : ContinuousOn (fun p => derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2) (Set.univ ×ˢ Ioc 0 T)` (`IsHeatRegular` field) | source | Joint continuity of the within-`(0, T]` time derivative `u_t` on `\mathbb{R}^n \times (0, T]`. |
| `cont : ContinuousOn u (Set.univ ×ˢ Icc 0 T)` (`IsHeatRegular` field) | source | Joint continuity of `u` up to the initial slice `t = 0` on `\mathbb{R}^n \times [0, T]`. |

## Definition audit (five required verdicts)

1. **Body:**
   - Captures all six regularity conditions of `C^2_1(\mathbb{R}^n \times (0, T]) \cap C(\mathbb{R}^n \times [0, T])` verbatim, matching the six hypotheses of `PDEBase.Parabolic.heat_cauchy_uniqueness`.
   - For `T > 0`, `Ioc 0 T` satisfies `UniqueDiffOn`, so `t_smooth` ensures `derivWithin (fun s => u (x, s)) (Ioc 0 T) t` is the genuine two-sided derivative on `(0, T)` and the genuine left-hand derivative at `t = T`. Likewise `x_smooth` ensures the spatial first and second `fderiv` calls in `dx_cont` and `dxx_cont` are genuine Fréchet derivatives throughout `\mathbb{R}^n \times (0, T]`.
   - For `T \le 0`, `Ioc 0 T` is empty, so fields 1–5 are vacuous and `cont` reduces to continuity at `t = 0` (when `T = 0`) or is vacuous (when `T < 0`); this degenerate regime is explicitly documented in `## Behaviour` and excluded by `0 < T` in every consumer theorem.
   - **Verdict on body:** Sound.

2. **Carrier / type:**
   - `IsHeatRegular : {n : ℕ} → ℝ → (EuclideanSpace ℝ (Fin n) × ℝ → ℝ) → Prop`.
   - Clean `Prop` structure on space-first functions `(x, t) \mapsto u(x, t)` matching `Heat-Cauchy-Uniqueness`.
   - **Verdict on carrier / type:** Sound.

3. **Representative independence:**
   - No quotient is involved, and because `t_smooth` and `dt_cont` use `ContDiffOn` and `derivWithin` on `Ioc 0 T` while `cont` uses `ContinuousOn` on `Set.univ ×ˢ Icc 0 T`, the predicate depends strictly on the values of `u` on `\mathbb{R}^n \times [0, T]` and is completely independent of how `u` is extended outside `[0, T]`.
   - **Verdict on representative independence:** Sound.

4. **Characterization of the source:**
   - Characterizes the standard classical parabolic regularity class `C^2_1(\mathbb{R}^n \times (0, T]) \cap C(\mathbb{R}^n \times [0, T])` of Evans §2.3 for `T > 0` (with equivalence of coordinate-partial continuity and full `D_x u`, `D^2_x u` continuity on finite-dimensional `\mathbb{R}^n`), and matches `vault/PDEBase/Parabolic/Heat-Regular-Function.md` (`## Statement`, items 1–5) clause for clause.
   - **Verdict on characterization:** Sound.

5. **Arbitrary choices and junk values:**
   - None. For `T > 0`, `x_smooth` and `t_smooth` guarantee every derivative evaluated in `dx_cont`, `dxx_cont`, and `dt_cont` is genuine; for `T \le 0`, `Set.univ ×ˢ Ioc 0 T` is empty so no derivative is evaluated. No `Classical.choose`, integral, division, or `sSup`/`sInf` appears.
   - **Verdict on arbitrary choices / junk values:** Sound.

## Mechanical warnings from `mfg.py coherence`

`mfg.py coherence` reports 1 `.mk` constructor notice for `Heat-Regular-Function`:
- `its statement depends on PDEBase.Parabolic.IsHeatRegular.mk, which has no note`

This refers solely to Lean's auto-generated constructor of the `IsHeatRegular` structure defined by this note; it is not a zero-argument `Prop` or unproved theorem in disguise.

Verdict: PASS
