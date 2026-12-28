Verdict: PASS

# Audit Comparison: Heat-Classical-Solution-Interval

Rechecked on 4 December 2026; the statement is unchanged. (The Lean definition is unchanged; the note now explicitly documents the nondegenerate case, degenerate parameter cases, and the open-time-interval equation convention.)
Revised on 4 December 2026 after `c2` was replaced by `cont` (1 December 2026, `docs/SPEC_CHANGES.md`).

- **Note:** `vault/PDEBase/Parabolic/Heat-Classical-Solution-Interval.md`
- **Lean declarations:** `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution` (and `.mk`, `.value`, `.dx`, `.dxx`, `.dt`, in `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `7475365de5a1c5dddf7177891c2a2609c018d83d4535077f107b49886d5349f2`
- **Source:** Evans (2010), *Partial Differential Equations*, 2nd ed., §2.3.4, p. 63.

## Source Reconstruction

In Evans (2010), §2.3.4 (p. 63), a classical solution of the heat equation $u_t - \Delta u = f$ on a bounded parabolic cylinder $U_T = U \times (0, T]$ belongs to $C^2_1(\overline{U}_T)$ (twice continuously differentiable in space and once in time on $U_T$, with continuous extensions of $u, u_x, u_{xx}, u_t$ to $\overline{U}_T$) and satisfies $u_t - \Delta u = f$ on $U_T$. On a 1D interval $U = (a, b)$, this means $u, u_x, u_{xx}, u_t$ are continuous on $[0, T] \times [a, b]$ and satisfy $u_t - u_{xx} = f$ on $(0, T) \times (a, b)$, with no second time derivative or mixed derivative required.

## Definition Verdicts

1. **Body:** `ClassicalSolution a b T f` bundles four functions `value, dx, dxx, dt : ℝ → ℝ → ℝ` with `ContinuousOn` for all four on `[0, T] × [a, b]` (`cont`, `dx_cont`, `dxx_cont`, `dt_cont`), `HasDerivAt` relations on slice interiors (`has_dx`, `has_dxx`, `has_dt`), and the PDE `dt t x - dxx t x = f t x` on `(0, T) × (a, b)`. **PASS.**
2. **Carrier / type:** Structure `ClassicalSolution (a b T : ℝ) (f : ℝ → ℝ → ℝ) : Type` recording the solution `value` together with its continuous partial derivative witnesses `dx`, `dxx`, `dt`. **PASS.**
3. **Well-definedness independent of representatives:** Operates directly on functions `ℝ → ℝ → ℝ`; on nondegenerate rectangles (`a < b`, `0 < T`), `dx`, `dxx`, `dt` are uniquely determined on `[0, T] × [a, b]` by `has_dx`, `has_dxx`, `has_dt` and continuity up to the boundary. **PASS.**
4. **Characterization vs. mere consistency:** Characterizes Evans's exact $C^2_1(\overline{U}_T)$ classical solutions of the 1D heat equation on $[0, T] \times [a, b]$ (no longer requiring joint $C^2$ regularity). Compared to Evans's general bounded domain $U \subseteq \mathbb{R}^n$, this restricts to $n = 1$, $U = (a, b)$; the title, Statement, and Fidelity all state this restriction explicitly, satisfying the restricted-statement ruling (`decided 22 November 2026 in plan.md section 7`). **PASS.**
5. **Arbitrary choice / junk values:** None. All derivative relations use `HasDerivAt` rather than totalized `deriv` or `fderiv`, so no junk 0 derivative values can arise, and no `Classical.choose` is used. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match for the structure and all of its fields. Statement and Fidelity accurately describe time-first coordinates, `ContinuousOn` for `u, u_x, u_xx, u_t` (Evans's $C^2_1$), slice-interior `HasDerivAt`, and the 1 December 2026 removal of `c2` logged in `docs/SPEC_CHANGES.md`.
- **Coherence:** No coherence warnings for `Heat-Classical-Solution-Interval`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(a b : ℝ)` | `ruled` | Endpoints of the 1D spatial interval $[a, b]$ restricting Evans's general domain $U \subseteq \mathbb{R}^n$ (decided 22 November 2026 in `plan.md` section 7). |
| `(T : ℝ)` | `source` | Time horizon $T$ of the parabolic cylinder in Evans §2.3.4. |
| `(f : ℝ → ℝ → ℝ)` | `source` | Right-hand side forcing function $f(t, x)$ of $u_t - u_{xx} = f$ in Evans §2.3.4. |
| `value : ℝ → ℝ → ℝ` | `source` | Solution function $u(t, x)$ in Evans §2.3.4. |
| `dx : ℝ → ℝ → ℝ` | `source` | First spatial partial derivative $u_x(t, x)$. |
| `dxx : ℝ → ℝ → ℝ` | `source` | Second spatial partial derivative $u_{xx}(t, x)$. |
| `dt : ℝ → ℝ → ℝ` | `source` | Time partial derivative $u_t(t, x)$. |
| `cont : ContinuousOn (Function.uncurry value) (Icc 0 T ×ˢ Icc a b)` | `source` | Continuity of $u$ on $\overline{U}_T = [0, T] \times [a, b]$ in Evans's $C^2_1(\overline{U}_T)$. |
| `dx_cont : ContinuousOn (Function.uncurry dx) (Icc 0 T ×ˢ Icc a b)` | `source` | Continuity of $u_x$ up to the boundary in $C^2_1(\overline{U}_T)$. |
| `dxx_cont : ContinuousOn (Function.uncurry dxx) (Icc 0 T ×ˢ Icc a b)` | `source` | Continuity of $u_{xx}$ up to the boundary in $C^2_1(\overline{U}_T)$. |
| `dt_cont : ContinuousOn (Function.uncurry dt) (Icc 0 T ×ˢ Icc a b)` | `source` | Continuity of $u_t$ up to the boundary in $C^2_1(\overline{U}_T)$. |
| `has_dx : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo a b, HasDerivAt (value t) (dx t x) x` | `source` | Identifies `dx` as the classical spatial derivative $\partial_x u$ on $(a, b)$. |
| `has_dxx : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo a b, HasDerivAt (dx t) (dxx t x) x` | `source` | Identifies `dxx` as the classical second spatial derivative $\partial_{xx} u$ on $(a, b)$. |
| `has_dt : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc a b, HasDerivAt (fun s => value s x) (dt t x) t` | `source` | Identifies `dt` as the classical time derivative $\partial_t u$ on $(0, T)$. |
| `equation : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, dt t x - dxx t x = f t x` | `source` | Heat equation $u_t - u_{xx} = f$ on $(0, T) \times (a, b)$ in Evans §2.3.4. |
