# Fidelity Audit: `Viscous-HJ-Bernstein-Gradient-Bound`

Verdict: PASS

## Source compared

- Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter1-HJ.tex`: viscous Cauchy problem `\eqref{Lec7-Cvarepsilon}` (lines 1266–1271), hypotheses `\eqref{Lec7-u-0}`–`\eqref{Lec7-coercivity of H}` (lines 1283–1293), Theorem 1.25 (`thm: gradient bounds by Bernstein`, lines 1297–1304, proof lines 1306–1394, Remarks lines 1396–1413).
- Recorded owner rulings consulted: `docs/TRAN2021_PLAN.md` Section 14 (29 November 2026: existence proved rather than assumed; 30 November 2026, alternative 3: `H ∈ C³` with bounded derivatives on `ℝⁿ × B(0, R)` until Hölder theory is added) and Section 16 (7 December 2026: Theorem 1.25 stated for `ε < 1/n`, with zeroth-order parameter `λ = 0`); `docs/SPEC_CHANGES.md` (11 December 2026, `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean`).
- Misprints file checked: `paper_registry/misprints/Tran2021.md` (row 29 records the misprint in the range of `ε`, read as `ε < 1/n`).

## Formal declarations inspected

- Challenge & solution signature: `PDEBase.Parabolic.tran_theorem_1_25` in `Challenges/PDEBase/Parabolic/ViscousHJCauchyExistence.lean` (lines 42–52) and `Challenges/PDEBase/Parabolic/ViscousHJCauchyExistence.json` (permitted axioms: `propext`, `Quot.sound`, `Classical.choice`).
- Trusted specifications: `Eucl`, `hamF`, `IsBoundedHamiltonian`, `hjPhi`, `IsCoercivePhi`, `InitialDatum`, `dx1`, `dx2`, `IsHeatRegular`, `IsClosedHJSolution`, `IsGlobalHJSolution`, `IsViscousHJSolutionL` in `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean`.
- Vault note: `vault/PDEBase/Parabolic/Viscous-HJ-Bernstein-Gradient-Bound.md`.

## Premises reconstructed from the source

Tran's Theorem 1.25 considers the viscous Hamilton–Jacobi Cauchy problem
$$
u_t^\varepsilon + H(x, Du^\varepsilon) = \varepsilon \Delta u^\varepsilon \quad \text{in } \mathbb{R}^n \times (0, \infty), \qquad u^\varepsilon(x, 0) = u_0(x) \quad \text{on } \mathbb{R}^n,
$$
under the assumptions:
1. Spatial dimension $n \ge 1$ (standing in Chapter 1, used explicitly in $\varepsilon/n > \varepsilon^2$ at line 1356).
2. $u_0 \in C^2(\mathbb{R}^n)$ with $\lVert u_0 \rVert_{C^2(\mathbb{R}^n)} < \infty$ (lines 1283–1285).
3. $H \in C^2(\mathbb{R}^n \times \mathbb{R}^n)$ with $H, D_p H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for every $R > 0$ (lines 1288–1290), upgraded to $H \in C^3$ with derivatives up to order $3$ bounded on $\mathbb{R}^n \times \overline{B}(0, R)$ by the owner's 30 November 2026 ruling (`docs/TRAN2021_PLAN.md`, section 14).
4. Bernstein coercivity: $\lim_{\lvert p \rvert \to \infty} \inf_{x \in \mathbb{R}^n} (\tfrac{1}{2} H(x, p)^2 + D_x H(x, p) \cdot p) = +\infty$ (line 1291).
5. Viscosity parameter $\varepsilon$ with $0 < \varepsilon < 1/n$ (owner's 7 December 2026 ruling in `docs/TRAN2021_PLAN.md`, section 16; `paper_registry/misprints/Tran2021.md`, row 29).

Conclusion: Existence and uniqueness of the classical solution $u^\varepsilon$ (proved rather than assumed, per the owner's 29 November 2026 ruling in `docs/TRAN2021_PLAN.md`, section 14), and existence of a constant $C \ge 0$ depending only on $(n, H, u_0)$ (independent of $\varepsilon$) such that $\lvert u_t^\varepsilon(x, t) \rvert + \lvert Du^\varepsilon(x, t) \rvert \le C$ for all $x \in \mathbb{R}^n$ and $t > 0$.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`chapter1-HJ.tex`, line 1268). |
| `(hn : 0 < n)` | standing | Positive spatial dimension $n \ge 1$, implicit throughout Chapter 1 and required by $\varepsilon < 1/n$ at line 1356. |
| `{H : Eucl n → Eucl n → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$ (line 1268). |
| `hH.contDiff : ContDiff ℝ 3 (hamF H)` (`IsBoundedHamiltonian 3` field) | ruled (docs/TRAN2021_PLAN.md, section 14, 30 November 2026) | Strengthens $H \in C^2$ (line 1289) to $H \in C^3$ per the owner's alternative 3 decision until Hölder/Schauder regularity is built. |
| `hH.bounded : ∀ R, ∃ C, ∀ x p, ‖p‖ ≤ R → ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (hamF H) (x, p)‖ ≤ C` (`IsBoundedHamiltonian 3` field) | ruled (docs/TRAN2021_PLAN.md, section 14, 30 November 2026) | Strengthens $H, D_p H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ (line 1290) to bounded derivatives up to order 3 on $\mathbb{R}^n \times \overline{B}(0, R)$ per the owner's alternative 3 decision. |
| `(hΦ : IsCoercivePhi H)` | source | Exact formalization of `\eqref{Lec7-coercivity of H}` (line 1291): `hjPhi H x p = 1/2 * H x p ^ 2 + fderiv ℝ (hamF H) (x, p) (p, 0)` tends to $+\infty$ as `‖p‖ → ∞` uniformly in `x`. |
| `{u₀ : Eucl n → ℝ}` | source | Initial datum $u_0 : \mathbb{R}^n \to \mathbb{R}$ (line 1269). |
| `{A0 A1 A2 : ℝ}` | source | Explicit bounds on $u_0$, $Du_0$, $D^2 u_0$ expressing $\lVert u_0 \rVert_{C^2(\mathbb{R}^n)} < \infty$ (line 1284). |
| `hu₀.contDiff : ContDiff ℝ 2 u₀` (`InitialDatum` field) | source | $u_0 \in C^2(\mathbb{R}^n)$ (`\eqref{Lec7-u-0}`, line 1284). |
| `hu₀.bound0 : ∀ y, ‖u₀ y‖ ≤ A0` (`InitialDatum` field) | source | Uniform bound on $u_0$ (`\eqref{Lec7-u-0}`, line 1284). |
| `hu₀.bound1 : ∀ y, ‖fderiv ℝ u₀ y‖ ≤ A1` (`InitialDatum` field) | source | Uniform bound on $Du_0$ (`\eqref{Lec7-u-0}`, line 1284). |
| `hu₀.bound2 : ∀ y, ‖fderiv ℝ (fderiv ℝ u₀) y‖ ≤ A2` (`InitialDatum` field) | source | Uniform bound on $D^2 u_0$ (`\eqref{Lec7-u-0}`, line 1284). |
| `ε : ℝ`, `0 < ε` (in conclusion quantifier) | source | Positive viscosity parameter $\varepsilon > 0$ (line 1299). |
| `ε * ↑n < 1` (in conclusion quantifier) | ruled (docs/TRAN2021_PLAN.md, section 16, 7 December 2026; Tran2021.md row 29) | Restricts $\varepsilon \in (0, 1)$ to $\varepsilon < 1/n$ (equivalent to $\varepsilon n < 1$ for $n \ge 1$), matching Step 2 line 1356 per the owner's 7 December 2026 decision. |

## Mechanical warnings from `mfg.py coherence`

`mfg.py coherence` reports 6 `.mk` constructor notices for `Viscous-HJ-Bernstein-Gradient-Bound`:
- `its statement depends on PDEBase.Parabolic.IsBoundedHamiltonian.mk, which has no note`
- `its statement depends on PDEBase.Parabolic.InitialDatum.mk, which has no note`
- `its statement depends on PDEBase.Parabolic.IsGlobalHJSolution.mk, which has no note`
- `its statement depends on PDEBase.Parabolic.IsClosedHJSolution.mk, which has no note`
- `its statement depends on PDEBase.Parabolic.IsHeatRegular.mk, which has no note`
- `its statement depends on PDEBase.Parabolic.IsViscousHJSolutionL.mk, which has no note`

Each of the six parent structures (`IsBoundedHamiltonian`, `InitialDatum`, `IsGlobalHJSolution`, `IsClosedHJSolution`, `IsHeatRegular`, `IsViscousHJSolutionL`) lives in `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean` and has its own definition note on this branch; none of these warnings indicates a zero-argument `Prop` or unproved theorem in disguise.

## Assessment

1. **Witness and constant dependence:** `∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε * n < 1 → ∃ u, ...` places `C` strictly before `ε`, `u`, `x`, `t`, so `C` depends only on `(n, H, u₀)` (and `(A0, A1, A2)`) and is completely independent of `ε`, `x`, and `t`, matching Tran Theorem 1.25. Writing `0 ≤ C` instead of `0 < C` is logically equivalent (`C + 1 > 0`).
2. **PDE sign and solution classes:** With `lam = 0`, both `IsClosedHJSolution ε 0 H T u` and `IsViscousHJSolutionL ε 0 H T u` state `∂_t u - ε ∑_i ∂_{ii} u + H(x, Du) = 0`, i.e., `u_t + H(x, Du) = ε Δu`, with `u(x, 0) = u₀(x)`. Existence of `u`, `C³` spatial regularity for `t > 0`, and uniqueness among bounded classical solutions with bounded gradient on every `[0, T]` are proved as conclusions per the owner's 29 November 2026 decision.
3. **Boundary time $t = 0$ and junk values:** Restricting the bound `|deriv (fun s => u (x, s)) t| + ‖gradient (fun y => u (y, t)) x‖ ≤ C` to `0 < t` avoids two-sided `deriv` at the boundary `t = 0` (where `u(x, s)` for `s < 0` is unconstrained), while for `t > 0`, `IsHeatRegular (t + 1) u` guarantees `u(x, ·)` is `C¹` on a neighborhood of `t` and `u(·, t)` is `C³`, so `deriv` and `gradient` are genuine derivatives with no junk values. Likewise `hjPhi` differentiates `hamF H`, which is `C³`, and `InitialDatum` differentiates `u₀`, which is `C²`.
4. **Non-vacuity:** Satisfiable for every $n \ge 1$ by $H(x, p) = \lVert p \rVert^2$ (for which `hjPhi H x p = 1/2 * ‖p‖^4 → +∞` uniformly in $x$ and all derivatives up to order 3 are bounded on bounded $p$-balls) and $u_0 \equiv 0$ ($A_0 = A_1 = A_2 = 0$, solution $u \equiv 0$).
5. **Note vs. Lean and Challenge:** The prose Statement and Fidelity section in `vault/PDEBase/Parabolic/Viscous-HJ-Bernstein-Gradient-Bound.md` match `Challenges/PDEBase/Parabolic/ViscousHJCauchyExistence.lean` (lines 42–52) and `PDEBase.Parabolic.tran_theorem_1_25` accurately, and transparently document every deviation and owner ruling.
