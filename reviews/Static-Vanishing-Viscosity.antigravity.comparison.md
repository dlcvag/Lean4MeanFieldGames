# Fidelity audit: Static-Vanishing-Viscosity

- **Note:** `Static-Vanishing-Viscosity` (`vault/PDEBase/HamiltonJacobi/Static-Vanishing-Viscosity.md`)
- **Lean declarations:** `PDEBase.HamiltonJacobi.tran_corollary_1_28`, `PDEBase.HamiltonJacobi.tran_corollary_1_28_plain`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscousFinal` (`Challenges/PDEBase/HamiltonJacobi/StaticViscousFinal.lean`)
- **Source:** H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Corollary 1.28 (`Lipschitz of u_varepsilon and u in Bernstein method`, `chapter1-HJ.tex`, lines 1442–1445), Exercise `Berstein_method_static` (`chapter1-HJ.tex`, lines 1421–1437), static equation `\eqref{Lec5-S}` (`chapter1-HJ.tex`, lines 812–814), and the vanishing-viscosity summary paragraph before Theorem 1.42 (`chapter1-HJ.tex`, lines 2067–2097).
- **Auditor:** `antigravity` (`antigravity-audit-1`)
- **Fingerprint:** `536e1265574f5d7baae907999423af4e0a46fd43fd0ada49a70b516ab9c6ffde`

## Reconstructed premises from source

Corollary 1.28 of Tran (2021) considers the static Hamilton–Jacobi equation
`u(x) + H(x, Du(x)) = 0` in `\mathbb{R}^n` (`\eqref{Lec5-S}`, lines 812–814) via its viscous approximations
`u^\varepsilon + H(x, Du^\varepsilon) = \varepsilon \Delta u^\varepsilon` in `\mathbb{R}^n` (`\eqref{1.5 pt1}`, line 1431; `\eqref{Lec10Svarepsilon}`, line 2072), under the hypotheses `\eqref{con:H-static}` (lines 1422–1429):
1. Spatial dimension `n \ge 1` (standing in Chapter 1, needed for `\varepsilon n \le 1` in the Bernstein step).
2. `H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}` of class `C^2(\mathbb{R}^n \times \mathbb{R}^n)` with `H, D_p H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))` for every `R > 0`. By the owner's decision of 30 November 2026 (`docs/TRAN2021_PLAN.md`, section 14, alternative 3), this is strengthened for `v0.1` to `H \in C^3` with derivatives up to order 3 bounded on `\mathbb{R}^n \times \overline{B}(0, R)` (`IsBoundedHamiltonian 3 H`) until Hölder/Schauder regularity is built.
3. Bernstein coercivity: `\lim_{\lvert p \rvert \to \infty} \inf_{x \in \mathbb{R}^n} (\frac{1}{2} H(x, p)^2 + D_x H(x, p) \cdot p) = +\infty` (`IsCoercivePhi H`).

In Exercise `Berstein_method_static` and lines 2084–2097, Tran assumes the static viscous equation has a unique bounded smooth solution `u^\varepsilon` for `\varepsilon \in (0, 1)` and states an `\varepsilon`-independent bound `\lVert u^\varepsilon \rVert_{L^\infty} + \lVert Du^\varepsilon \rVert_{L^\infty} \le C`, then sends `\varepsilon \to 0` to obtain a unique Lipschitz viscosity solution `u` with `u^\varepsilon \to u` locally uniformly. By the owner's decisions of 29 November 2026 (`docs/TRAN2021_PLAN.md`, section 14: existence of viscous solutions is proved, not assumed) and 7 December 2026 (`docs/TRAN2021_PLAN.md`, section 16: static viscous solutions obtained via `t \to \infty` with `\lambda = 1`, and Bernstein range restricted from `(0, 1)` to `\varepsilon / n \ge \varepsilon^2`, i.e. `\varepsilon n \le 1`, row 30 of `paper_registry/misprints/Tran2021.md`), both existence/uniqueness of `u^\varepsilon` and uniform convergence of the whole family on `\mathbb{R}^n` are proved as conclusions.

## Binder and hypothesis audit

Covers both `tran_corollary_1_28` (using `IsBoundedHamiltonian 3` and `IsCoercivePhi`, unpacked field by field) and `tran_corollary_1_28_plain` (which unfolds `Eucl`, `hamF`, `IsBoundedHamiltonian 3`, `IsCoercivePhi`, and `hjPhi` identically).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | typing | Ambient spatial dimension for `Eucl n = EuclideanSpace ℝ (Fin n)`. |
| `(hn : 0 < n)` | standing | Positive dimension `n \ge 1` implicit in `\mathbb{R}^n` and required by `\varepsilon n \le 1`. |
| `{H : Eucl n → Eucl n → ℝ}` | source | Autonomous Hamiltonian `H(x, p)` in `\eqref{con:H-static}` (`chapter1-HJ.tex`, line 1422). |
| `hH.contDiff` / `hcont : ContDiff ℝ 3 (hamF H)` (`IsBoundedHamiltonian 3` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) | Strengthens `H \in C^2` to `H \in C^3` per alternative 3 until Hölder/Schauder regularity is built. |
| `hH.bounded` / `hbd : ∀ R, ∃ C, ∀ x p, ‖p‖ ≤ R → ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (hamF H) (x, p)‖ ≤ C` (`IsBoundedHamiltonian 3` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) | Strengthens `H, D_p H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))` to bounded derivatives up to order 3 on `\mathbb{R}^n \times \overline{B}(0, R)` per alternative 3. |
| `hΦ : IsCoercivePhi H` / `hcoer : ∀ N, ∃ R, 0 ≤ R ∧ ∀ x p, R ≤ ‖p‖ → N ≤ 1 / 2 * H x p ^ 2 + fderiv ℝ (hamF H) (x, p) (p, 0)` | source | Exact formalization of Bernstein coercivity `\eqref{con:H-static}` (`chapter1-HJ.tex`, line 1427); `fderiv ℝ (hamF H) (x, p) (p, 0)` is the genuine directional derivative `D_x H(x, p) \cdot p` since `hamF H` is `C^3`. |
| `ε : ℝ`, `0 < ε` (in conclusion quantifiers) | source | Positive viscosity parameter `\varepsilon > 0`. |
| `ε * ↑n ≤ 1` (in conclusion quantifiers) | ruled (docs/TRAN2021_PLAN.md, section 16, decision of 7 December 2026; paper_registry/misprints/Tran2021.md, row 30) | Restricts `\varepsilon \in (0, 1)` to `\varepsilon n \le 1` (`\varepsilon / n \ge \varepsilon^2`) as needed by the static Bernstein computation; preserves the `\varepsilon \to 0^+` limit. |

## Witness dependence, definitions, and vacuity check

1. **Constant and witness dependence.**
   - `∃ (R : ℝ) (u : Eucl n → ℝ), 0 ≤ R ∧ ...` quantifies `R` and `u` before `\varepsilon`, `w`, `v`, `x`, and `y`, so `R` depends only on `(n, H)` (independent of `\varepsilon`), matching Exercise `Berstein_method_static` and Corollary 1.28.
   - `u` satisfies `\lvert u x \rvert \le \bigsqcup_y \lvert H y 0 \rvert`, `\lvert u x - u y \rvert \le R \lVert x - y \rVert`, `IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u`, and uniqueness among all continuous bounded viscosity solutions of `w + H(x, Dw) = 0` on `\mathbb{R}^n` (strictly stronger than uniqueness among bounded Lipschitz solutions).
   - For every `\varepsilon > 0` with `\varepsilon n \le 1`, existence and uniqueness (among bounded `C^2` solutions with bounded gradient) of a `C^2` solution `w` of `w + H(x, Dw) - \varepsilon \Delta w = 0` with `\lvert w \rvert \le \bigsqcup_y \lvert H y 0 \rvert` and `\lVert \nabla w \rVert \le R` are concluded.
   - Global uniform convergence `v \varepsilon \to u` on `\mathbb{R}^n` as `\varepsilon \to 0^+` (`\varepsilon n \le 1`) is proved for any family `(v_\varepsilon)` of bounded `C^2` solutions with bounded gradient (non-vacuous since such a family exists by the previous conjunct, and stronger than the book's locally uniform convergence at line 2096).

2. **Definitions and junk-value checks.**
   - **`⨆ y, |H y 0|` (supremum junk check):** `Eucl n` is nonempty (`0 : Eucl n`), and `hH.bounded` at `R = 0`, `j = 0` bounds `\lVert \mathrm{iteratedFDeriv}\; \mathbb{R}\; 0\; (\mathrm{hamF}\; H)\; (y, 0) \rVert = \lvert H y 0 \rvert \le C` uniformly in `y`. Hence the range is nonempty and bounded above, so `⨆ y, |H y 0|` is always the genuine supremum `M = \sup_y \lvert H(y, 0) \rvert`, never a `0` junk value.
   - **`IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u`:** Because `Set.univ` is open in `\mathbb{R}^n`, `frechetSuperdiffWithin Set.univ` and `frechetSubdiffWithin Set.univ` agree identically with Tran's ambient Fréchet super- and subdifferentials (Definition 1.7 & 1.9), and `F(x, r, p) = r + H(x, p)` gives `u(x) + H(x, p) \le 0` on `D^+ u(x)` and `0 \le u(x) + H(x, p)` on `D^- u(x)`. Continuity of `u` follows from its `R`-Lipschitz bound.
   - **Differential operators in the viscous PDE:** Both `w` and `v` are assumed/concluded `ContDiff ℝ 2`, so `gradient` and `∑ i : Fin n, fderiv ℝ (fderiv ℝ ·) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)` are genuine gradients and Laplacians with the correct sign (`w + H(x, Dw) - \varepsilon \Delta w = 0` equivalent to `w + H(x, Dw) = \varepsilon \Delta w`).
   - **Equivalence of `_plain` declaration:** `tran_corollary_1_28_plain` unfolds `Eucl`, `hamF`, `IsBoundedHamiltonian 3`, `IsCoercivePhi`, and `hjPhi` identically to `tran_corollary_1_28`.
   - **Non-vacuity:** Satisfied for every `n \ge 1` by `H(x, p) = \lVert p \rVert^2`, with `u \equiv 0`, `w \equiv 0`, `M = 0`, `R = 0`.

3. **Prose vs Lean and Fidelity section.**
   - `vault/PDEBase/HamiltonJacobi/Static-Vanishing-Viscosity.md` accurately states every hypothesis and all five conclusion items of `tran_corollary_1_28` and describes `tran_corollary_1_28_plain` accurately.
   - `## Fidelity` transparently documents `H \in C^3`, `\varepsilon n \le 1` (row 30 of `paper_registry/misprints/Tran2021.md`), proved existence of `u^\varepsilon`, global uniform convergence, and the larger uniqueness class.

## Mechanical warnings from `mfg.py coherence`

`mfg.py coherence` reports 1 `.mk` constructor notice for `Static-Vanishing-Viscosity`:
- `its statement depends on PDEBase.Parabolic.IsBoundedHamiltonian.mk, which has no note`

The parent structure `IsBoundedHamiltonian` lives in `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean` and has its own definition note (`Bounded-Hamiltonian`) on this branch; this is a constructor-tracking notice rather than a zero-argument `Prop` or unproved theorem in disguise.

Verdict: PASS
