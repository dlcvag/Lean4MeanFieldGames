# Fidelity audit: Static-Viscous-Rate

- **Note:** `Static-Viscous-Rate` (`vault/PDEBase/HamiltonJacobi/Static-Viscous-Rate.md`)
- **Lean declarations:** `PDEBase.HamiltonJacobi.tran_theorem_1_42`, `PDEBase.HamiltonJacobi.tran_theorem_1_42_plain`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscousFinal` (`Challenges/PDEBase/HamiltonJacobi/StaticViscousFinal.lean`)
- **Source:** H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Theorem 1.42 (`Rate of convergence for static problem`, `chapter1-HJ.tex`, lines 2113–2122, proof lines 2136–2227), with setup `\eqref{Lec10S}`, `\eqref{Lec10Svarepsilon}`, and `\eqref{Lec7-coercivity of H}` at lines 2067–2097.
- **Auditor:** `antigravity` (`antigravity-audit-1`)
- **Fingerprint:** `c9992851b6a86ac7afe73dbcdbd0debf046b236be09dd351930e9b8c18b398ea`

## Reconstructed premises from source

Theorem 1.42 of Tran (2021) compares the smooth solution `u^\varepsilon` of the static viscous equation
`u^\varepsilon(x) + H(x, Du^\varepsilon(x)) = \varepsilon \Delta u^\varepsilon(x)` in `\mathbb{R}^n` (`\eqref{Lec10Svarepsilon}`, line 2073) with the Lipschitz viscosity solution `u` of the static problem
`u(x) + H(x, Du(x)) = 0` in `\mathbb{R}^n` (`\eqref{Lec10S}`, line 2069), under:
1. Standing spatial dimension `n \ge 1`.
2. `H` satisfying `\eqref{Lec7-coercivity of H}` (lines 2076–2083): `H \in C^2(\mathbb{R}^n \times \mathbb{R}^n)`, `H, D_p H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))` for each `R > 0`, and Bernstein coercivity `\lim_{\lvert p \rvert \to \infty} \inf_{x \in \mathbb{R}^n} (\frac{1}{2} H(x, p)^2 + D_x H(x, p) \cdot p) = +\infty`.
3. `H \in \mathrm{Lip}(\mathbb{R}^n \times B(0, R))` for each `R > 0` (line 2115).
4. For each `\varepsilon \in (0, 1)`, `u^\varepsilon` is the unique smooth solution of `\eqref{Lec10Svarepsilon}` and `u` is the unique Lipschitz viscosity solution of `\eqref{Lec10S}`.

Conclusion: there exists `C > 0` independent of `\varepsilon` such that `\lVert u^\varepsilon - u \rVert_{L^\infty(\mathbb{R}^n)} \le C \sqrt{\varepsilon}`.

Per the owner's decisions in `docs/TRAN2021_PLAN.md`:
- 29 November 2026 (section 14): existence of `u^\varepsilon` and `u` is proved rather than assumed.
- 30 November 2026 (section 14, alternative 3): `H \in C^3` with bounded derivatives up to order 3 on `\mathbb{R}^n \times \overline{B}(0, R)` (`IsBoundedHamiltonian 3 H`) replaces `C^2` and `BUC` (and automatically implies `H \in \mathrm{Lip}(\mathbb{R}^n \times \overline{B}(0, R))` for every `R`).
- 7 December 2026 (section 16) and row 30 of `paper_registry/misprints/Tran2021.md`: the static Bernstein range is `\varepsilon n \le 1` rather than `\varepsilon \in (0, 1)`.

## Binder and hypothesis audit

Covers both `tran_theorem_1_42` (unpacking every field of `IsBoundedHamiltonian 3` and `IsCoercivePhi`) and `tran_theorem_1_42_plain` (which unfolds `Eucl`, `hamF`, `IsBoundedHamiltonian 3`, `IsCoercivePhi`, and `hjPhi` identically).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | typing | Ambient spatial dimension for `Eucl n = EuclideanSpace ℝ (Fin n)`. |
| `(hn : 0 < n)` | standing | Positive spatial dimension `n \ge 1` implicit in `\mathbb{R}^n` and required by `\varepsilon n \le 1`. |
| `{H : Eucl n → Eucl n → ℝ}` | source | Hamiltonian `H(x, p)` of `\eqref{Lec10S}` and `\eqref{Lec10Svarepsilon}`. |
| `hH.contDiff` / `hcont : ContDiff ℝ 3 (hamF H)` (`IsBoundedHamiltonian 3` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) | Strengthens `H \in C^2` to `H \in C^3` per alternative 3 until Hölder/Schauder regularity is built. |
| `hH.bounded` / `hbd : ∀ R, ∃ C, ∀ x p, ‖p‖ ≤ R → ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (hamF H) (x, p)‖ ≤ C` (`IsBoundedHamiltonian 3` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) | Strengthens `H, D_p H \in \mathrm{BUC}` and `H \in \mathrm{Lip}` on `\mathbb{R}^n \times B(0, R)` to bounded derivatives up to order 3 on `\mathbb{R}^n \times \overline{B}(0, R)` per alternative 3. |
| `hΦ : IsCoercivePhi H` / `hcoer : ∀ N, ∃ R, 0 ≤ R ∧ ∀ x p, R ≤ ‖p‖ → N ≤ 1 / 2 * H x p ^ 2 + fderiv ℝ (hamF H) (x, p) (p, 0)` | source | Exact formalization of Bernstein coercivity `\eqref{Lec7-coercivity of H}` (`chapter1-HJ.tex`, line 2081); `fderiv ℝ (hamF H) (x, p) (p, 0)` is the genuine directional derivative `D_x H(x, p) \cdot p` since `hamF H` is `C^3`. |
| `ε : ℝ`, `0 < ε` (in conclusion quantifiers) | source | Positive viscosity parameter `\varepsilon > 0`. |
| `ε * ↑n ≤ 1` (in conclusion quantifiers) | ruled (docs/TRAN2021_PLAN.md, section 16, decision of 7 December 2026; paper_registry/misprints/Tran2021.md, row 30) | Restricts `\varepsilon \in (0, 1)` to `\varepsilon n \le 1` where the static Bernstein gradient bound holds; preserves the `\varepsilon \to 0^+` asymptotic rate. |

## Witness dependence, definitions, and vacuity check

1. **Constant and witness dependence.**
   - `∃ R : ℝ, 0 ≤ R ∧ ...` quantifies the uniform gradient bound `R` before `\varepsilon`, `L`, `w`, `u`, and `x`, so `R` depends only on `(n, H)`.
   - Conjunct 3 asserts `∃ L : ℝ, 0 ≤ L ∧ ...` independent of `\varepsilon` such that `H` is `L`-Lipschitz in `x` and `p` on `\mathbb{R}^n \times \overline{B}(0, R + 1)`.
   - Conjunct 4 proves that for EVERY such `L \ge 0`, EVERY `\varepsilon` with `0 < \varepsilon` and `\varepsilon n \le 1`, EVERY bounded `C^2` solution `w` with bounded gradient of `w + H(x, Dw) - \varepsilon \Delta w = 0`, and EVERY continuous bounded viscosity solution `u` of `u + H(x, Du) = 0`,
     `\lvert w(x) - u(x) \rvert \le (n + L (R + 1)) \sqrt{\varepsilon}` for all `x \in \mathbb{R}^n`.
   - Thus the constant `C = n + L (R + 1) \ge 1 > 0` is explicit and completely independent of `\varepsilon` and `x`, matching Theorem 1.42 while quantifying over larger solution classes on both sides (`C^2` bounded with bounded gradient for `w`; continuous bounded for `u`).

2. **Non-vacuity and junk-value checks.**
   - Conjuncts 1, 2, and 3 explicitly prove existence of `u`, `w` (for every `0 < \varepsilon`, `\varepsilon n \le 1`), and `L`, ensuring conjunct 4 is never vacuous.
   - Hypotheses are satisfiable for all `n \ge 1` by `H(x, p) = \lVert p \rVert^2` (with `u \equiv 0`, `w \equiv 0`, `R = 0`, `L = 2`).
   - `ContDiff ℝ 2 w` guarantees `gradient w x` and `∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)` are genuine derivatives with the right PDE sign (`w + H(x, Dw) = \varepsilon \Delta w`).
   - `Real.sqrt ε` is applied only under `0 < ε`.
   - `IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u` uses open `Set.univ`, so it agrees identically with Tran Definition 1.9.
   - `tran_theorem_1_42_plain` unfolds `Eucl`, `hamF`, `IsBoundedHamiltonian 3`, `IsCoercivePhi`, and `hjPhi` verbatim relative to `tran_theorem_1_42`.

3. **Prose vs Lean and editorial remark.**
   - `## Statement` in `vault/PDEBase/HamiltonJacobi/Static-Viscous-Rate.md` accurately matches every hypothesis and all four conclusion items of `tran_theorem_1_42` and describes `tran_theorem_1_42_plain` accurately.
   - Minor non-blocking editorial remark on `## Fidelity` item 4 (line 45): the remark attributes the `n` in the final constant `n + L(R + 1)` to row 31 of `paper_registry/misprints/Tran2021.md` (`\Delta \mu \le n`). In fact, the `n` in `n + L(R + 1)` comes from `\varepsilon \Delta(\lvert x - y \rvert^2 / (2\alpha)) = \varepsilon n / \alpha` at `\alpha = \sqrt{\varepsilon}` (as `## Proof idea` line 33 accurately explains), while `\varepsilon \delta \Delta \mu \le \varepsilon \delta n` vanishes as `\delta \to 0` (as row 31 itself notes). This affects neither `## Statement` nor the Lean declarations.

## Mechanical warnings from `mfg.py coherence`

`mfg.py coherence` reports 1 `.mk` constructor notice for `Static-Viscous-Rate`:
- `its statement depends on PDEBase.Parabolic.IsBoundedHamiltonian.mk, which has no note`

The parent structure `IsBoundedHamiltonian` lives in `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean` and has its own definition note (`Bounded-Hamiltonian`) on this branch; this is a constructor-tracking notice rather than a zero-argument `Prop` or unproved theorem in disguise.

Verdict: PASS
