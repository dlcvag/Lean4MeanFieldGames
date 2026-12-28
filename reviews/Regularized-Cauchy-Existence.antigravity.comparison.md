# Fidelity audit: `Regularized-Cauchy-Existence`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Regularized-Cauchy-Existence.md`
- **Challenge declaration:** `PDEBase.HamiltonJacobi.existsUnique_regularizedCauchySolution` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:125-134`, config `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex`, `eq:C1` / `eq:C2` (lines 1193–1205) and Remark 7.27 (lines 1329–1333), under `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30), together with Chapter 1's `Lec7-coercivity of H` (`literature/books/Tran2021/chapter1-HJ.tex`, lines 1287–1293), authorized as a `project-lemma` under `plan.md` section 7 (line 547) and `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 337–342, 645, 870), and the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`)
- **Findings checked:** `paper_registry/Tran2021.toml` (`TRAN-BERNSTEIN-PHI-COERCIVE` `resolved`, 15 December 2026)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `7430306136367769e56c64a2f9ea067e12c812e9f90958f903e431ac80c559a0`
- **Date:** `2026-12-15`

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.2 (lines 18–30, 1193–1205, 1329–1333), and `chapter1-HJ.tex` (lines 1287–1293):
- Standing Chapter 7 assumption `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30): $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ and corresponding Tonelli Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$.
- Chapter 1's Bernstein coercivity condition `Lec7-coercivity of H` (`chapter1-HJ.tex`, lines 1287–1293): $\lim_{\lvert p\rvert \to \infty} \inf_{x} (\frac12 H(x, p)^2 + D_x H(x, p) \cdot p) = +\infty$, added by the owner's decision of 15 December 2026 (`docs/SPEC_CHANGES.md`), matching Theorem 1.25's Bernstein continuation hypothesis.
- Regularized Cauchy problems `eq:C1` and `eq:C2` (lines 1193–1205): for $\varepsilon > 0$,
  $$\varepsilon w^\varepsilon_t + H(x, Dw^\varepsilon) = \varepsilon^4 \Delta w^\varepsilon \quad \text{in } \mathbb{T}^n \times (0, 1),$$
  with $\mathbb{Z}^n$-periodic Lipschitz initial datum $g$ at $t = 0$ (specifically $u^{\varepsilon^4}$ in `eq:C1` and $u$ in `eq:C2`).
- Remark 7.27 (lines 1329–1333) asserts without proof or numbered theorem that `eq:C1` has a unique smooth solution $w^\varepsilon$ for every $\varepsilon > 0$. Formalizing this as an explicit `project-lemma` with arbitrary Lipschitz periodic initial datum $g$ prevents Lemmas 7.25, 7.26, 7.28 and Theorems 7.29–7.30 from being vacuous.

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.existsUnique_regularizedCauchySolution` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:125-134`), including every field of `IsPeriodicTonelli` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `standing` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `{θ : ℝ}` | `standing` | Uniform convexity/boundedness constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex`, lines 24–30). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Periodic Tonelli Lagrangian $L(y, v)$ with Hamiltonian `H = hamOfTonelli L` (`chapter-weakkam.tex`, lines 18–30). |
| `hL.theta_pos : 0 < θ` | `standing` | $\theta > 0$ (`chapter-weakkam.tex`, line 27). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | $\mathbb{Z}^n$-periodicity of $L$ (`chapter-weakkam.tex`, line 27). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex`, line 27). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex`, line 28). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex`, line 28). |
| `(hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))` | `ruled (docs/SPEC_CHANGES.md, 15 December 2026; paper_registry/Tran2021.toml, TRAN-BERNSTEIN-PHI-COERCIVE)` | Coercivity of $\Phi(x, p) = \frac12 H(x, p)^2 + D_x H(x, p)\cdot p$ as $\lvert p\rvert \to \infty$ uniformly in $x$ (Chapter 1 `Lec7-coercivity of H`, `chapter1-HJ.tex`, lines 1287–1293), added by the owner's decision of 15 December 2026 (`IsCoercivePhi` is a `def`, not a `structure`, in `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:67-68`). |
| `{ε : ℝ}` | `source` | Viscosity parameter $\varepsilon$ (`chapter-weakkam.tex`, lines 1195, 1331). |
| `(hε : 0 < ε)` | `source` | $\varepsilon > 0$ (`chapter-weakkam.tex`, line 1331). |
| `{g : EuclideanSpace ℝ (Fin n) → ℝ}` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, lines 337–342, 645, 870)` | Initial datum $g$ (project lemma covering both $u^{\varepsilon^4}$ in `eq:C1` and $u$ in `eq:C2`). |
| `(hg_lip : ∃ K : NNReal, LipschitzWith K g)` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, lines 337–342, 645, 870)` | Global Lipschitzness of $g$ (satisfied by both $u$ and $u^{\varepsilon^4}$). |
| `(hg_per : IsPeriodic g)` | `ruled (plan.md, section 7, line 547; docs/proposals/TRAN-CH7-STATEMENTS.md, lines 337–342, 645, 870)` | $\mathbb{Z}^n$-periodicity of $g$ (`g` on $\mathbb{T}^n$). |

## Constants and witness dependencies

- The existential witness `w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ` depends on `n`, `θ`, `L` (including `hΦ`), `ε`, and `g`, and is uniquely determined on `ℝⁿ × [0, 1]` by the comparison principle.

## Proof sketch (project lemma check)

1. **Dimension $n = 0$:** `EuclideanSpace ℝ (Fin 0)` is `{0}`, `IsCoercivePhi (hamOfTonelli L)` holds vacuously (take `R = 1`, since `‖p‖ = 0 < 1`), all periodic functions are constant in $x$, and `w (0, t) = g 0 - ε⁻¹ * hamOfTonelli L 0 0 * t` satisfies `IsRegularizedCauchySolution` uniquely on `[0, 1]`.
2. **Uniqueness ($n \ge 1$):** Suppose $w, w'$ satisfy `IsRegularizedCauchySolution (hamOfTonelli L) ε g`. Both are periodic, bounded, continuous on $\mathbb{R}^n \times [0, 1]$, $C^2$ in $x$ and $C^1$ in $t$ on `(0, 1]`, with uniformly bounded gradients $\max(G, G')$. On the compact set $\mathbb{T}^n \times \overline{B}(0, \max(G, G'))$, $H = \mathrm{hamOfTonelli}\ L \in C^2$ is Lipschitz in $p$. Applying the parabolic maximum principle on $\mathbb{T}^n \times [0, 1]$ to $v_\delta(x, t) = w(x, t) - w'(x, t) - \delta t$ for $\delta > 0$ shows $w \le w'$ (and symmetrically $w' \le w$) on $\mathbb{R}^n \times [0, 1]$.
3. **Existence ($n \ge 1$):** Under `IsPeriodicTonelli L θ`, `hasFDerivAt_hamOfTonelli` (`lean/PDEBase/Control/MinimizerRegularity.lean:371`) guarantees that `Function.uncurry (hamOfTonelli L) = hamF (hamOfTonelli L)` is genuinely Fréchet differentiable everywhere, so `fderiv ℝ (hamF (hamOfTonelli L)) (x, p) (p, 0)` in `IsCoercivePhi` equals $D_x H(x, p)\cdot p$ with no junk value. Legendre duality gives $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ globally in $(x, p)$, so $H$ has uniform quadratic growth $\lvert H(x, p) \rvert \le A \lVert p \rVert^2 + B$ with $\mathbb{Z}^n$-periodicity in $x$ and $H \in C^2$.
   - *Short-time solvability:* Using Duhamel's formula with the heat kernel of $\partial_t - \varepsilon^3 \Delta$ and the $K$-Lipschitz periodic initial datum $g$, Banach fixed-point iteration in $C^0_t([0, T^*]; W^{1, \infty}(\mathbb{T}^n))$ plus standard parabolic Schauder regularity gives a classical periodic solution $w$ on $[0, T^*]$ for $T^* > 0$, $C^2$ in $x$ and $C^1$ in $t$ on $(0, T^*]$.
   - *Continuation to $[0, 1]$:* Comparing with $g(x) \pm M_0 t$ bounds $\lVert w(\cdot, t) \rVert_\infty$ by $\lVert g \rVert_\infty + M_0$ on $[0, 1]$, and `hΦ : IsCoercivePhi (hamOfTonelli L)` directly supplies Chapter 1's Bernstein coercivity (and quadratic growth $\lvert H(x, p) \rvert \le A \lVert p \rVert^2 + B$ gives uniform parabolic Hölder and blow-up bounds) to yield an a priori gradient bound on $\lVert Dw \rVert_{L^\infty(\mathbb{T}^n \times (0, T])}$, extending the local classical solution to `[0, 1]` as a `Regularized-Cauchy-Solution`.

## Comparison checks

- **Project-lemma compliance (`plan.md` section 7, line 547):** Passed. `vault/PDEBase/HamiltonJacobi/Regularized-Cauchy-Existence.md` carries `project-lemma` in `tags`, states explicitly in `## Fidelity` item 1 that Remark 7.27 asserts existence without proof or theorem number, and `## Statement` and `## Fidelity` item 2 document the 15 December 2026 owner decision and resolved finding `TRAN-BERNSTEIN-PHI-COERCIVE`.
- **Source against note:** Faithful (minor non-blocking line offset: `## Fidelity` item 1 cites `1186–1201` for `eq:C1`/`eq:C2`, which sit at `1193–1205` in `chapter-weakkam.tex`).
- **Note against Lean:** Exact match between `## Statement` and `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:125-134`.
- **Vacuity and junk values:** Non-vacuous: for mechanical Lagrangians $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V \in C^2(\mathbb{T}^n)$ (hence $\theta = 1$), $\Phi(x, p) = \frac12(\frac12\lvert p\rvert^2 + V(x))^2 + DV(x)\cdot p \ge \frac1{32}\lvert p\rvert^4 - \max \lvert DV\rvert \lvert p\rvert \to +\infty$ uniformly in $x$, and for $V = 0$ ($L(x, v) = \frac12\lvert v\rvert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$) with $g = 0$, $w = 0$ is the solution. No `fderiv` junk value occurs (`hasFDerivAt_hamOfTonelli`), and uniqueness is stated on `∀ t ∈ Set.Icc 0 1`, matching the domain constrained by `IsRegularizedCauchySolution`.
- **Readability and weak targets:** Clear, faithful statement keeping downstream targets (`Regularized-Cauchy-Gradient-Bound`, `Regularized-Cauchy-Closeness`, `Backward-Adjoint-Kernel-Existence`) non-vacuous.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.existsUnique_regularizedCauchySolution` is listed in `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1565 notes, 0 problems` with zero mechanical warnings on `Regularized-Cauchy-Existence`.
