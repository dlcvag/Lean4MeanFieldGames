# Fidelity audit: `Eikonal-Potential-Maximal-Solution-Formula`

- **Note:** `vault/PDEBase/HamiltonJacobi/Eikonal-Potential-Maximal-Solution-Formula.md`
- **Lean / Challenge declaration:** `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isGLB_pathActionSet` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:54–59`, config `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter2-HJ.tex`, Corollary 2.48 (lines 1812–1826) and its proof (lines 1828–1839), together with Section 2.7 (lines 1461–1543, 1705–1808)
- **Misprints / findings checked:** `paper_registry/misprints/Tran2021.md` (row 7) and `paper_registry/Tran2021.toml` (`TRAN-COR-2-48-SQUARE`)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `4cfe93b89a3f5240753dbae0c35d0adafb006643f62891fac7943799e64fd7fd`
- **Date:** 2026-12-13

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/books/Tran2021/chapter2-HJ.tex`, Section 2.7 (Corollary 2.48, lines 1812–1839):
- Ambient space: $\mathbb{R}^n$ with Euclidean norm $\lvert \cdot \rvert$.
- Hypothesis: $V \in \mathrm{BUC}(\mathbb{R}^n)$ (bounded and uniformly continuous on $\mathbb{R}^n$) with $V(x) \ge 0$ for all $x \in \mathbb{R}^n$.
- Object: $v$ is the maximal viscosity solution of $\lvert Du \rvert = V(x)$ in $\mathbb{R}^n \setminus \{0\}$, $u(0) = 0$ — which by Theorem 2.39 and Corollary 2.41 (lines 1498–1543) is the maximal subsolution $m_0$ of $H(x, p) = \lvert p \rvert - V(x)$ at level $\mu = 0$ (and identically equals $m_0$ of $\tilde{H}(x, p) = \lvert p \rvert^2 - V(x)^2$ at $\mu = 0$ since $V \ge 0$).
- Conclusion: for every $x \in \mathbb{R}^n$,
  $$v(x) = \inf \left\{ \int_0^t \left(\frac{\lvert \gamma'(s) \rvert^2}{4} + V(\gamma(s))^2\right) ds : t > 0,\ \gamma \in \mathrm{AC}([0, t], \mathbb{R}^n),\ \gamma(0) = 0,\ \gamma(t) = x \right\}.$$
- Known source misprint (`TRAN-COR-2-48-SQUARE`, row 7 of `paper_registry/misprints/Tran2021.md`): lines 1823–1824 print $V(\gamma(s))$ without the square, whereas the proof at lines 1837–1838 uses $H(x, p) = \lvert p \rvert^2 - V(x)^2$ and $L(x, v) = \frac{\lvert v \rvert^2}{4} + V(x)^2$. For constant $V \equiv c > 0$, the maximal solution is $c\lvert x \rvert$ while the printed infimum is $\sqrt{c}\,\lvert x \rvert \ne c\lvert x \rvert$ unless $c = 1$; with $V^2$ the infimum equals $c\lvert x \rvert$.

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isGLB_pathActionSet` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:54–59`; no project-defined structures appear in the hypotheses):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`, Euclidean norm; holds for $n = 0$ where both sides equal $0$). |
| `V` | `{V : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Potential $V : \mathbb{R}^n \to \mathbb{R}$ (Corollary 2.48, line 1813). |
| `hV_bdd` | `(hV_bdd : ∃ C, ∀ x, abs (V x) ≤ C)` (written with single absolute-value bars in Lean) | source | Boundedness part of $V \in \mathrm{BUC}(\mathbb{R}^n)$ (line 1813). |
| `hV_uc` | `(hV_uc : UniformContinuous V)` | source | Uniform continuity part of $V \in \mathrm{BUC}(\mathbb{R}^n)$ (line 1813). |
| `hV_nonneg` | `(hV_nonneg : ∀ x, 0 ≤ V x)` | source | Nonnegativity $V \ge 0$ (line 1813). |
| `x` | `(x : EuclideanSpace ℝ (Fin n))` | source | Point $x \in \mathbb{R}^n$ at which $v(x)$ is evaluated (line 1823). |

No `excess` hypotheses appear.

## Source against note and Note against Lean

1. **Misprint `TRAN-COR-2-48-SQUARE` handled per `plan.md` §10:**
   - The formal statement uses the intended squared integrand `‖v‖ ^ 2 / 4 + V y ^ 2` matching Tran's proof (lines 1837–1838).
   - It is recorded in `paper_registry/misprints/Tran2021.md` (row 7) and `paper_registry/Tran2021.toml` (`TRAN-COR-2-48-SQUARE`), and explicitly disclosed in the note's summary, `## Statement`, `## Fidelity` (items 2 and 4), and the challenge docstring.
2. **Left-hand side (`maximalSubsolution (fun y p => ‖p‖ - V y) 0 x`):**
   - Defined in `lean/PDEBase/Spec/HamiltonJacobi/MetricSubsolutions.lean:59–69` as `sSup ((fun v => v x - v 0) '' globalLipschitzSubsolutions (fun y p => ‖p‖ - V y) 0)` using `IsStaticViscositySubsolution Set.univ` (since `Set.univ` is open, `frechetSuperdiffWithin Set.univ` agrees with the ambient Fréchet superdifferential of Tran Definition 1.9).
   - Under `hV_bdd`, `hV_uc`, `hV_nonneg`, `H(y, p) = ‖p‖ - V(y)` satisfies `(con:H-maximal-sub-coercive)` and `0` is admissible (`v ≡ 0` is a global Lipschitz subsolution), so by Theorem 2.39 and Corollary 2.41 `maximalSubsolution` is the maximal viscosity solution of `‖Du‖ = V(x)` in `ℝⁿ \ {0}`, `u(0) = 0`. Moreover, because `V y ≥ 0`, `‖p‖ - V y ≤ 0 ↔ ‖p‖ ^ 2 - V y ^ 2 ≤ 0`, so `globalLipschitzSubsolutions` at level `0` is setwise identical to that of `‖p‖ ^ 2 - V y ^ 2`.
3. **Right-hand side (`IsGLB (pathActionSet (fun y v => ‖v‖ ^ 2 / 4 + V y ^ 2) 0 {0} x) ...`):**
   - `pathActionSet` (`lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:44–50`) collects `∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + 0)` over `0 < t`, `AbsolutelyContinuousOnInterval γ 0 t`, `γ 0 ∈ {0}` (i.e. `γ 0 = 0`), `γ t = x`, and `IntervalIntegrable (fun s => L (γ s) (deriv γ s)) volume 0 t`.
   - Because `L(y, v) = ‖v‖ ^ 2 / 4 + V y ^ 2 ≥ 0`, omitting non-integrable paths excludes only paths with classical action $+\infty$ and prevents Bochner's junk value `0` on non-integrable functions from corrupting the infimum.
   - Using `IsGLB` avoids `sInf` junk values and asserts both lower-boundedness and exactness of the infimum. Both `IsGLB` and the integrability filter are explicitly disclosed in `## Fidelity` item 2.
4. **Witness / constant dependence:** No existential constants or witnesses appear in the conclusion.
5. **Vacuity, boundary cases, and junk values:**
   - Non-vacuous for every $n \ge 0$: for $V \equiv c \ge 0$, both sides equal $c \lVert x \rVert$ (including $c = 0$, $x = 0$, and $n = 0$).
   - At $x = 0$, `maximalSubsolution = 0`, every action is $\ge 0$, and constant paths $\gamma \equiv 0$ on $[0, t]$ have action $t V(0)^2 \to 0$ as $t \to 0^+$, so `IsGLB (...) 0` holds.
   - No division by zero or unguarded Bochner integral appears.
6. **Challenge configuration:** `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json` names `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isGLB_pathActionSet` with standard permitted axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Mechanical warnings from `mfg.py coherence`

- Running `python3 tools/mfg.py coherence` in the worktree reports only `docs/ledger.csv is out of date` (branch-level generated file) and zero per-note or mechanical warnings on `Eikonal-Potential-Maximal-Solution-Formula` (no zero-argument `Prop` in its statement closure).
