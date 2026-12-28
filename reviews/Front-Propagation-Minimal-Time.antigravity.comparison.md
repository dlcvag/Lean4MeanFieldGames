# Fidelity audit: `Front-Propagation-Minimal-Time`

- **Note:** `vault/PDEBase/HamiltonJacobi/Front-Propagation-Minimal-Time.md`
- **Lean / Challenge declaration:** `PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_minimalTimeSet` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:65–69`, config `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter2-HJ.tex`, Theorem 2.49 (`thm: representation of m-1 front`, lines 1888–1895), with `eq:front maximal sub` (lines 1845–1850) and `eq:front a` (lines 1852–1857)
- **Misprints checked:** `paper_registry/misprints/Tran2021.md` (no misprint affects Theorem 2.49)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `fb136b4f4bc2d1ddedb91ef9ba259c91a51e02c14112e3aa8c997fe126f88af8`
- **Date:** 2026-12-13

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/books/Tran2021/chapter2-HJ.tex`, Section 2.7 (lines 1843–1897):
- Ambient space: $\mathbb{R}^n$ with Euclidean norm $\lvert \cdot \rvert$.
- Assumption `\eqref{eq:front a}` (lines 1852–1857): $a : \mathbb{R}^n \to \mathbb{R}$ satisfies $a \in \mathrm{BUC}(\mathbb{R}^n)$ and there exist $\alpha, \beta > 0$ such that $\alpha \le a(x) \le \beta$ for all $x \in \mathbb{R}^n$.
- Maximal solution $m_1$ of `\eqref{eq:front maximal sub}`: $a(x)\lvert Du \rvert = 1$ in $\mathbb{R}^n \setminus \{0\}$, $u(0) = 0$ (which by Theorem 2.39 and Corollary 2.41 is the maximal subsolution of $H(x, p) = a(x)\lvert p \rvert$ at level $\mu = 1 \ge \mu_* = 0$).
- Conclusion (lines 1890–1894): for every $x \in \mathbb{R}^n$,
  $$m_1(x) = \inf \bigl\{ t > 0 : \exists\, \gamma \in \mathrm{AC}([0, t], \mathbb{R}^n),\ \gamma(0) = 0,\ \gamma(t) = x,\ \lvert \gamma'(s) \rvert \le a(\gamma(s)) \text{ a.e.} \bigr\}.$$

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_minimalTimeSet` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:65–69`; no project-defined structures appear in the hypotheses):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`; holds for $n = 0$ where $x = 0$ and both sides equal $0$). |
| `a` | `{a : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Normal speed $a : \mathbb{R}^n \to \mathbb{R}$ (`eq:front a`, lines 1851–1857). |
| `α`, `β` | `{α β : ℝ}` | source | Uniform lower and upper speed bounds (`eq:front a`, line 1855). |
| `ha_uc` | `(ha_uc : UniformContinuous a)` | source | Uniform continuity of $a$; with `haα`, `haβ` this is equivalent to $a \in \mathrm{BUC}(\mathbb{R}^n)$ (lines 1854–1855). |
| `hα` | `(hα : 0 < α)` | source | Strict positivity $\alpha > 0$ (which with `haα`, `haβ` at $0$ gives $0 < \beta$ and boundedness of $a$). |
| `haα` | `(haα : ∀ x, α ≤ a x)` | source | Uniform lower bound $\alpha \le a(x)$ (`eq:front a`, line 1855). |
| `haβ` | `(haβ : ∀ x, a x ≤ β)` | source | Uniform upper bound $a(x) \le \beta$ (`eq:front a`, line 1855). |
| `x` | `(x : EuclideanSpace ℝ (Fin n))` | source | Evaluation point $x \in \mathbb{R}^n$ (line 1890). |

No `excess` hypotheses appear.

## Source against note and Note against Lean

1. **Left-hand side (`maximalSubsolution (fun y p => a y * ‖p‖) 1 x`):**
   - Defined in `lean/PDEBase/Spec/HamiltonJacobi/MetricSubsolutions.lean:59–69` using `globalLipschitzSubsolutions` and `IsStaticViscositySubsolution Set.univ` (where `Set.univ` is open, so `frechetSuperdiffWithin Set.univ` equals the ambient Fréchet superdifferential of Tran Definition 1.9).
   - Because `a` is bounded, uniformly continuous, and bounded below by `α > 0`, `H(y, p) = a y * ‖p‖` satisfies `(con:H-maximal-sub-coercive)` with $\mu_* = 0 \le 1$, so `maximalSubsolution H 1` is the maximal viscosity solution of $a(x)\lvert Du \rvert = 1$ in $\mathbb{R}^n \setminus \{0\}$, $u(0) = 0$.
2. **Right-hand side (`IsGLB (minimalTimeSet a {0} x) ...`):**
   - `minimalTimeSet a {0} x` (`lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:56–60`) collects $t > 0$ admitting `γ : ℝ → EuclideanSpace ℝ (Fin n)` with `AbsolutelyContinuousOnInterval γ 0 t`, `γ 0 ∈ {0}` (i.e. `γ 0 = 0`), `γ t = x`, and `∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ‖deriv γ s‖ ≤ a (γ s)`.
   - Since `γ` is absolutely continuous into finite-dimensional Euclidean space, `deriv γ s` equals the genuine derivative a.e. on `(0, t)` (no junk-derivative trap). Using `IsGLB` avoids any `sInf` junk value.
3. **Witness / constant dependence:** No existential constants or witnesses appear in the conclusion.
4. **Vacuity, boundary cases, and junk values:**
   - Non-vacuous for every $n \ge 0$: for $a \equiv 1$ ($\alpha = \beta = 1$), both sides equal $\lVert x \rVert$.
   - At $x = 0$ (including $n = 0$), `maximalSubsolution = 0` and every $t > 0$ belongs to `minimalTimeSet a {0} 0` via the constant path $\gamma \equiv 0$ ($\lVert \gamma' \rVert = 0 \le a(0)$), so `minimalTimeSet a {0} 0 = Set.Ioi 0` and `IsGLB (Set.Ioi 0) 0` holds.
   - For $x \ne 0$, the straight path from $0$ to $x$ at speed $\alpha$ gives $\lVert x \rVert / \alpha \in \mathrm{minimalTimeSet}\ a\ \{0\}\ x$, while every member is $\ge \lVert x \rVert / \beta > 0$.
5. **Vault note and challenge config:** `vault/PDEBase/HamiltonJacobi/Front-Propagation-Minimal-Time.md` matches both Lean and Tran Theorem 2.49 accurately, discloses that boundedness of $a$ follows from $\alpha \le a \le \beta$ and that equality is stated via `IsGLB`, and `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json` registers the theorem with standard permitted axioms.

## Mechanical warnings from `mfg.py coherence`

- `python3 tools/mfg.py coherence` reports `coherence: 1400 notes, 0 problems` with zero mechanical warnings on `Front-Propagation-Minimal-Time` (no zero-argument `Prop` in its statement closure).
