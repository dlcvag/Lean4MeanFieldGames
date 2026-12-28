# Fidelity audit: `Front-Propagation-Unit-Speed-Formula`

- **Note:** `vault/PDEBase/HamiltonJacobi/Front-Propagation-Unit-Speed-Formula.md`
- **Lean / Challenge declaration:** `PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_unitSpeed` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:75–83`, config `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter2-HJ.tex`, Remark 2.50 (`rem: change of variable m-1 front`, lines 1900–1907), inheriting the hypotheses of Theorem 2.49 and `eq:front a` (lines 1845–1857, 1888–1895)
- **Misprints checked:** `paper_registry/misprints/Tran2021.md` (no misprint affects Remark 2.50)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `fe36cb86df7f09a9ca2d457b6362274bb6f708a17eda8ab07624b731418c7985`
- **Date:** 2026-12-13

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/books/Tran2021/chapter2-HJ.tex`, Section 2.7 (lines 1845–1857, 1888–1907):
- Ambient space: $\mathbb{R}^n$ with Euclidean norm $\lvert \cdot \rvert$.
- Hypotheses inherited from Theorem 2.49 / `\eqref{eq:front a}`: $a : \mathbb{R}^n \to \mathbb{R}$ satisfies $a \in \mathrm{BUC}(\mathbb{R}^n)$ and there exist $\alpha, \beta > 0$ such that $\alpha \le a(x) \le \beta$ for all $x \in \mathbb{R}^n$.
- Object: $m_1$ is the maximal solution of $a(x)\lvert Du \rvert = 1$ in $\mathbb{R}^n \setminus \{0\}$, $u(0) = 0$ (i.e. maximal subsolution of $H(x, p) = a(x)\lvert p \rvert$ at level $\mu = 1$).
- Conclusion (Remark 2.50, lines 1901–1906): for every $x \in \mathbb{R}^n$,
  $$m_1(x) = \inf \left\{ \int_0^T \frac{1}{a(\xi(s))}\,ds : \xi \in \mathrm{AC}([0, T], \mathbb{R}^n),\ \xi(0) = 0,\ \xi(T) = x,\ \lvert \xi'(s) \rvert \le 1 \text{ a.e.} \right\},$$
  where $T > 0$ is implicit in the book's change of variable from Theorem 2.49.

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_unitSpeed` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:75–83`; no project-defined structures appear in the hypotheses):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`; holds for $n = 0$ where $x = 0$ and both sides equal $0$). |
| `a` | `{a : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Front speed $a : \mathbb{R}^n \to \mathbb{R}$ (`eq:front a`, lines 1851–1857). |
| `α`, `β` | `{α β : ℝ}` | source | Uniform positive lower and upper bounds for $a$ (`eq:front a`, line 1855). |
| `ha_uc` | `(ha_uc : UniformContinuous a)` | source | Uniform continuity of $a$; with `haα`, `haβ` this is equivalent to $a \in \mathrm{BUC}(\mathbb{R}^n)$ (lines 1854–1855). |
| `hα` | `(hα : 0 < α)` | source | Strict positivity $\alpha > 0$ (which with `haα`, `haβ` at $0$ gives $0 < \beta$ and boundedness of $a$). |
| `haα` | `(haα : ∀ x, α ≤ a x)` | source | Uniform lower bound $\alpha \le a(x)$, guaranteeing $a(\xi(s)) \ge \alpha > 0$ everywhere. |
| `haβ` | `(haβ : ∀ x, a x ≤ β)` | source | Uniform upper bound $a(x) \le \beta$. |
| `x` | `(x : EuclideanSpace ℝ (Fin n))` | source | Evaluation point $x \in \mathbb{R}^n$ (line 1903). |

No `excess` hypotheses appear.

## Source against note and Note against Lean

1. **Formula and quantifiers:**
   - The Lean conclusion is `IsGLB {A | ∃ T : ℝ, 0 < T ∧ ∃ ξ, AbsolutelyContinuousOnInterval ξ 0 T ∧ ξ 0 = 0 ∧ ξ T = x ∧ (∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ‖deriv ξ s‖ ≤ 1) ∧ A = ∫ s in 0..T, 1 / a (ξ s)} (maximalSubsolution (fun y p => a y * ‖p‖) 1 x)`.
   - Matches Remark 2.50 (`chapter2-HJ.tex:1901–1906`) directly. Taking `0 < T` matches Theorem 2.49 and does not change the infimum at $x = 0$ (constant paths $\xi \equiv 0$ on $[0, T]$ give $T / a(0) \to 0$ as $T \to 0^+$), and is explicitly disclosed in `## Fidelity` item 2.
2. **Integrability, division by zero, and derivative junk check:**
   - Because `0 < α ≤ a (ξ s)` everywhere, `1 / a (ξ s)` never hits division by zero.
   - Because `ξ` is `AbsolutelyContinuousOnInterval` on `[0, T]` (hence continuous on `[0, T]`) and `a` is `UniformContinuous` (hence continuous) and bounded below by `α > 0`, `s ↦ 1 / a (ξ s)` is continuous on `[0, T]` and therefore genuinely `IntervalIntegrable` on `0..T` for every admissible path (no Bochner-integral junk value `0`).
   - Because `ξ` is absolutely continuous into finite-dimensional `EuclideanSpace ℝ (Fin n)`, `deriv ξ s` equals the true derivative a.e. on `(0, T)`.
   - Using `IsGLB` avoids any `sInf` junk value.
3. **Witness / constant dependence:** No existential constants or witnesses appear in the conclusion.
4. **Vacuity and boundary cases:**
   - Non-vacuous for every $n \ge 0$: for $a \equiv 1$ ($\alpha = \beta = 1$), both sides equal $\lVert x \rVert$.
   - For $x \ne 0$, the unit-speed straight segment $\xi(s) = (s / \lVert x \rVert) x$ on $[0, \lVert x \rVert]$ witnesses nonemptiness of the set, and every element is $\ge \lVert x \rVert / \beta > 0$. For $x = 0$ (including $n = 0$), constant paths give infimum $0 = m_1(0)$.
5. **Vault note and challenge config:** `vault/PDEBase/HamiltonJacobi/Front-Propagation-Unit-Speed-Formula.md` accurately matches Lean and Remark 2.50, discloses $T > 0$ and `IsGLB`, and `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json` registers the theorem with standard permitted axioms.

## Mechanical warnings from `mfg.py coherence`

- `python3 tools/mfg.py coherence` reports `coherence: 1400 notes, 0 problems` with zero mechanical warnings on `Front-Propagation-Unit-Speed-Formula` (no zero-argument `Prop` in its statement closure).
