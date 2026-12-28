# Fidelity audit: `Cell-Problem-Nonuniqueness-Examples`

Rechecked on 11 December 2026; the statement is unchanged. (Updated fingerprint `3f4e64eb27be81409c229d613e1ddae38e1902ff70e73fd03df17cc2283b1fc1`; `git diff 779ae274 HEAD` confirms that only the missing wikilink `[[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]]` was added to line 17 of `vault/PDEBase/HamiltonJacobi/Cell-Problem-Nonuniqueness-Examples.md`, leaving the mathematical statement, challenge, and Lean declarations unchanged.)

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Cell-Problem-Nonuniqueness-Examples.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.example_cell_nonuniqueness_quadratic`, `PDEBase.HamiltonJacobi.example_cell_nonuniqueness_cos`, `PDEBase.HamiltonJacobi.existsUnique_ybar_ex3`, and `PDEBase.HamiltonJacobi.example_cell_nonuniqueness_cos_nonzero` (`Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.lean:35-100`, proved in `lean/PDEBase/HamiltonJacobi/CorrectorExamples/OneDimLift.lean:218` and `lean/PDEBase/HamiltonJacobi/CorrectorExamples/NonuniquenessExamples.lean:328, 385, 761`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.CorrectorExamples` (`Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Example 4.41 (`ex: nonuniqueness cell 1`, lines 2742–2761), Example 4.42 (`ex: nonuniqueness cell 2`, lines 2773–2822), and Example 4.43 (`ex: nonuniqueness cell 3`, lines 2827–2863)
- **Fingerprint:** `244f7abd615d54c0ac548a854288dbaf37fb2dfedb1edbb556810f8960f9fdfc`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4, Section `sec:nonuniqueness cell problem` (`chapter-periodic.tex`, lines 2727–2863):
- **Example 4.41 (`ex: nonuniqueness cell 1`, lines 2742–2761):** Let $H(y, p) = p \cdot (p - D\varphi(y))$ for $(y, p) \in \mathbb{T}^n \times \mathbb{R}^n$, where $\varphi \in C^1(\mathbb{T}^n)$ with $\varphi \neq 0$ (as noted in Tran to distinguish the two families up to constants). For any constants $C_1, C_2 \in \mathbb{R}$, both $v = C_1$ and $v = \varphi + C_2$ are classical (and viscosity) solutions of $Dv \cdot (Dv - D\varphi) = 0$ on $\mathbb{T}^n$, hence $\overline{H}(0) = 0$ and the cell problem has distinct families of solutions; moreover $\min\{C_1, \varphi + C_2\}$ is also a viscosity solution by inf-stability.
- **Example 4.42 (`ex: nonuniqueness cell 2`, lines 2773–2822):** For $n = 1$ and $H(y, p) = \lvert p \rvert - V(y)$ on $\mathbb{T} \times \mathbb{R}$ with $V(y) = 1 - \cos(4\pi y)$, define the $1$-periodic function $v_1$ on $[-1/2, 1/2]$ by $v_1(y) = \int_0^y V(x)\,dx = y - \sin(4\pi y)/(4\pi)$ for $y \in [0, 1/2]$ and $v_1(y) = -\int_0^y V(x)\,dx = -y + \sin(4\pi y)/(4\pi)$ for $y \in [-1/2, 0]$, and set $v_2(y) = v_1(y + 1/2)$. Both $v_1, v_2$ are $C^1(\mathbb{T})$ and solve $\lvert v' \rvert - V(y) = 0$, giving $\overline{H}(0) = 0$ and distinct families (as well as $\min\{v_1 + C_1, v_2 + C_2\}$).
- **Example 4.43 (`ex: nonuniqueness cell 3`, lines 2827–2863):** In the same setting with $p \in (0, 1)$, there exists a unique $\bar y \in (1/2, 1)$ satisfying $p = \int_0^{\bar y} V(y)\,dy - \int_{\bar y}^1 V(y)\,dy$. Defining $1$-periodic $v_1$ on $[\bar y - 1, \bar y]$ by $v_1(y) = \int_0^y V(x)\,dx - py$ on $[0, \bar y]$ and $v_1(y) = -\int_0^y V(x)\,dx - py$ on $[\bar y - 1, 0]$, and $v_2(y) = v_1(y + 1/2)$, both $v_1, v_2$ are continuous ($C^1$ away from $\bar y$, with a concave corner at $\bar y$) viscosity solutions of $\lvert p + v' \rvert - V(y) = 0$, giving $\overline{H}(p) = 0$ and non-uniqueness up to additive constants (and likewise $\min\{v_1 + C_1, v_2 + C_2\}$).

## Binder and hypothesis table

Every binder and hypothesis across all four theorems (note that `example_cell_nonuniqueness_cos` takes no binders or hypotheses):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `example_cell_nonuniqueness_quadratic`: `{n : ℕ}` | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ / $\mathbb{T}^n$ (lines 2745–2747); also holds when $n = 0$. |
| `example_cell_nonuniqueness_quadratic`: `{φ : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Prescribed $\varphi \in C^1(\mathbb{T}^n)$ (line 2747). |
| `example_cell_nonuniqueness_quadratic`: `(hφ : ContDiff ℝ 1 φ)` | `source` | $\varphi \in C^1(\mathbb{R}^n)$ (line 2747). |
| `example_cell_nonuniqueness_quadratic`: `(hφ_per : AnalysisBase.Domains.IsPeriodic φ)` | `source` | $\mathbb{Z}^n$-periodicity identifying $C^1(\mathbb{T}^n)$ on $\mathbb{R}^n$ (line 2747). |
| `example_cell_nonuniqueness_quadratic`: `(C₁ C₂ : ℝ)` | `source` | Arbitrary additive constants $C_1, C_2 \in \mathbb{R}$ (lines 2752–2753). |
| `example_cell_nonuniqueness_cos`: none | `source` | Closed theorem fixing $n = 1$, $V(y) = 1 - \cos(4\pi y)$, `correctorEx2V1`, `correctorEx2V2` (lines 2773–2816). |
| `existsUnique_ybar_ex3`: `{p : ℝ}` | `source` | Prescribed parameter $p \in (0, 1)$ (Example 4.43, line 2830). |
| `existsUnique_ybar_ex3`: `(hp0 : 0 < p)` | `source` | Lower bound $0 < p$ of $p \in (0, 1)$ (line 2830). |
| `existsUnique_ybar_ex3`: `(hp1 : p < 1)` | `source` | Upper bound $p < 1$ of $p \in (0, 1)$ (line 2830). |
| `example_cell_nonuniqueness_cos_nonzero`: `{p : ℝ}` | `source` | Prescribed parameter $p \in (0, 1)$ (line 2830). |
| `example_cell_nonuniqueness_cos_nonzero`: `{ybar : ℝ}` | `source` | Switching point $\bar y \in (1/2, 1)$ (line 2836). |
| `example_cell_nonuniqueness_cos_nonzero`: `(_hp0 : 0 < p)` | `source` | Lower bound $0 < p$ of $p \in (0, 1)$ (line 2830). |
| `example_cell_nonuniqueness_cos_nonzero`: `(_hp1 : p < 1)` | `source` | Upper bound $p < 1$ of $p \in (0, 1)$ (line 2830). |
| `example_cell_nonuniqueness_cos_nonzero`: `(hybar : ybar ∈ Set.Ioo (1 / 2 : ℝ) 1)` | `source` | $\bar y \in (1/2, 1)$ (line 2836). |
| `example_cell_nonuniqueness_cos_nonzero`: `(hbal : p = (∫ x in (0 : ℝ)..ybar, correctorPotentialCos x) - (∫ x in ybar..1, correctorPotentialCos x))` | `source` | Integral balance equation defining $\bar y$ (lines 2836–2839). |

## Constants and witness dependencies

- In `existsUnique_ybar_ex3`: the uniquely existing switching point `ybar ∈ Set.Ioo (1 / 2 : ℝ) 1` depends only on `p`, matching Example 4.43 (`lines 2836–2839`).
- In the other three theorems, there are no positive existential witnesses (`¬ ∃ c : ℝ, ...` asserts non-constancy of `v₁ - v₂`).

## Comparison checks

- **Source against note:** Faithful. As documented in the note's Statement and Fidelity sections (and in `docs/TRAN2021_PLAN.md`), the statements solve the explicit level-$0$ cell equations without invoking `effectiveHamiltonian`, omit the additional $\min$ solution family, drop $\varphi \neq 0$ in `example_cell_nonuniqueness_quadratic` (accordingly not claiming $u_1 - u_2$ nonconstant), and isolate existence/uniqueness of $\bar y$ as `existsUnique_ybar_ex3`. Minor metadata note: YAML front matter has `sources: []`, while the Fidelity section cites Tran (2021), Examples 4.41–4.43.
- **Note against Lean:** Exact match across `vault/PDEBase/HamiltonJacobi/Cell-Problem-Nonuniqueness-Examples.md`, `Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.lean:35-100`, `lean/PDEBase/Spec/HamiltonJacobi/CorrectorExamples.lean`, and the proved declarations in `OneDimLift.lean` and `NonuniquenessExamples.lean`. In 1D, functions on $\mathbb{T}$ are represented as $1$-periodic functions on $\mathbb{R}$ lifted via `y ↦ y 0` onto `EuclideanSpace ℝ (Fin 1)`, matching `Static-Viscosity-Solution`. Notice that in `CorrectorExamples.lean:51` `correctorEx3V1` shifts modulo $1$ into `[ybar - 1, ybar)` via `Int.fract (y - (ybar - 1)) + (ybar - 1)` with sign split at `0 ≤ r`, matching Tran's piecewise formula lines 2841–2848 identically (including continuity across `ybar` via `hbal`).
- **Vacuity and junk values:** Non-vacuous: `example_cell_nonuniqueness_quadratic` is satisfied by `φ = 0` (`n = 1`, `C₁ = C₂ = 0`); `example_cell_nonuniqueness_cos` has no hypotheses; `existsUnique_ybar_ex3` and `example_cell_nonuniqueness_cos_nonzero` are satisfied by `p = 1 / 2` and the unique `ybar` guaranteed by `existsUnique_ybar_ex3`. Classical `gradient` and `deriv` are applied only to functions simultaneously proved `ContDiff ℝ 1`, and integrals are interval integrals of the smooth function `correctorPotentialCos` over bounded intervals; no divisions by zero occur.
- **Readability and weak targets:** Clear, faithful explicit examples.
- **Challenge configuration:** All four theorem names are listed in `Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` now reports `1204 notes, 0 problems` (the missing wikilink to `Smooth-Periodic-Function` was added in this revision). There are no zero-argument `Prop` definitions in the closure of any of the four theorems.
