# Fidelity audit: `Standard-Mollifier`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Standard-Mollifier.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsStandardMollifier` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:82-83`)
- **Challenge:** none (library specification definition in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/appendix-HJ-notions.tex` (lines 60–63, 146–149) and `literature/books/Tran2021/chapter-weakkam.tex` (line 1179)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `869eb20cd3d255849110cb3d2bd8f96f0b22422f19c9dda42ed768e18092d850`
- **Date:** 2026-12-13

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/appendix-HJ-notions.tex` (lines 60–63, 146–149) and `literature/books/Tran2021/chapter-weakkam.tex` (line 1179):
- A function $\eta : \mathbb{R}^n \to \mathbb{R}$ is a standard mollifier if $\eta \in C^\infty_c(\mathbb{R}^n, [0, \infty))$, $\operatorname{supp}(\eta) \subset B(0, 1)$ (where $B(0, 1) = \{y \in \mathbb{R}^n : \lvert y \rvert < 1\}$ is the open unit ball, lines 60–62), and $\int_{\mathbb{R}^n} \eta(x)\,dx = 1$.

## Binder and parameter table

Every binder of `PDEBase.HamiltonJacobi.IsStandardMollifier` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:82-83`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `source` | Spatial dimension $n \ge 0$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `(ρ : EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Candidate standard mollifier $\rho : \mathbb{R}^n \to \mathbb{R}$ (`appendix-HJ-notions.tex`, lines 146–149). |

## Separate definition verdicts

1. **Body — PASS:**
   `ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ tsupport ρ ⊆ Metric.ball 0 1 ∧ ∫ x, ρ x = 1`.
   Matches all four conditions verbatim: smooth ($C^\infty$), nonnegative, topological support contained in the open unit ball `Metric.ball 0 1` (which in finite-dimensional `EuclideanSpace ℝ (Fin n)` automatically implies `HasCompactSupport ρ`, since `tsupport ρ` is closed and contained in `Metric.closedBall 0 1`), and total integral `1`.
2. **Carrier / type — PASS:**
   `Prop` predicate on `EuclideanSpace ℝ (Fin n) → ℝ`.
3. **Well-defined independently of representatives — PASS:**
   Direct predicate on Euclidean functions with no quotient representatives involved.
4. **Characterizes what the source means — PASS:**
   Exact characterization of Tran's standard mollifier (`appendix-HJ-notions.tex`, lines 146–149), excluding full-radius bumps whose topological support is the closed unit ball `Metric.closedBall 0 1` (`docs/SPEC_CHANGES.md`, 13 December 2026) and remaining satisfiable for every $n \ge 0$ (e.g., normalized $C^\infty$ bump supported in $\overline{B}(0, 1/2)$ for $n \ge 1$, and constant `1` for $n = 0$).
5. **Dependence on arbitrary choice / junk values — PASS:**
   No `Classical.choose` is used. Smoothness and compact support inside `Metric.ball 0 1` guarantee integrability of `ρ`, so `∫ x, ρ x = 1` is a genuine Bochner integral with no junk value.

## Vault note and mechanical `mfg.py coherence` check

- `vault/PDEBase/HamiltonJacobi/Standard-Mollifier.md` matches the Lean definition accurately across `## Statement`, `## Fidelity`, and the examples in item 4 (minor non-blocking 3-line offset in `## Fidelity` item 1: cites `chapter-weakkam.tex` line `1176`, which sits at line `1179`).
- `python3 tools/mfg.py coherence` reports `coherence: 1531 notes, 0 problems` with zero mechanical warnings on `Standard-Mollifier`.
