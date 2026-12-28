# Fidelity audit: `Effective-Hamiltonian-Inf-Max`

Rechecked on 11 December 2026; the statement is unchanged. (Updated fingerprint `d1520c898de48434107922ff6c65447bded0c9def753ec096ad1a7f85261f92c`; `git diff d5fdb4a3 HEAD` confirms that only the missing wikilink `[[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]]` was added to line 17 of `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Inf-Max.md`, leaving the mathematical statement, challenge, and Lean declarations unchanged.)

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Inf-Max.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isGLB_effectiveHamiltonian` and `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_eq_iInf_iSup` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean:31-50`, proved in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean:261-266, 304-310`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Theorem 4.13 (`sup-inf formula`, lines 908–915; proof lines 918–966; basic assumptions lines 32, 72–78)
- **Fingerprint:** `44146874b6fd6f1351783bcb07505e0ab75b6cfd2bde43fb6ee19b2e8d3b2444`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Standing assumptions (lines 32, 72–78) plus convexity (line 910):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous (line 32), $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`, lines 72–74), uniformly coercive in $p$ (`\eqref{H coercive}`, lines 76–78), and $p \mapsto H(y, p)$ is convex for every $y \in \mathbb{T}^n$ (line 910).
- **Theorem 4.13 (`sup-inf formula`, lines 908–915):** For each fixed $p \in \mathbb{R}^n$,
  $$\overline{H}(p) = \inf_{\phi \in C^1(\mathbb{T}^n)} \max_{y \in \mathbb{T}^n} H\bigl(y, p + D\phi(y)\bigr).$$

## Binder and hypothesis table

Every binder, hypothesis, and every field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` (identical across `isGLB_effectiveHamiltonian` and `effectiveHamiltonian_eq_iInf_iSup`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n$ (lines 32, 911); also valid at $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ (line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$ (Chapter 4 introduction, line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `source` | $\mathbb{Z}^n$-periodicity (`H periodic`, lines 72–74, Theorem 4.13 line 909). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p` | `source` | Uniform coercivity (`H coercive`, lines 76–78, Theorem 4.13 line 909). |
| `(hconv : ∀ y, ConvexOn ℝ Set.univ (H y))` | `source` | Convexity of $p \mapsto H(y, p)$ for every $y$ (Theorem 4.13, line 910). |
| `(p : EuclideanSpace ℝ (Fin n))` | `source` | Fixed vector $p \in \mathbb{R}^n$ (Theorem 4.13, line 911). |

## Constants and witness dependencies

- Neither `isGLB_effectiveHamiltonian` nor `effectiveHamiltonian_eq_iInf_iSup` introduces existential witnesses or derived constants; both directly characterize `effectiveHamiltonian hH p`.

## Comparison checks

- **Source against note:** Faithful. Both the greatest-lower-bound form (`IsGLB {c | ∃ φ ∈ C^1_per, ∀ y, H(y, p + ∇φ(y)) ≤ c} (H̄(p))`) and the explicit `⨅ φ, ⨆ y` formula match Theorem 4.13 (`sup-inf formula`), with $C^1(\mathbb{T}^n)$ modeled as `ContDiff ℝ 1 φ ∧ IsPeriodic φ` on $\mathbb{R}^n$. Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021), Theorem 4.13.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Inf-Max.md`, `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean:31-50`, and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean:261-266, 304-310`.
- **Vacuity and junk values:** Non-vacuous: take $n = 1$ (or $n = 0$), $H(y, q) = \|q\|^2$, $p = 0$, and test function $\varphi = 0$. `gradient φ y` is taken only on `ContDiff ℝ 1 φ`, so it is everywhere the genuine classical gradient. In `effectiveHamiltonian_eq_iInf_iSup`, each `y ↦ H y (p + gradient φ.1 y)` is continuous and $\mathbb{Z}^n$-periodic, hence bounded, so `⨆ y` is a genuine maximum over $\mathbb{R}^n$; and the subtype `{φ // ContDiff ℝ 1 φ ∧ IsPeriodic φ}` is nonempty (witnessed by `φ = 0`) and bounded below by `effectiveHamiltonian hH p`, so `⨅ φ` is genuine (non-junk). Likewise the set in `isGLB_effectiveHamiltonian` is nonempty (`c = ⨆ y, H y p`).
- **Readability and weak targets:** Clear, faithful pair giving both the `IsGLB` and `⨅ ⨆` forms of Theorem 4.13.
- **Challenge configuration:** Both `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isGLB_effectiveHamiltonian` and `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_eq_iInf_iSup` are listed in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` now reports `1204 notes, 0 problems` (the missing wikilink to `Smooth-Periodic-Function` was added in this revision). There are no zero-argument `Prop` definitions in the statement's closure.
