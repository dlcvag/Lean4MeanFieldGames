# Fidelity audit: `Effective-Hamiltonian-Convex`

Rechecked on 11 December 2026; the statement is unchanged. (Updated fingerprint `094fc27ac6328fe6a32c3b090f116fa3f937a194b95ee84911cdddbceedd7cf1`; `git diff 89a506a7 HEAD` confirms that only the missing wikilink `[[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]]` was added to line 18 of `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Convex.md`, leaving the mathematical statement, challenge, and Lean declarations unchanged.)

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Convex.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.convexOn_effectiveHamiltonian`, `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian_ae`, and `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_neg` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean:57-84`, proved in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean:337-400`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Theorem 4.14 (`thm: H bar convex`, lines 973–977), Corollary 4.15 (`coro: formula H bar a.e.`, lines 999–1006), and Theorem 4.18 (lines 1170–1174; basic assumptions lines 32, 72–78)
- **Fingerprint:** `ea63ec02cfb73382772d8079560528333ba7391a3da9fa893392fc81cf6f7c57`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Standing assumptions (lines 32, 72–78) plus convexity:** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous, $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`), uniformly coercive in $p$ (`\eqref{H coercive}`), and $p \mapsto H(y, p)$ is convex for every $y \in \mathbb{T}^n$.
- **Theorem 4.14 (`thm: H bar convex`, lines 973–977):** $\overline{H}$ is convex on $\mathbb{R}^n$.
- **Corollary 4.15 (`coro: formula H bar a.e.`, lines 999–1006):** For each $p \in \mathbb{R}^n$, $\overline{H}(p) = \inf\{c \in \mathbb{R} : \exists v \in \mathrm{Lip}(\mathbb{T}^n),\ H(y, p + Dv(y)) \le c \text{ a.e. in }\mathbb{T}^n\}$.
- **Theorem 4.18 (lines 1170–1174):** If moreover $p \mapsto H(y, p)$ is even for every $y \in \mathbb{T}^n$, then $p \mapsto \overline{H}(p)$ is also convex and even.

## Binder and hypothesis table

Every binder, hypothesis, and every field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` across all three theorems:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n$ (lines 32, 975, 1002); also valid at $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ (line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$ (Chapter 4 introduction, line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `source` | $\mathbb{Z}^n$-periodicity (`H periodic`, lines 72–74, 974, 1000, 1171). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p` | `source` | Uniform coercivity (`H coercive`, lines 76–78, 974, 1000, 1171). |
| `(hconv : ∀ y, ConvexOn ℝ Set.univ (H y))` | `source` | Convexity of $p \mapsto H(y, p)$ for every $y$ (lines 975, 1001, 1172). |
| `isLeast_effectiveHamiltonian_ae` & `effectiveHamiltonian_neg`: `(p : EuclideanSpace ℝ (Fin n))` | `source` | Fixed vector $p \in \mathbb{R}^n$ (line 1002, 1173). |
| `effectiveHamiltonian_neg`: `(heven : ∀ y p, H y (-p) = H y p)` | `source` | Evenness of $p \mapsto H(y, p)$ for every $y$ (Theorem 4.18, line 1172). |

## Constants and witness dependencies

- In `convexOn_effectiveHamiltonian` and `effectiveHamiltonian_neg`, there are no existential witnesses.
- In `isLeast_effectiveHamiltonian_ae`, the existential `v : EuclideanSpace ℝ (Fin n) → ℝ` and `K : ℝ≥0` witnessing membership in the subsolution set depend on `n`, `H`, and `p` (e.g., the periodic Lipschitz cell solution), matching Corollary 4.15.

## Comparison checks

- **Source against note:** Faithful. Theorem 4.14 states convexity (Lean gives full `ConvexOn ℝ Set.univ`, equivalent for continuous $\overline{H}$ to midpoint convexity); Corollary 4.15 writes $\inf$, while Lean proves `IsLeast` (showing the infimum is attained, as is true by existence of a Lipschitz cell solution); Theorem 4.18 states "convex and even", and Lean proves evenness alongside convexity in part 1. Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021).
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Convex.md`, `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean:57-84`, and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean:337-400`.
- **Vacuity and junk values:** Non-vacuous: take $n = 1$ (or $n = 0$) and $H(y, p) = \frac{1}{2}\|p\|^2$, which is periodic, coercive, convex, and even in $p$. In `isLeast_effectiveHamiltonian_ae`, `gradient v y` is evaluated `∀ᵐ y ∂volume` for globally Lipschitz `v`; by Rademacher's theorem the set where `v` fails to be differentiable has Lebesgue measure zero, so the junk `gradient = 0` off differentiability points cannot alter the a.e. inequality. Using `IsLeast` avoids any empty-set `sInf ∅ = 0` junk value.
- **Readability and weak targets:** Clear, faithful statements matching Section 4.4 of Tran.
- **Challenge configuration:** All three declarations are listed in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` now reports `1204 notes, 0 problems` (the missing wikilink to `Smooth-Periodic-Function` was added in this revision). There are no zero-argument `Prop` definitions in the closure of any of the three theorems.
