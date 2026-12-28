# Fidelity audit: `Effective-Hamiltonian-Properties`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Properties.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_rough_bounds`, `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_coercive`, `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.continuous_effectiveHamiltonian`, `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.lipschitzWith_effectiveHamiltonian`, and `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.lipschitzOnWith_effectiveHamiltonian` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:60-101`, proved in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:313-702`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonian` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonian.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Theorem 4.9 (`coninuity & coercivity`, lines 656–730; rough bounds `\eqref{eq: rough bounds for H bar}`, lines 682–684) and Corollary 4.10 (`cor: H bar locally Lip`, lines 734–738)
- **Fingerprint:** `68684fdee38262de404667f5acf8fbabf2085e942fecf4d286a4a01e769c7430`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Theorem 4.9 (`coninuity & coercivity`, lines 656–730) & `\eqref{eq: rough bounds for H bar}` (lines 682–684):** Assume $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ satisfies `\eqref{H periodic}` and `\eqref{H coercive}`. Then:
  1. For all $p \in \mathbb{R}^n$, $\min_{y \in \mathbb{T}^n} H(y, p) \le \overline{H}(p) \le \max_{y \in \mathbb{T}^n} H(y, p)$.
  2. $\overline{H} : \mathbb{R}^n \to \mathbb{R}$ is coercive ($\lim_{\lvert p \rvert \to \infty} \overline{H}(p) = +\infty$) and continuous.
  3. If $p \mapsto H(y, p)$ is $C$-Lipschitz for every $y \in \mathbb{T}^n$, then $p \mapsto \overline{H}(p)$ is Lipschitz (in fact with constant at most $C$, line 727).
- **Corollary 4.10 (`cor: H bar locally Lip`, lines 734–738):** Under the same assumptions, if $p \mapsto H(y, p)$ is locally Lipschitz uniformly in $y \in \mathbb{T}^n$, then $p \mapsto \overline{H}(p)$ is locally Lipschitz.

## Binder and hypothesis table

Every binder, hypothesis, and every field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` across all five declarations:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` (all five theorems) | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n$ (lines 657, 683, 735); also valid at $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` (all five) | `source` | Hamiltonian $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ (lines 657, 735). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `continuous : Continuous (Function.uncurry H)` | `source` | Explicit continuity $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ (lines 657, 735). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `source` | $\mathbb{Z}^n$-periodicity (`H periodic`, lines 72–74, 657, 735). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p` | `source` | Uniform coercivity (`H coercive`, lines 76–78, 657, 735). |
| `effectiveHamiltonian_rough_bounds`: `(p : EuclideanSpace ℝ (Fin n))` | `source` | Arbitrary vector $p \in \mathbb{R}^n$ (`eq: rough bounds for H bar`, line 683). |
| `lipschitzWith_effectiveHamiltonian`: `{C : ℝ≥0}` and `(hLip : ∀ y, LipschitzWith C (H y))` | `source` | Uniform $C$-Lipschitz continuity of $p \mapsto H(y, p)$ in $p$ (Theorem 4.9, line 660). |
| `lipschitzOnWith_effectiveHamiltonian`: `(hLip : ∀ R : ℝ, ∃ L : ℝ≥0, ∀ y, LipschitzOnWith L (H y) (closedBall (0 : EuclideanSpace ℝ (Fin n)) R))` | `source` | Local Lipschitz continuity of $p \mapsto H(y, p)$ on closed balls, uniformly in $y$ (Corollary 4.10, line 736). |

## Constants and witness dependencies

- `effectiveHamiltonian_coercive`: the threshold radius `R` depends on `n`, `H`, and `M`, matching $\lim_{\lvert p \rvert \to \infty} \overline{H}(p) = +\infty$.
- `lipschitzWith_effectiveHamiltonian`: preserves the exact input Lipschitz constant `C : ℝ≥0` (matching line 727 of Tran's proof).
- `lipschitzOnWith_effectiveHamiltonian`: for each `ρ : ℝ`, the Lipschitz constant `L : ℝ≥0` on `closedBall 0 ρ` depends on `n`, `H`, and `ρ`, matching Corollary 4.10.
- `effectiveHamiltonian_rough_bounds` and `continuous_effectiveHamiltonian`: introduce no existential constants.

## Comparison checks

- **Source against note:** Faithful. Tran writes $\min/\max$ over $\mathbb{T}^n$, while Lean uses `⨅`/`⨆` over $\mathbb{R}^n$ (which attain the same minimum/maximum by periodicity and continuity); coercivity is written in standard $M$–$R$ form; global Lipschitz preserves constant $C$ explicitly; and local Lipschitz uniformly in $y$ is formulated on all closed balls `closedBall 0 R`, which is equivalent to bounded-set local Lipschitzness on finite-dimensional $\mathbb{R}^n$. Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021), Theorem 4.9 and Corollary 4.10.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Properties.md`, `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:60-101`, and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:313-702`.
- **Vacuity and junk values:** Non-vacuous: take $n = 1$ (or $n = 0$), $H(y, p) = \|p\|^2$ for parts 1–3 and 5, and $H(y, p) = \|p\|$ for part 4. In `effectiveHamiltonian_rough_bounds`, $y \mapsto H(y, p)$ is continuous and $\mathbb{Z}^n$-periodic, hence bounded above and below on nonempty `EuclideanSpace ℝ (Fin n)`, so `⨅ y, H y p` and `⨆ y, H y p` are genuine attained extrema, not unbounded-set junk values. Negative radii `R < 0` or `ρ < 0` yield empty closed balls cleanly. `effectiveHamiltonian hH` is well-defined under `hH`.
- **Readability and weak targets:** Clear, faithful collection of Theorem 4.9 and Corollary 4.10.
- **Challenge configuration:** All five theorem names are listed in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonian.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** Zero warnings or problems for `Effective-Hamiltonian-Properties`, and no zero-argument `Prop` definitions in its closure.
