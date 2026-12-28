# Fidelity audit: `Effective-Hamiltonian-Large-Time`

Rechecked on 11 December 2026; the statement is unchanged. (Updated fingerprint `bc8a173ea2b524f0b4254fbfeceba79be42c9b7f435e2cb5cfac0361d21157e0`; `git diff 59bbf820 HEAD` confirms that only the missing wikilink `[[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]]` was added to line 21 of `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Large-Time.md`, leaving the mathematical statement, challenge, and Lean declarations unchanged.)

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Large-Time.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.abs_add_effectiveHamiltonian_mul_le` and `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_effectiveHamiltonian` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.lean:91-119`, proved in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.lean:615-662`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Theorem 4.12 (`thm:H bar large time average`, statement lines 804–819, first proof lines 821–845; basic assumptions lines 32, 72–78)
- **Fingerprint:** `07a5c8c2651b60ed8c0cae14021372762c157182e7d73fd38b959cac3c2f75dc`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Standing assumptions (lines 32, 72–78):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous (line 32), $\mathbb{Z}^n$-periodic in $y$ (`\eqref{H periodic}`, lines 72–74), and coercive uniformly in $y$ (`\eqref{H coercive}`, lines 76–78).
- **Theorem 4.12 (`thm:H bar large time average`, lines 804–819) & first proof (lines 821–845):** Fix $p \in \mathbb{R}^n$. Let $w(y, t)$ be the unique viscosity solution of $w_t + H(y, p + Dw) = 0$ in $\mathbb{T}^n \times (0, \infty)$ with $w(y, 0) = 0$ on $\mathbb{T}^n$. For any cell solution $v \in \mathrm{Lip}(\mathbb{T}^n)$ with $C = \|v\|_{L^\infty(\mathbb{T}^n)}$, comparison with $v(y) - \overline{H}(p) t \pm C$ gives $\lvert w(y, t) + \overline{H}(p) t \rvert \le 2 C$, and hence $\lim_{t \to \infty} w(y, t) / t = -\overline{H}(p)$ uniformly for $y \in \mathbb{T}^n$.

## Binder and hypothesis table

Every binder, hypothesis, and every field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` across `abs_add_effectiveHamiltonian_mul_le` and `tendstoUniformly_effectiveHamiltonian`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n$ (lines 32, 806, 810); also valid at $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ (line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$ (Chapter 4 introduction, line 32). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `source` | $\mathbb{Z}^n$-periodicity (`H periodic`, lines 72–74, Theorem 4.12 line 805). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p` | `source` | Uniform coercivity (`H coercive`, lines 76–78, Theorem 4.12 line 805). |
| `p : EuclideanSpace ℝ (Fin n)` | `source` | Fixed parameter $p \in \mathbb{R}^n$ (Theorem 4.12, line 806). |
| `{w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Solution $w(t, y)$ of the Cauchy problem (`(t, y)` convention matching `IsViscositySolution`, line 814). |
| `(hw : IsViscositySolution (Ioi 0) (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)` | `source` | $w$ is a viscosity solution of $w_t + H(y, p + Dw) = 0$ on $(0, \infty) \times \mathbb{R}^n$ (line 810). |
| `(hw_cont : ∀ T, ContinuousOn w (Icc 0 T ×ˢ univ))` | `source` | Continuity of $w$ on finite strips $[0, T] \times \mathbb{R}^n$ (weakening `BUC` of Tran's Cauchy solution; vacuously true for $T < 0$). |
| `(hw_bdd : ∀ T, Bornology.IsBounded (w '' (Icc 0 T ×ˢ univ)))` | `source` | Boundedness of $w$ on finite strips $[0, T] \times \mathbb{R}^n$ (from `BUC`; vacuously true for $T < 0$). |
| `(hw0 : ∀ y, w (0, y) = 0)` | `source` | Zero initial datum $w(0, y) = 0$ (line 811). |
| `abs_add_effectiveHamiltonian_mul_le`: `{v : EuclideanSpace ℝ (Fin n) → ℝ}`, `(hv_cont : Continuous v)`, `(hv_per : IsPeriodic v)`, `(hv : IsCellSolution H p (effectiveHamiltonian hH p) v)` | `source` | Periodic cell solution $v$ at $p$ (first proof line 827, automatically Lipschitz by coercivity). |
| `abs_add_effectiveHamiltonian_mul_le`: `{M : ℝ}`, `(hM : ∀ y, abs (v y) ≤ M)` | `source` | Uniform bound $\lvert v(y) \rvert \le M$ generalizing $C = \|v\|_{L^\infty(\mathbb{T}^n)}$ in line 833. |

## Constants and witness dependencies

- Neither conclusion introduces existential constants or witnesses: `abs_add_effectiveHamiltonian_mul_le` asserts the explicit quantitative bound `2 * M` for every `t ≥ 0` and `y`, and `tendstoUniformly_effectiveHamiltonian` asserts uniform convergence to `-effectiveHamiltonian hH p` as `t → ∞`.

## Comparison checks

- **Source against note:** Faithful. As documented transparently in the note's Fidelity section, existence, uniqueness, and periodicity/uniform continuity of $w$ are omitted from hypotheses (applying to any viscosity solution $w$ that is continuous and bounded on strips $[0, T] \times \mathbb{R}^n$, making both statements strictly stronger); part 1 captures the first proof's explicit $O(1)$ error bound $\lvert w(t, y) + \overline{H}(p) t \rvert \le 2 M$, and part 2 states the uniform large-time average limit of Theorem 4.12. Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021).
- **Note against Lean:** Exact match across `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Large-Time.md`, `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.lean:91-119`, and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.lean:615-662`. Note that `Ioi 0` is open so `IsViscositySolution` uses interior tests on $(0, \infty) \times \mathbb{R}^n$, and `(InnerProductSpace.toDual ℝ ...).symm q` passes the spatial gradient vector to `H y (p + ·)`.
- **Vacuity and junk values:** Non-vacuous: take $n = 1$ (or $n = 0$), $H(y, q) = \|q\|^2$, $p = 0$, $w \equiv 0$, $v \equiv 0$, $M = 0$. Division `w (t, y) / t` occurs only inside `TendstoUniformly ... atTop`, where $t \to +\infty$, so the value at $t = 0$ is irrelevant. `effectiveHamiltonian hH p` is the unique cell constant under `hH`, and `fderiv` in `IsViscositySolution` is taken only on globally `C¹` test functions.
- **Readability and weak targets:** Clear, faithful pair capturing both the sharp quantitative bound of the first proof and the full Theorem 4.12 limit.
- **Challenge configuration:** Both `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.abs_add_effectiveHamiltonian_mul_le` and `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_effectiveHamiltonian` are listed in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` now reports `1204 notes, 0 problems` (the missing wikilink to `Smooth-Periodic-Function` was added in this revision). There are no zero-argument `Prop` definitions in the statement's closure.
