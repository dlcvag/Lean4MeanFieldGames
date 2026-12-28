# Fidelity audit: `Effective-Hamiltonian-Inf-Sup`

Rechecked on 11 December 2026; the statement is unchanged. (Updated fingerprint `a42b6f4c9f4f53191c7fb7b0d8fb1d9097143263b9b7f700d61751f8de27dbd4`; `git diff 56487204 HEAD` confirms that only the missing wikilink `[[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]]` was added to line 17 of `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Inf-Sup.md`, leaving the mathematical statement, challenge, and Lean declarations unchanged.)

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Inf-Sup.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian` and `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isGreatest_effectiveHamiltonian` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianFormulas.lean:29-47`, proved in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianFormulas.lean:170-199`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianFormulas` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianFormulas.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Theorem 4.11 (`General representation for effective H`, lines 742–749; proof lines 751–771)
- **Fingerprint:** `db2c6a23473b1f1e554e6d43d0db0442520e6466a965fa32a9a9ef36b78ca44c`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Theorem 4.11 (`General representation for effective H`, lines 742–749):** Assume $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ satisfies `\eqref{H periodic}` ($\mathbb{Z}^n$-periodicity in $y$) and `\eqref{H coercive}` (uniform coercivity in $p$). Then for each fixed $p \in \mathbb{R}^n$,
  $$\overline{H}(p) = \inf \{c \in \mathbb{R} : \exists v \in C(\mathbb{T}^n),\ H(y, p + Dv(y)) \le c \text{ in } \mathbb{T}^n \text{ in viscosity sense}\}$$
  and
  $$\overline{H}(p) = \sup \{c \in \mathbb{R} : \exists v \in C(\mathbb{T}^n),\ H(y, p + Dv(y)) \ge c \text{ in } \mathbb{T}^n \text{ in viscosity sense}\}.$$

## Binder and hypothesis table

Every binder, hypothesis, and every field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` (identical across `isLeast_effectiveHamiltonian` and `isGreatest_effectiveHamiltonian`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n$ (lines 743, 746); also valid at $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ (line 743). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `continuous : Continuous (Function.uncurry H)` | `source` | Explicit continuity hypothesis $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ in Theorem 4.11 (line 743). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `source` | $\mathbb{Z}^n$-periodicity (`H periodic`, lines 72–74, Theorem 4.11 line 743). |
| `hH : IsPeriodicCoerciveHamiltonian H` — field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p` | `source` | Uniform coercivity (`H coercive`, lines 76–78, Theorem 4.11 line 743). |
| `(p : EuclideanSpace ℝ (Fin n))` | `source` | Fixed vector $p \in \mathbb{R}^n$ (Theorem 4.11, line 743). |

## Constants and witness dependencies

- In `isLeast_effectiveHamiltonian` and `isGreatest_effectiveHamiltonian`, the membership parts assert existence of a continuous $\mathbb{Z}^n$-periodic subsolution/supersolution `v` at level `effectiveHamiltonian hH p`, which depends on `n`, `H`, and `p` (matching Tran's cell solution at `p`); the lower/upper bound parts have no existential witnesses.

## Comparison checks

- **Source against note:** Faithful. Tran writes $\inf$ and $\sup$, whereas Lean uses `IsLeast` and `IsGreatest`, asserting attainment of both extrema (as proved in Tran's proof using the cell solution); $v \in C(\mathbb{T}^n)$ is represented as continuous $\mathbb{Z}^n$-periodic $v : \mathbb{R}^n \to \mathbb{R}$. Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021), Theorem 4.11.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Inf-Sup.md`, `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianFormulas.lean:29-47`, and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianFormulas.lean:170-199`. The PDE residual `H y (p + q) - c` matches subsolutions ($H(y, p + Dv) \le c$) and supersolutions ($H(y, p + Dv) \ge c$) with the right signs in `IsStaticViscositySubsolution` / `IsStaticViscositySupersolution`.
- **Vacuity and junk values:** Non-vacuous: take $n = 1$ (or $n = 0$), $H(y, q) = \|q\|^2$, $p = 0$, and $v \equiv 0$. Both sets contain `effectiveHamiltonian hH p`, and `IsLeast`/`IsGreatest` are formulated via membership and inequalities rather than `sInf`/`sSup`, so no empty-set junk value can arise; differentials are set-defined (`frechetSuperdiffWithin`/`frechetSubdiffWithin`), and no integral or division appears.
- **Readability and weak targets:** Clear, faithful pair strengthening $\inf$/$\sup$ to `IsLeast`/`IsGreatest`.
- **Challenge configuration:** Both `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian` and `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isGreatest_effectiveHamiltonian` are listed in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianFormulas.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` now reports `1204 notes, 0 problems` (the missing wikilink to `Smooth-Periodic-Function` was added in this revision). There are no zero-argument `Prop` definitions in the statement's closure.
