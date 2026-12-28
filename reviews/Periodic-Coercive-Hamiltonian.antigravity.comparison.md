# Fidelity audit: `Periodic-Coercive-Hamiltonian`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Periodic-Coercive-Hamiltonian.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian`, `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.mk` (`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43-48`)
- **Challenge:** none (specification structure in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Chapter 4 continuity assumption (line 32) and Basic assumptions `\eqref{H periodic}` and `\eqref{H coercive}` (lines 71–78)
- **Fingerprint:** `66140b87fd3ba2c4601525983da029eaf93fad47602112ba7bafcc08f425f636`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Continuity (line 32):** $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is continuous.
- **Basic assumptions (lines 71–78):**
  - `\eqref{H periodic}` (lines 72–74): $y \mapsto H(y, p)$ is $\mathbb{Z}^n$-periodic, i.e., $H(y, p) = H(y + k, p)$ for $k \in \mathbb{Z}^n$.
  - `\eqref{H coercive}` (lines 76–78): $\lim_{\lvert p \rvert \to \infty} H(y, p) = +\infty$ uniformly for $y \in \mathbb{R}^n$.

## Binder and hypothesis table

Every parameter and field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` (and constructor `IsPeriodicCoerciveHamiltonian.mk`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient Euclidean dimension $n$ of $\mathbb{R}^n$ (lines 32, 73, 77); also valid at $n = 0$. |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ (line 32). |
| Field `continuous : Continuous (Function.uncurry H)` | `standing` | Joint continuity of $H$ on $\mathbb{R}^n \times \mathbb{R}^n$ (Chapter 4 introduction, line 32). |
| Field `periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)), H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `source` | $\mathbb{Z}^n$-periodicity in the first variable (`\eqref{H periodic}`, lines 72–74). |
| Field `coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p` | `source` | Uniform coercivity in $p$, with $R$ independent of $y$ (`\eqref{H coercive}`, lines 76–78). |

## Five definition verdicts

1. **Body — PASS:** `structure IsPeriodicCoerciveHamiltonian ... : Prop` with fields `continuous`, `periodic`, and `coercive` (and default constructor `.mk`) bundles Tran's joint continuity (line 32), $\mathbb{Z}^n$-periodicity in $y$ (`\eqref{H periodic}`, lines 72–74), and uniform-in-$y$ coercivity as $\|p\| \to \infty$ (`\eqref{H coercive}`, lines 76–78). Quantifier order `∀ M, ∃ R, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` ensures uniformity in $y$.
2. **Carrier or type — PASS:** `Prop`-valued structure on `{n : ℕ}` and `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ`. Follows the explicit Euclidean setting of section 14 of `plan.md` (representing $\mathbb{T}^n$ via $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$) and behaves cleanly at $n = 0$ (where `coercive` holds vacuously for $R = 1$, as Behaviour notes).
3. **Well-definedness independent of representatives — PASS:** Pure pointwise predicate on the function $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$; no quotient classes or almost-everywhere representatives enter.
4. **Characterization vs mere consistency — PASS:** Exact logical characterization of Tran's Chapter 4 standing assumptions (continuity + `\eqref{H periodic}` + `\eqref{H coercive}`). Writing uniform coercivity directly in $M$–$R$ form is equivalent to $\lim_{\lvert p \rvert \to \infty} \inf_{y \in \mathbb{R}^n} H(y, p) = +\infty$ without invoking `sInf`.
5. **Dependence on arbitrary choice — PASS:** Pure `Prop` structure of three analytic/algebraic conditions. No `Classical.choose`, `Classical.epsilon`, `sInf`, `sSup`, derivative, integral, or division appears; no junk values exist.

## Comparison checks

- **Source against note:** Faithful. Note cites Tran's Chapter 4 basic assumptions (`chapter-periodic.tex`, lines 71–78; note writes lines 68–77, minor one-line boundary difference at `\end{equation}`), explicitly documents the bundling of standing continuity (line 32) with periodicity and uniform coercivity, the $\mathbb{Z}^n$-periodic Euclidean representation, and the $n = 0$ degenerate case. Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021).
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Periodic-Coercive-Hamiltonian.md` and `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:39-48` (covering both the structure and its `.mk` constructor).
- **Vacuity and junk values:** Non-vacuous and non-trivial: $H(y, p) = \frac{1}{2}\|p\|^2 - V(y)$ for continuous $\mathbb{Z}^n$-periodic $V$ satisfies all three fields (`isPeriodicCoerciveHamiltonian_half_sq_sub`), whereas $H(y, p) = -\|p\|$ fails `coercive`. No junk values occur.
- **Readability:** Clear, concise `Spec/` structure with accurate docstring.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports no warnings or failures for `Periodic-Coercive-Hamiltonian` and no zero-argument `Prop` definitions in its closure.
