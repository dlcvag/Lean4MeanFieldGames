# Fidelity audit: `Linear-Correctors-Nonuniqueness`

Verdict: PASS

Rechecked on 15 December 2026; the statement is unchanged. The Lean declaration, challenge file, `## Statement`, and fingerprint (`2c324dbc32d57632459c61134a43c7725e640e08b7a55282ea704ab331edafd1`) are unchanged since commit `f7d44bf2`; `vault/PDEBase/HamiltonJacobi/Linear-Correctors-Nonuniqueness.md` tightened its title, `summary`, `## Why it matters`, and `## Fidelity` to clarify that non-uniqueness of the cell constant $c$ requires $H$ nonconstant (such as coercive with $n \ge 1$, failing for $H \equiv 0$) and is not itself part of the formal statement. All binder classifications and verdicts hold; `mfg.py coherence` reports `1561 notes, 0 problems`.

- **Note:** `vault/PDEBase/HamiltonJacobi/Linear-Correctors-Nonuniqueness.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.example_almostperiodic_linear_correctors` (`Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.lean:165-174`, proved in `lean/PDEBase/HamiltonJacobi/CorrectorExamples/OneDimUniqueness.lean:447-455`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.CorrectorExamples` (`Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-almostperiodic.tex`, Example 5.9 (lines 308–319; standing continuity assumption line 29)
- **Fingerprint:** `2c324dbc32d57632459c61134a43c7725e640e08b7a55282ea704ab331edafd1`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 5 (`chapter-almostperiodic.tex`):
- **Standing continuity assumption (line 29):** $H$ is continuous.
- **Example 5.9 (lines 308–319):** Assume $H(y, p) = H(p)$ depends only on $p$ and is coercive on $\mathbb{R}^n$, and consider the cell problem $H(Dv(y)) = c$ in $\mathbb{R}^n$ at $p = 0$. For every $q \in \mathbb{R}^n$, the linear function $v^q(y) := q \cdot y$ solves $H(Dv(y)) = H(q)$ in $\mathbb{R}^n$ (both classically and in the viscosity sense); hence without sublinearity the constant $c$ is not unique, and among $\{v^q\}$ only $v^0$ is sublinear (equivalently bounded).

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.example_almostperiodic_linear_correctors`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient spatial dimension $n$ of $\mathbb{R}^n$ (lines 29, 309, 314); also valid at $n = 0$. |
| `{H : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | $y$-independent Hamiltonian $H(p)$ on $\mathbb{R}^n$ (line 309). |
| `(_hH : Continuous H)` | `standing` | Standing continuity of $H$ in Chapter 5 (line 29); coercivity is dropped, making the statement slightly more general. |
| `(q : EuclideanSpace ℝ (Fin n))` | `source` | Slope vector $q \in \mathbb{R}^n$ defining $v_q(y) = \langle q, y \rangle$ (line 314). |

## Constants and witness dependencies

- No existential witnesses or derived constants appear in the conclusion (`vq` is defined explicitly as `fun y => inner ℝ q y`, and the constant level is `H q`).

## Comparison checks

- **Source against note:** Faithful. Coercivity of $H$ is omitted (which makes the result hold for all continuous $H$ and is noted in Fidelity), and boundedness `Bornology.IsBounded (Set.range vq) ↔ q = 0` is equivalent to sublinearity $\lvert v_q(y) \rvert / \lvert y \rvert \to 0$ for the linear function $v_q(y) = \langle q, y \rangle$. The source's remark that $c$ is non-unique without sublinearity follows by varying $q$. Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021), Example 5.9.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Linear-Correctors-Nonuniqueness.md`, `Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.lean:165-174`, and `lean/PDEBase/HamiltonJacobi/CorrectorExamples/OneDimUniqueness.lean:447-455`.
- **Vacuity and junk values:** Non-vacuous: take $n = 1$ (or $n = 0$), $H(p) = \|p\|^2$, and any $q \in \mathbb{R}^n$ (e.g., $q = 0$ or $q = e_0$). `vq` is globally smooth (`ContDiff ℝ 1`), so `gradient vq y` is the genuine classical gradient everywhere (`q`). No integrals, infima, suprema, or divisions appear.
- **Readability and weak targets:** Clear, faithful formalization of Example 5.9.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.example_almostperiodic_linear_correctors` is listed in `Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** Zero warnings or problems for `Linear-Correctors-Nonuniqueness`, and no zero-argument `Prop` definitions in its closure.
