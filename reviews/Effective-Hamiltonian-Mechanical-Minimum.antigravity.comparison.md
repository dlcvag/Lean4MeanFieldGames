# Fidelity audit: `Effective-Hamiltonian-Mechanical-Minimum`

Rechecked on 11 December 2026; the statement is unchanged. (Updated fingerprint `4bab09a63340ff80c180315bf9ed72b0c16cc96ea93e7cdb1e435a4a8d7eee88`; `git diff d94e4db4 HEAD` confirms that only the missing wikilink `[[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]]` was added to line 17 of `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Mechanical-Minimum.md`, leaving the mathematical statement, challenge, and Lean declarations unchanged.)

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Mechanical-Minimum.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_half_sq_sub` and `PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean:88-107`, proved in `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean:419-456`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex` (`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Lemma 4.21 (`lem: flat part H bar`, lines 1199–1234)
- **Fingerprint:** `f31513b0b9e3239847c1969b782a4a6bcb177c79223bbe0181e1395925aa04b7`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Lemma 4.21 (`lem: flat part H bar`, lines 1207–1211) & setup/proof (lines 1199–1234):** Assume $H(y, p) = \frac{1}{2}\lvert p \rvert^2 - V(y)$ for $(y, p) \in \mathbb{T}^n \times \mathbb{R}^n$, where $V \in C(\mathbb{T}^n)$ satisfies $\min_{\mathbb{T}^n} V = 0$ (equivalently $V(y) \ge 0$ everywhere and $V(y_0) = 0$ at some $y_0$). Then $\min_{\mathbb{R}^n} \overline{H} = 0$, attained at $0$ ($\overline{H}(0) = 0$ and $\overline{H}(p) \ge 0$ for every $p$, proof line 1233).

## Binder and hypothesis table

Every binder, hypothesis, and every field of `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian` across `isPeriodicCoerciveHamiltonian_half_sq_sub` and `effectiveHamiltonian_half_sq_sub`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ and $\mathbb{T}^n$ (lines 1202, 1208); also valid at $n = 0$. |
| `{V : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Potential energy $V$ (Lemma 4.21, line 1209). |
| `(hV : Continuous V)` | `source` | Continuity $V \in C(\mathbb{T}^n)$ (Lemma 4.21, line 1209). |
| `isPeriodicCoerciveHamiltonian_half_sq_sub`: `(hVp : IsPeriodic V)` | `source` | $\mathbb{Z}^n$-periodicity of $V$ identifying $C(\mathbb{T}^n)$ (line 1209). |
| `effectiveHamiltonian_half_sq_sub`: `hH : IsPeriodicCoerciveHamiltonian (fun y p => 1 / 2 * ‖p‖ ^ 2 - V y)` — field `continuous` | `source` | Continuity of $H$ from $V \in C(\mathbb{T}^n)$ (lines 1208–1209; needed to form `effectiveHamiltonian hH`). |
| `effectiveHamiltonian_half_sq_sub`: `hH : IsPeriodicCoerciveHamiltonian (fun y p => 1 / 2 * ‖p‖ ^ 2 - V y)` — field `periodic` | `source` | $\mathbb{Z}^n$-periodicity of $H$ (equivalently $V$, line 1209; supplied by `isPeriodicCoerciveHamiltonian_half_sq_sub`). |
| `effectiveHamiltonian_half_sq_sub`: `hH : IsPeriodicCoerciveHamiltonian (fun y p => 1 / 2 * ‖p‖ ^ 2 - V y)` — field `coercive` | `source` | Uniform coercivity of $\frac{1}{2}\|p\|^2 - V(y)$ (guaranteed by part 1 and needed to form `effectiveHamiltonian hH`). |
| `effectiveHamiltonian_half_sq_sub`: `(hVnn : ∀ y, 0 ≤ V y)` | `source` | Nonnegativity part of $\min_{\mathbb{T}^n} V = 0$ (line 1209). |
| `effectiveHamiltonian_half_sq_sub`: `{y₀ : EuclideanSpace ℝ (Fin n)}` and `(hy₀ : V y₀ = 0)` | `source` | Attainment point $y_0$ with $V(y_0) = 0$ completing $\min_{\mathbb{T}^n} V = 0$ (line 1209, 1224). |

## Constants and witness dependencies

- Neither `isPeriodicCoerciveHamiltonian_half_sq_sub` nor `effectiveHamiltonian_half_sq_sub` introduces existential constants or witnesses.

## Comparison checks

- **Source against note:** Faithful. Part 1 makes explicit that the mechanical Hamiltonian $H(y, p) = \frac{1}{2}\|p\|^2 - V(y)$ satisfies `IsPeriodicCoerciveHamiltonian` when $V$ is continuous and periodic (implicit in Tran); part 2 formulates $\min_{\mathbb{T}^n} V = 0$ cleanly as `(∀ y, 0 ≤ V y)` plus a minimizer `y₀` with `V y₀ = 0`, and expresses $\min_{\mathbb{R}^n} \overline{H} = 0$ (with attainment at $0$ as established in Tran's proof line 1233) as `effectiveHamiltonian hH 0 = 0 ∧ ∀ p, 0 ≤ effectiveHamiltonian hH p`. Note that passing `hH` directly in part 2 encodes periodicity of $V$ (since periodicity of $y \mapsto \frac{1}{2}\|p\|^2 - V(y)$ at $p = 0$ is periodicity of $V$), and `hH` is supplied for any periodic $V$ by part 1. Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021), Lemma 4.21.
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Mechanical-Minimum.md`, `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean:88-107`, and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.lean:419-456`.
- **Vacuity and junk values:** Non-vacuous: take $n = 1$, $V(y) = 1 - \cos(2\pi y_0)$ (or $V \equiv 0$, $y_0 = 0$), and $hH$ from part 1 (also valid at $n = 0$). No derivatives, integrals, infima, suprema, or variable divisions appear (`1 / 2` is constant division by $2$), and `effectiveHamiltonian hH` is well-defined under `hH`.
- **Readability and weak targets:** Clear, faithful pair covering both the standing-assumption check and Lemma 4.21's minimum characterization.
- **Challenge configuration:** Both `PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_half_sq_sub` and `PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub` are listed in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianConvex.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` now reports `1204 notes, 0 problems` (the missing wikilink to `Smooth-Periodic-Function` was added in this revision). There are no zero-argument `Prop` definitions in the statement's closure.
