# Audit comparison: `BD-Smooth-Strict-Approximation`

Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged.

## Source reconstruction (before reading note and Lean)

- **Source:** Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), pp. 14 and 17 (regularization with convergence of total strains; analogous to Evans–Gariepy Theorem 5.3 for $BV$).
- **Premises and statement in source:**
  - Let $\Omega \subseteq \mathbb{R}^d$ be an open set and $u \in BD(\Omega)$.
  - Conclusion: There exists a sequence $(v_n)$ in $BD(\Omega) \cap C^\infty(\Omega; \mathbb{R}^d)$ such that $\|v_n - u\|_{L^1(\Omega)} \to 0$ and $|\varepsilon(v_n)|(\Omega) \to |\varepsilon(u)|(\Omega)$.

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.bd_smooth_strict_approximation` in `Challenges.AnalysisBase.BoundedVariation.DeformationStructure`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $N$ of $\mathbb{R}^N$ (extended to include $d = 0$ per `plan.md` section 14; at $d = 0$ taking $v_n = u$ is constant and smooth). |
| `{Ω : Set (E d)}` | source | Open domain $\Omega \subseteq \mathbb{R}^d$ (no boundedness or boundary regularity assumed). |
| `(hΩ : IsOpen Ω)` | source | Openness of $\Omega$ (needed for the partition of unity and local mollification inside $\Omega$). |
| `{u : E d → E d}` | source | Vector field $u$ on $\Omega$. |
| `(hu : MemBD Ω u)` | source | $u \in BD(\Omega)$ hypothesis. |

## Statement, witnesses, and fidelity check

- **Note vs. Lean/Challenge:** `AnalysisBase.BoundedVariation.bd_smooth_strict_approximation` in `Challenges/AnalysisBase/BoundedVariation/DeformationStructure.lean` matches the note's generated signature verbatim.
- **Witnesses:** The approximating sequence `v : ℕ → E d → E d` depends on `(d, Ω, u)`, matching strict smooth approximation for $BD(\Omega)$ (and the $BV$ analogue `BV-Smooth-Strict-Approximation`).
- **Vacuity and junk values:** Satisfiable by $\Omega = B(0, 1)$, $u = 0$, $v_n = 0$. `MemBD Ω u` and `MemBD Ω (v n)` ensure all $L^1$ norms and total deformations are finite and genuine.
- **Coherence warnings:** `mfg.py coherence` currently flags `BD-Smooth-Strict-Approximation: statement depends on Bounded-Variation, but doesn't link to it` (housekeeping item, not a mathematical fidelity issue).

## Verdict

Theorem verdict: **PASS**. The statement faithfully formalizes strict smooth approximation in $BD(\Omega)$ on general open sets with no excess hypotheses.
