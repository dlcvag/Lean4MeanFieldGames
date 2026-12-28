# Audit comparison: `BD-Derivative-Representation`

Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged.

## Source reconstruction (before reading note and Lean)

- **Source:** Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), Definition 1.1 and remark, p. 9.
- **Premises and statement in source:**
  - Let $\Omega \subseteq \mathbb{R}^d$ be an open set and $u : \mathbb{R}^d \to \mathbb{R}^d$.
  - Then $u \in BD(\Omega)$ (i.e., $u \in L^1(\Omega; \mathbb{R}^d)$ with finite total deformation $|\varepsilon(u)|(\Omega) < \infty$) if and only if there exists a symmetric matrix of finite signed Radon measures $\varepsilon = (\varepsilon_{ij})_{1 \le i,j \le d}$ carried by $\Omega$ such that for every smooth compactly supported test function $\varphi \in C_c^\infty(\Omega)$,
    $$\int_\Omega \frac{u_i \partial_j \varphi + u_j \partial_i \varphi}{2}\,dx = -\int_\Omega \varphi\,d\varepsilon_{ij}.$$

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.memBD_iff_exists_hasBDDerivative` in `Challenges.AnalysisBase.BoundedVariation.DeformationStructure`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $N$ of $\mathbb{R}^N$ in Temam–Strang p. 9 (extended to include $d = 0$ per `plan.md` section 14; at $d = 0$ both sides reduce to `Integrable u (volume.restrict Ω)`). |
| `{Ω : Set (E d)}` | source | Open domain $\Omega \subseteq \mathbb{R}^d$ (Temam–Strang's boundedness and $C^1$-boundary assumptions in (1.1) are not needed and are dropped). |
| `(hΩ : IsOpen Ω)` | source | Openness of $\Omega$ (needed for the Riesz representation theorem on $C_0(\Omega)$). |
| `{u : E d → E d}` | source | Ambient representative of the vector field $u : \Omega \to \mathbb{R}^d$. |

## Statement, witnesses, and fidelity check

- **Note vs. Lean/Challenge:** `AnalysisBase.BoundedVariation.memBD_iff_exists_hasBDDerivative` in `Challenges/AnalysisBase/BoundedVariation/DeformationStructure.lean` matches the note's generated signature verbatim.
- **Witnesses:** The existential family of signed measures `ε : Fin d → Fin d → SignedMeasure (E d)` satisfies `HasBDDerivative Ω u ε` (integrability of `u` on `Ω`, symmetry `ε i j = ε j i`, finite total variation, zero variation outside `Ω`, and the distributional symmetric-gradient identity against `SmoothTest d Ω`).
- **Vacuity and junk values:** Satisfiable by $\Omega = B(0, 1)$, $u = 0$, $\varepsilon = 0$. Both sides enforce `Integrable u (volume.restrict Ω)`.
- **Coherence warnings:** `mfg.py coherence` currently flags `BD-Derivative-Representation: statement depends on Bounded-Variation, but doesn't link to it` (a note-linking housekeeping item, not a mathematical fidelity issue).

## Verdict

Theorem verdict: **PASS**. The equivalence faithfully formalizes the measure representation of the symmetric gradient for $BD(\Omega)$ from Temam–Strang (1980), p. 9, with no excess hypotheses.
