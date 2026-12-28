# Fidelity Audit: `BD-Variation-Lower-Semicontinuity`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Lean)

- **Source / Context:** Project lemma (`tags: ["project-lemma"]`) formalizing the $L^1(\Omega)$ lower semicontinuity of total deformation used in Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), Remark 2.4, p. 19 (with standing assumption §1, p. 9 that $\Omega \subseteq \mathbb{R}^N$ is open).
- **Premises:** On an open set $\Omega \subseteq \mathbb{R}^d$, let $u_n, v \in L^1(\Omega; \mathbb{R}^d)$ with $\|u_n - v\|_{L^1(\Omega)} \to 0$ as $n \to \infty$.
- **Conclusion:** $|\varepsilon(v)|(\Omega) \le \liminf_{n \to \infty} |\varepsilon(u_n)|(\Omega)$ in $[0, \infty]$.

## 2. Table of Binders and Hypotheses

Target declaration: `AnalysisBase.BoundedVariation.deformationVariation_lowerSemicontinuous` in `Challenges.AnalysisBase.BoundedVariation.DeformationBasic` (and `lean/AnalysisBase/BoundedVariation/DeformationBasic.lean`), including the fields of `SymUnitTensorField`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Spatial dimension $d \in \mathbb{N}$; Temam–Strang assumes $N \ge 1$, and including $d = 0$ is allowed by `plan.md` section 14 (proof sketch below). |
| `{Ω : Set (E d)}` | `source` | Domain $\Omega \subseteq \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | `standing` | Standing assumption of Temam–Strang (1980), §1, p. 9 that $\Omega$ is open. |
| `{u : ℕ → E d → E d}` | `source` | Sequence of vector fields $u_n$. |
| `{v : E d → E d}` | `source` | Limit vector field $v$. |
| `(hu : ∀ n, Integrable (u n) (volume.restrict Ω))` | `source` | $u_n \in L^1(\Omega; \mathbb{R}^d)$ for each $n$ (Temam–Strang Remark 2.4, p. 19). |
| `(hv : Integrable v (volume.restrict Ω))` | `source` | $v \in L^1(\Omega; \mathbb{R}^d)$ (Temam–Strang Remark 2.4, p. 19). |
| `(hconv : Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict Ω)) atTop (𝓝 0))` | `source` | Convergence $u_n \to v$ in $L^1(\Omega; \mathbb{R}^d)$ (Temam–Strang Remark 2.4, p. 19). |
| `SymUnitTensorField.val : Fin d → Fin d → E d → ℝ` | `typing` | Matrix entries $\Phi_{ij}$ of the test tensor field in `deformationVariation`. |
| `SymUnitTensorField.smooth : ∀ i j, ContDiff ℝ ∞ (val i j)` | `source` | $\Phi_{ij} \in C^\infty$. |
| `SymUnitTensorField.compact : ∀ i j, HasCompactSupport (val i j)` | `source` | Compact support of $\Phi_{ij}$. |
| `SymUnitTensorField.inside : ∀ i j, tsupport (val i j) ⊆ Ω` | `source` | Support contained in $\Omega$. |
| `SymUnitTensorField.symm : ∀ i j, val i j = val j i` | `source` | Symmetry $\Phi_{ij} = \Phi_{ji}$. |
| `SymUnitTensorField.bound : ∀ x, ∑ i, ∑ j, val i j x ^ 2 ≤ 1` | `source` | Frobenius unit-ball bound $|\Phi(x)|_F \le 1$. |

### Proof sketch for generalized edge case (`d = 0`)

- **Dimension `d = 0`:** Both sides of the inequality equal `0` (empty sums over `Fin 0`).

## 3. Constants and Witnesses in the Conclusion

The conclusion is an inequality in `ℝ≥0∞` with no existential witnesses or unspecified constants.

## 4. Source vs. Note vs. Lean

- **Source against note:** Transparently tagged as a `project-lemma` corresponding to the $L^1(\Omega)$ convergence setting of Temam–Strang Remark 2.4, p. 19, and explicitly documenting in Fidelity that weaker convergence (local $L^1$ or weak $L^1$) would also suffice.
- **Note against Lean:** Every quantifier, hypothesis, and conclusion matches `AnalysisBase.BoundedVariation.deformationVariation_lowerSemicontinuous` verbatim.
- **Vacuity and junk values:** Non-vacuous (`u n = 0`, `v = 0` on any open `Ω`). Integrability hypotheses `hu` and `hv` guarantee `eLpNorm (u n - v) 1 (volume.restrict Ω)` is the genuine $L^1$ norm and every pairing in `deformationVariation` is a genuine Bochner integral. `Filter.liminf` is taken in `ℝ≥0∞` (a complete linear order), avoiding any real-valued `liminf` default-zero junk value.

## 5. Mechanical Warnings

`python3 tools/mfg.py coherence` reports `coherence: 1088 notes, 0 problems` and prints one administrative task warning: `warning: BD-Variation-Lower-Semicontinuity is proved, but task BD-ELEMENTARY is lease lapsed` (no mathematical or closure warnings).
