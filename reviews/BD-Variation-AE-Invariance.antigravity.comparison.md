# Fidelity Audit: `BD-Variation-AE-Invariance`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Lean)

- **Source / Context:** Project lemma (`tags: ["project-lemma"]`) verifying that the ambient-representative definition of total deformation `deformationVariation Ω u` descends to a.e. equivalence classes on $\Omega$, matching the $L^1(\Omega)^N$ equivalence-class setting of Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), Definition 1.1, p. 9.
- **Premises:** Let $d \in \mathbb{N}$, $\Omega \subseteq \mathbb{R}^d$, and $u, v : \mathbb{R}^d \to \mathbb{R}^d$ agree almost everywhere on $\Omega$ with respect to Lebesgue measure.
- **Conclusion:** $|\varepsilon(u)|(\Omega) = |\varepsilon(v)|(\Omega)$ in $[0, \infty]$.

## 2. Table of Binders and Hypotheses

Target declaration: `AnalysisBase.BoundedVariation.deformationVariation_congr_ae` in `Challenges.AnalysisBase.BoundedVariation.DeformationBasic` (and `lean/AnalysisBase/BoundedVariation/DeformationBasic.lean`), including the fields of `SymUnitTensorField`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Spatial dimension $d \in \mathbb{N}$; including $d = 0$ is allowed by `plan.md` section 14 (proof sketch below). |
| `{Ω : Set (E d)}` | `ruled` | Arbitrary subset $\Omega \subseteq \mathbb{R}^d$; dropping openness/boundedness/regularity is allowed by `plan.md` section 14 (proof sketch below). |
| `{u : E d → E d}` | `source` | First vector field $u : \mathbb{R}^d \to \mathbb{R}^d$. |
| `{v : E d → E d}` | `source` | Second vector field $v : \mathbb{R}^d \to \mathbb{R}^d$. |
| `(h : u =ᵐ[volume.restrict Ω] v)` | `source` | Almost-everywhere equality of $u$ and $v$ on $\Omega$. |
| `SymUnitTensorField.val : Fin d → Fin d → E d → ℝ` | `typing` | Matrix entries $\Phi_{ij}$ of the test tensor field in `deformationVariation`. |
| `SymUnitTensorField.smooth : ∀ i j, ContDiff ℝ ∞ (val i j)` | `source` | $\Phi_{ij} \in C^\infty$. |
| `SymUnitTensorField.compact : ∀ i j, HasCompactSupport (val i j)` | `source` | Compact support of $\Phi_{ij}$. |
| `SymUnitTensorField.inside : ∀ i j, tsupport (val i j) ⊆ Ω` | `source` | Support contained in $\Omega$. |
| `SymUnitTensorField.symm : ∀ i j, val i j = val j i` | `source` | Symmetry $\Phi_{ij} = \Phi_{ji}$. |
| `SymUnitTensorField.bound : ∀ x, ∑ i, ∑ j, val i j x ^ 2 ≤ 1` | `source` | Frobenius unit-ball bound $|\Phi(x)|_F \le 1$. |

### Proof sketch for generalized edge cases (`d = 0` and arbitrary `Ω`)

- **Dimension `d = 0`:** Both sides equal `0`.
- **Arbitrary set `Ω : Set (E d)`:** For every `Φ : SymUnitTensorField d Ω`, `h : u =ᵐ[volume.restrict Ω] v` implies that the integrands `x ↦ ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x` and `x ↦ ∑ i, ∑ j, v x i * coordDeriv (Φ.val i j) j x` agree a.e. with respect to `volume.restrict Ω`. Hence their Bochner integrals over `volume.restrict Ω` are equal (`integral_congr_ae`), and taking the supremum over `Φ` yields `deformationVariation Ω u = deformationVariation Ω v` without needing openness or integrability.

## 3. Constants and Witnesses in the Conclusion

The conclusion is an exact equality in `ℝ≥0∞` with no existential witnesses or constants.

## 4. Source vs. Note vs. Lean

- **Source against note:** Transparently tagged as a `project-lemma` explaining why it is needed for ambient representatives relative to Temam–Strang Definition 1.1, p. 9.
- **Note against Lean:** Every quantifier, hypothesis, and conclusion matches `AnalysisBase.BoundedVariation.deformationVariation_congr_ae` verbatim.
- **Vacuity and junk values:** Non-vacuous (`u = v = 0`). No junk-value discrepancy arises because `integral_congr_ae` preserves exact equality for every test field `Φ`.

## 5. Mechanical Warnings

`python3 tools/mfg.py coherence` reports `coherence: 1088 notes, 0 problems` with no warnings for `BD-Variation-AE-Invariance`.
