# Fidelity Audit: `BD-Variation-Bounded-By-Component-Variations`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Lean)

- **Source / Context:** Project lemma (`tags: ["project-lemma"]`) quantifying the inclusion $BV(\Omega)^N \subseteq BD(\Omega)$ stated in Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), Introduction, p. 8.
- **Premises:** Let $d \in \mathbb{N}$, $\Omega \subseteq \mathbb{R}^d$, and $u \in L^1(\Omega; \mathbb{R}^d)$.
- **Conclusion:** $|\varepsilon(u)|(\Omega) \le \sum_{i=1}^d V_\Omega(u_i)$ in $[0, \infty]$.

## 2. Table of Binders and Hypotheses

Target declaration: `AnalysisBase.BoundedVariation.deformationVariation_le_sum_variation` in `Challenges.AnalysisBase.BoundedVariation.DeformationBasic` (and `lean/AnalysisBase/BoundedVariation/DeformationBasic.lean`), including the fields of `UnitField` (in `variation`) and `SymUnitTensorField` (in `deformationVariation`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Spatial dimension $d \in \mathbb{N}$; including $d = 0$ is allowed by `plan.md` section 14 (proof sketch below). |
| `{Ω : Set (E d)}` | `ruled` | Domain $\Omega \subseteq \mathbb{R}^d$; dropping openness, boundedness, connectedness, and $C^1$-boundary is a valid generalization under `plan.md` section 14 (proof sketch below). |
| `{u : E d → E d}` | `source` | Vector field $u : \Omega \to \mathbb{R}^d$. |
| `(hu : Integrable u (volume.restrict Ω))` | `source` | $u \in L^1(\Omega; \mathbb{R}^d)$, ensuring all pairing integrals are genuine. |
| `UnitField.val : E d → E d` | `typing` | Vector test field $\varphi$ in `variation`. |
| `UnitField.regular : ContDiff ℝ 1 val` | `source` | $\varphi \in C^1$ in `variation`. |
| `UnitField.compact : HasCompactSupport val` | `source` | Compact support of $\varphi$ in `variation`. |
| `UnitField.inside : tsupport val ⊆ Ω` | `source` | Support contained in $\Omega$ in `variation`. |
| `UnitField.bound : ∀ x, ‖val x‖ ≤ 1` | `source` | $\|\varphi(x)\|_2 \le 1$ in `variation`. |
| `SymUnitTensorField.val : Fin d → Fin d → E d → ℝ` | `typing` | Matrix entries $\Phi_{ij}$ of the test tensor field in `deformationVariation`. |
| `SymUnitTensorField.smooth : ∀ i j, ContDiff ℝ ∞ (val i j)` | `source` | $\Phi_{ij} \in C^\infty$. |
| `SymUnitTensorField.compact : ∀ i j, HasCompactSupport (val i j)` | `source` | Compact support of $\Phi_{ij}$. |
| `SymUnitTensorField.inside : ∀ i j, tsupport (val i j) ⊆ Ω` | `source` | Support contained in $\Omega$. |
| `SymUnitTensorField.symm : ∀ i j, val i j = val j i` | `source` | Symmetry $\Phi_{ij} = \Phi_{ji}$. |
| `SymUnitTensorField.bound : ∀ x, ∑ i, ∑ j, val i j x ^ 2 ≤ 1` | `source` | Frobenius unit-ball bound $|\Phi(x)|_F \le 1$. |

### Proof sketch for generalized edge cases (`d = 0` and arbitrary `Ω`)

- **Dimension `d = 0`:** Both sides equal `0` (empty sums over `Fin 0`).
- **Arbitrary set `Ω : Set (E d)`:** For any `Φ : SymUnitTensorField d Ω`, each row `Φ.row i : E d → E d` with `j`-th coordinate `Φ.val i j` is $C^\infty$ (hence $C^1$), has compact support in `Ω`, and satisfies `‖Φ.row i x‖^2 = ∑ j, Φ.val i j x ^ 2 ≤ ∑ k, ∑ j, Φ.val k j x ^ 2 ≤ 1`, so `Φ.row i` is a `UnitField d Ω` with `div (Φ.row i).val = ∑ j, coordDeriv (Φ.val i j) j`. By `hu`, each term is integrable on `volume.restrict Ω`, so the tensor pairing equals `∑ i, ∫ x in Ω, u x i * div (Φ.row i).val x ≤ ∑ i, variation Ω (fun x => u x i)`. Taking the supremum over `Φ` yields the inequality without needing openness, boundedness, or boundary regularity of `Ω`.

## 3. Constants and Witnesses in the Conclusion

The conclusion is an explicit inequality in `ℝ≥0∞` with constant `1` and no existential witnesses.

## 4. Source vs. Note vs. Lean

- **Source against note:** Transparently tagged as a `project-lemma` quantifying Temam–Strang (1980), p. 8.
- **Note against Lean:** Every quantifier, hypothesis, and formula matches `AnalysisBase.BoundedVariation.deformationVariation_le_sum_variation` verbatim.
- **Vacuity and junk values:** Non-vacuous (`u = 0`). The integrability hypothesis `hu` guarantees all pairing integrals in `variation` and `deformationVariation` are genuine.

## 5. Mechanical Warnings

`python3 tools/mfg.py coherence` reports `coherence: 1088 notes, 0 problems` with no warnings for `BD-Variation-Bounded-By-Component-Variations`.
