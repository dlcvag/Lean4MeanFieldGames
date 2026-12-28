# Fidelity Audit: `BD-Sobolev-Symmetric-Bound`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Lean)

- **Source / Context:** Project lemma (`tags: ["project-lemma"]`) providing the quantitative symmetric-gradient bound behind the inclusion $W^{1,1}(\Omega; \mathbb{R}^N) \subseteq BD(\Omega)$ stated in Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), §1, p. 12.
- **Premises:** On a subset $\Omega \subseteq \mathbb{R}^d$, let $u \in L^1(\Omega; \mathbb{R}^d)$ have integrable weak partial derivatives $G_{ij} = \partial_j u_i \in L^1(\Omega)$ ($i, j \in \{1, \dots, d\}$), meaning $\int_\Omega u_i \partial_j \varphi \, dx = -\int_\Omega G_{ij} \varphi \, dx$ for all $\varphi \in C_c^\infty(\Omega)$.
- **Conclusion:** The total deformation satisfies
  $$|\varepsilon(u)|(\Omega) \le \int_\Omega \Bigl(\sum_{i,j=1}^d \Bigl(\frac{G_{ij} + G_{ji}}{2}\Bigr)^2\Bigr)^{1/2} dx.$$

## 2. Table of Binders and Hypotheses

Target declaration: `AnalysisBase.BoundedVariation.deformationVariation_le_lintegral_sym` in `Challenges.AnalysisBase.BoundedVariation.DeformationBasic` (and `lean/AnalysisBase/BoundedVariation/DeformationBasic.lean`), including the fields of `SmoothTest` and `SymUnitTensorField`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Spatial dimension $d \in \mathbb{N}$; including $d = 0$ is allowed by `plan.md` section 14 (proof sketch below). |
| `{Ω : Set (E d)}` | `ruled` | Domain $\Omega \subseteq \mathbb{R}^d$; dropping openness, boundedness, connectedness, and $C^1$-boundary is a valid generalization under `plan.md` section 14 (proof sketch below). |
| `{u : E d → E d}` | `source` | Vector field $u : \Omega \to \mathbb{R}^d$. |
| `{G : Fin d → Fin d → E d → ℝ}` | `source` | Weak Jacobian entries $G_{ij} = \partial_j u_i$ encoding $u \in W^{1,1}(\Omega; \mathbb{R}^d)$. |
| `(hu : Integrable u (volume.restrict Ω))` | `source` | $u \in L^1(\Omega; \mathbb{R}^d)$. |
| `(hG : ∀ i j, Integrable (G i j) (volume.restrict Ω))` | `source` | $G_{ij} \in L^1(\Omega)$ for all $i, j$. |
| `(hweak : ∀ φ : SmoothTest d Ω, ∀ i j, (∫ x in Ω, u x i * coordDeriv φ.val j x) = -∫ x in Ω, G i j x * φ.val x)` | `source` | Weak partial derivative identity $G_{ij} = \partial_j u_i$ against all $\varphi \in C_c^\infty(\Omega)$. |
| `SmoothTest.val : E d → ℝ` | `typing` | Scalar test function $\varphi$ in `hweak`. |
| `SmoothTest.smooth : ContDiff ℝ ∞ val` | `source` | $\varphi \in C^\infty$. |
| `SmoothTest.compact : HasCompactSupport val` | `source` | Compact support of $\varphi$. |
| `SmoothTest.inside : tsupport val ⊆ Ω` | `source` | Support contained in $\Omega$. |
| `SymUnitTensorField.val : Fin d → Fin d → E d → ℝ` | `typing` | Matrix entries $\Phi_{ij}$ of the test tensor field in `deformationVariation`. |
| `SymUnitTensorField.smooth : ∀ i j, ContDiff ℝ ∞ (val i j)` | `source` | $\Phi_{ij} \in C^\infty$. |
| `SymUnitTensorField.compact : ∀ i j, HasCompactSupport (val i j)` | `source` | Compact support of $\Phi_{ij}$. |
| `SymUnitTensorField.inside : ∀ i j, tsupport (val i j) ⊆ Ω` | `source` | Support contained in $\Omega$. |
| `SymUnitTensorField.symm : ∀ i j, val i j = val j i` | `source` | Symmetry $\Phi_{ij} = \Phi_{ji}$. |
| `SymUnitTensorField.bound : ∀ x, ∑ i, ∑ j, val i j x ^ 2 ≤ 1` | `source` | Frobenius unit-ball bound $|\Phi(x)|_F \le 1$. |

### Proof sketch for generalized edge cases (`d = 0` and arbitrary `Ω`)

- **Dimension `d = 0`:** Both sides are `0` (empty sums over `Fin 0`).
- **Arbitrary set `Ω : Set (E d)`:** For any `Φ : SymUnitTensorField d Ω`, each `Φ.val i j` defines a `SmoothTest d Ω`. By `hu` and `hG`, all pairing terms `u x i * coordDeriv (Φ.val i j) j x` and `G i j x * Φ.val i j x` are integrable on `volume.restrict Ω`. Applying `hweak` termwise, using `Φ.symm` to symmetrize `G i j` to `(G i j + G j i) / 2`, and applying Cauchy–Schwarz with `Φ.bound` gives
  `∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x ≤ ∫ x in Ω, √(∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2)`.
  Converting to `ℝ≥0∞` and taking the supremum over `Φ` yields the stated inequality without needing openness, boundedness, or boundary regularity of `Ω`.

## 3. Constants and Witnesses in the Conclusion

The conclusion is an explicit sharp inequality in `ℝ≥0∞` with constant `1` and no existential witnesses.

## 4. Source vs. Note vs. Lean

- **Source against note:** Transparently tagged as a `project-lemma` explaining its role relative to Temam–Strang (1980), p. 12, and noting that the reverse inequality is not asserted.
- **Note against Lean:** Every quantifier, hypothesis, and formula matches `AnalysisBase.BoundedVariation.deformationVariation_le_lintegral_sym` verbatim.
- **Vacuity and junk values:** Non-vacuous (`u = 0`, `G = 0`). Because `hu` and `hG` assume integrability on `volume.restrict Ω` and the test functions are smooth with compact support, all Bochner integrals and derivatives are genuine, and the right-hand `lintegral` is genuine (and finite).

## 5. Mechanical Warnings

`python3 tools/mfg.py coherence` reports `coherence: 1088 notes, 0 problems` with no warnings for `BD-Sobolev-Symmetric-Bound`.
