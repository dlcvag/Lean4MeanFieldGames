# Fidelity Audit: `BD-Sobolev-Inclusion`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Lean)

- **Source:** Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), §1, p. 12, after eq. (1.15), with $W^{1,1}(\Omega)^N$ as in eq. (1.16).
- **Standing assumptions in source:** $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$) is a bounded open connected set with $C^1$ boundary (§1, p. 9).
- **Source premises and conclusion:** Every vector field $u \in W^{1,1}(\Omega)^N$ (i.e., $u \in L^1(\Omega; \mathbb{R}^N)$ with integrable weak partial derivatives $G_{ij} = \partial_j u_i \in L^1(\Omega)$) belongs to $BD(\Omega)$.

## 2. Table of Binders and Hypotheses

Target declaration: `AnalysisBase.BoundedVariation.memBD_of_weakGradient` in `Challenges.AnalysisBase.BoundedVariation.DeformationBasic` (and `lean/AnalysisBase/BoundedVariation/DeformationBasic.lean`), including the fields of `SmoothTest` and `SymUnitTensorField`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Spatial dimension $d \in \mathbb{N}$; Temam–Strang assumes $N \ge 1$, and including $d = 0$ is allowed by `plan.md` section 14 (proof sketch below). |
| `{Ω : Set (E d)}` | `ruled` | Domain $\Omega \subseteq \mathbb{R}^d$; dropping openness, boundedness, connectedness, and $C^1$-boundary is a valid generalization under `plan.md` section 14 (proof sketch below). |
| `{u : E d → E d}` | `source` | Vector field $u : \Omega \to \mathbb{R}^d$. |
| `{G : Fin d → Fin d → E d → ℝ}` | `source` | Weak Jacobian entries $G_{ij} = \partial_j u_i$ encoding $u \in W^{1,1}(\Omega; \mathbb{R}^d)$ (Temam–Strang (1.16), p. 12). |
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

- **Dimension `d = 0`:** `deformationVariation Ω u = 0 < ⊤`, and `hu` gives `Integrable u (volume.restrict Ω)`, so `MemBD Ω u` holds.
- **Arbitrary set `Ω : Set (E d)`:** By `deformationVariation_le_lintegral_grad`, `deformationVariation Ω u ≤ ∫⁻ x in Ω, ENNReal.ofReal √(∑ i, ∑ j, G i j x ^ 2) ≤ ∫⁻ x in Ω, ENNReal.ofReal (∑ i, ∑ j, |G i j x|) < ⊤` since each `G i j` is integrable on `volume.restrict Ω`. Together with `hu`, this gives `MemBD Ω u` without requiring openness, boundedness, or boundary regularity of `Ω`.

## 3. Constants and Witnesses in the Conclusion

The conclusion `MemBD Ω u` is a proposition with no existential witnesses or quantitative constants, matching Temam–Strang (1980), p. 12.

## 4. Source vs. Note vs. Lean

- **Source against note:** Faithfully cites Temam–Strang (1980), p. 12, notes that the weak gradient is written out explicitly, and notes that strictness of the inclusion is not asserted.
- **Note against Lean:** Every quantifier, hypothesis, and conclusion matches `AnalysisBase.BoundedVariation.memBD_of_weakGradient` verbatim.
- **Vacuity and junk values:** Non-vacuous (`u = 0`, `G = 0`). Integrability hypotheses `hu` and `hG` ensure all pairing integrals are genuine.

## 5. Mechanical Warnings

`python3 tools/mfg.py coherence` reports `coherence: 1088 notes, 0 problems` with no warnings for `BD-Sobolev-Inclusion`.
