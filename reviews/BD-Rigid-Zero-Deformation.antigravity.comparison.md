# Fidelity Audit: `BD-Rigid-Zero-Deformation`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Lean)

- **Source:** Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), equations (2.10)–(2.11), p. 17.
- **Standing assumptions in source:** $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$) is a bounded open connected set with $C^1$ boundary (§1, p. 9).
- **Source premises and conclusion:** The kernel $\mathcal{R}$ of the symmetric gradient operator $\varepsilon(u) = \frac{1}{2}(\nabla u + \nabla u^\top)$ consists of the infinitesimal rigid displacements $r(x) = a + B x$ with $a \in \mathbb{R}^N$ and $B$ a skew-symmetric $N \times N$ matrix. In particular, every rigid displacement $r \in \mathcal{R}$ satisfies $\varepsilon(r) = 0$ on $\Omega$, hence total deformation $|\varepsilon(r)|(\Omega) = 0$.

## 2. Table of Binders and Hypotheses

Target declaration: `AnalysisBase.BoundedVariation.deformationVariation_rigid` in `Challenges.AnalysisBase.BoundedVariation.DeformationBasic` (and `lean/AnalysisBase/BoundedVariation/DeformationBasic.lean`), together with the fields of `SymUnitTensorField` used inside `deformationVariation`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Spatial dimension $d \in \mathbb{N}$; Temam–Strang assumes $N \ge 1$, and including $d = 0$ is allowed by `plan.md` section 14 (proof sketch below). |
| `{Ω : Set (E d)}` | `ruled` | Domain $\Omega \subseteq \mathbb{R}^d$; dropping openness, boundedness, connectedness, and $C^1$-boundary is a valid generalization under `plan.md` section 14 (proof sketch below). |
| `{r : E d → E d}` | `source` | Vector field $r : \mathbb{R}^d \to \mathbb{R}^d$ (Temam–Strang (2.10)–(2.11), p. 17). |
| `(hr : IsRigidMotion r)` | `source` | $r$ is a rigid displacement $r(x) = a + Bx$ with $B$ skew-adjoint (Temam–Strang (2.10)–(2.11), p. 17). |
| `SymUnitTensorField.val : Fin d → Fin d → E d → ℝ` | `typing` | Matrix entries $\Phi_{ij}$ of the symmetric test tensor field in `deformationVariation`. |
| `SymUnitTensorField.smooth : ∀ i j, ContDiff ℝ ∞ (val i j)` | `source` | Smoothness $\Phi_{ij} \in C^\infty$ in `deformationVariation`. |
| `SymUnitTensorField.compact : ∀ i j, HasCompactSupport (val i j)` | `source` | Compact support of $\Phi_{ij}$ in `deformationVariation`. |
| `SymUnitTensorField.inside : ∀ i j, tsupport (val i j) ⊆ Ω` | `source` | Support contained in $\Omega$ in `deformationVariation`. |
| `SymUnitTensorField.symm : ∀ i j, val i j = val j i` | `source` | Symmetry $\Phi_{ij} = \Phi_{ji}$ of the test tensor field. |
| `SymUnitTensorField.bound : ∀ x, ∑ i, ∑ j, val i j x ^ 2 ≤ 1` | `source` | Frobenius unit-ball bound $|\Phi(x)|_F \le 1$. |

### Proof sketch for generalized edge cases (`d = 0` and arbitrary `Ω`)

- **Dimension `d = 0`:** The double sum over `Fin 0` is empty (`0`), so every pairing in `deformationVariation Ω r` is `0` and the supremum is `0`.
- **Arbitrary set `Ω : Set (E d)`:** Given `hr : IsRigidMotion r`, `r(x) = a + B x` is smooth on all of `E d`. For any `Φ : SymUnitTensorField d Ω`, each `coordDeriv (Φ.val i j) j` is continuous with compact support contained in `tsupport (Φ.val i j) ⊆ Ω`, so `x ↦ r x i * coordDeriv (Φ.val i j) j x` vanishes outside `Ω` and is continuous with compact support. Therefore its integral over `Ω` equals its integral over `E d` (no measurability or openness of `Ω` is needed). Integration by parts on `E d` gives `∫ x, r x i * ∂_j Φ_{ij}(x) = -B_{ij} ∫ x, Φ_{ij}(x)`, and summing over `i, j` yields `0` because `B_{ij} = -B_{ji}` while `Φ_{ij} = Φ_{ji}`. Taking the supremum over `Φ` gives `deformationVariation Ω r = 0`.

## 3. Constants and Witnesses in the Conclusion

The conclusion `deformationVariation Ω r = 0` is an exact equality in `ℝ≥0∞` with no existential witnesses or unspecified constants.

## 4. Source vs. Note vs. Lean

- **Source against note:** The note accurately cites Temam–Strang (1980), (2.10)–(2.11), p. 17, explains that this is the easy inclusion of the kernel characterization (with the converse in `[[BD-Kernel-Rigid-Displacements]]`), and notes that no openness or integrability is required.
- **Note against Lean:** Every quantifier, hypothesis, and conclusion matches `AnalysisBase.BoundedVariation.deformationVariation_rigid` verbatim.
- **Vacuity and junk values:** Non-vacuous (`r = 0` is a rigid displacement). Because `r` is smooth and each `Φ.val i j` is $C^\infty$ with compact support in `Ω`, all derivatives and integrals in `deformationVariation Ω r` are genuine with no junk values.

## 5. Mechanical Warnings

`python3 tools/mfg.py coherence` reports `coherence: 1088 notes, 0 problems` with no warnings for `BD-Rigid-Zero-Deformation`.
