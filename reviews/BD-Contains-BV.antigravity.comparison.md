# Fidelity Audit: `BD-Contains-BV`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Lean)

- **Source:** Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), Introduction, p. 8.
- **Standing assumptions in source:** $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$) is a bounded open connected set with $C^1$ boundary (§1, p. 9).
- **Source premises and conclusion:** Every vector field $u \in BV(\Omega)^N$ (i.e., $u \in L^1(\Omega; \mathbb{R}^N)$ with each component $u_i \in BV(\Omega)$) belongs to $BD(\Omega)$.

## 2. Table of Binders and Hypotheses

Target declaration: `AnalysisBase.BoundedVariation.memBD_of_memBV` in `Challenges.AnalysisBase.BoundedVariation.DeformationBasic` (and `lean/AnalysisBase/BoundedVariation/DeformationBasic.lean`), including the fields of `UnitField` (in `MemBV`) and `SymUnitTensorField` (in `MemBD`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Spatial dimension $d \in \mathbb{N}$; Temam–Strang assumes $N \ge 1$, and including $d = 0$ is allowed by `plan.md` section 14 (proof sketch below). |
| `{Ω : Set (E d)}` | `ruled` | Domain $\Omega \subseteq \mathbb{R}^d$; dropping openness, boundedness, connectedness, and $C^1$-boundary is a valid generalization under `plan.md` section 14 (proof sketch below). |
| `{u : E d → E d}` | `source` | Vector field $u : \Omega \to \mathbb{R}^d$. |
| `(hu : Integrable u (volume.restrict Ω))` | `source` | $u \in L^1(\Omega; \mathbb{R}^d)$, part of $u \in BV(\Omega)^N$ (Temam–Strang, p. 8); it is also logically implied by `hbv` for all $d \in \mathbb{N}$, so it adds no restriction. |
| `(hbv : ∀ i, MemBV Ω (fun x => u x i))` | `source` | Each component $u_i \in BV(\Omega)$ (Temam–Strang, p. 8). |
| `UnitField.val : E d → E d` | `typing` | Vector test field $\varphi$ in `variation` (inside `MemBV`). |
| `UnitField.regular : ContDiff ℝ 1 val` | `source` | $\varphi \in C^1$ in `variation`. |
| `UnitField.compact : HasCompactSupport val` | `source` | Compact support of $\varphi$ in `variation`. |
| `UnitField.inside : tsupport val ⊆ Ω` | `source` | Support contained in $\Omega$ in `variation`. |
| `UnitField.bound : ∀ x, ‖val x‖ ≤ 1` | `source` | $\|\varphi(x)\|_2 \le 1$ in `variation`. |
| `SymUnitTensorField.val : Fin d → Fin d → E d → ℝ` | `typing` | Matrix entries $\Phi_{ij}$ of the test tensor field in `deformationVariation` (inside `MemBD`). |
| `SymUnitTensorField.smooth : ∀ i j, ContDiff ℝ ∞ (val i j)` | `source` | $\Phi_{ij} \in C^\infty$. |
| `SymUnitTensorField.compact : ∀ i j, HasCompactSupport (val i j)` | `source` | Compact support of $\Phi_{ij}$. |
| `SymUnitTensorField.inside : ∀ i j, tsupport (val i j) ⊆ Ω` | `source` | Support contained in $\Omega$. |
| `SymUnitTensorField.symm : ∀ i j, val i j = val j i` | `source` | Symmetry $\Phi_{ij} = \Phi_{ji}$. |
| `SymUnitTensorField.bound : ∀ x, ∑ i, ∑ j, val i j x ^ 2 ≤ 1` | `source` | Frobenius unit-ball bound $|\Phi(x)|_F \le 1$. |

### Proof sketch for generalized edge cases (`d = 0` and arbitrary `Ω`)

- **Dimension `d = 0`:** `E 0` is a subsingleton (`u = 0`), `deformationVariation Ω u = 0 < ⊤`, and `hu` gives `Integrable u (volume.restrict Ω)`, so `MemBD Ω u` holds.
- **Arbitrary set `Ω : Set (E d)`:** For any `Φ : SymUnitTensorField d Ω`, each row `Φ.val i` is a `UnitField d Ω` (since `∑ j, (Φ.val i j x)^2 ≤ ∑ k, ∑ j, (Φ.val k j x)^2 ≤ 1`), so `deformationVariation Ω u ≤ ∑ i, variation Ω (fun x => u x i) < ⊤` by `hbv`. Together with `hu`, this gives `MemBD Ω u` without needing openness, boundedness, or boundary regularity of `Ω`.

## 3. Constants and Witnesses in the Conclusion

The conclusion `MemBD Ω u` is a proposition with no existential witnesses or quantitative constants, matching Temam–Strang (1980), p. 8.

## 4. Source vs. Note vs. Lean

- **Source against note:** Faithfully cites Temam–Strang (1980), p. 8, and transparently notes that `hu` is implied by componentwise integrability.
- **Note against Lean:** Every quantifier, hypothesis, and conclusion matches `AnalysisBase.BoundedVariation.memBD_of_memBV` verbatim.
- **Vacuity and junk values:** Non-vacuous (`u = 0`). Integrability hypotheses `hu` and `hbv` ensure all pairing integrals in `variation` and `deformationVariation` are genuine.

## 5. Mechanical Warnings

`python3 tools/mfg.py coherence` reports `coherence: 1088 notes, 0 problems` with no warnings for `BD-Contains-BV`.
