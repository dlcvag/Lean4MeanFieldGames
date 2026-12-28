# Audit comparison: `Rigid-Displacement`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged (only the wikilink to `[[Bounded-Variation]]` and the front-matter `task` pointer were fixed, resolving the two coherence warnings noted below).

## Source reconstruction (before reading note and Lean)

- **Source:** Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), equations (2.10)–(2.11), p. 17.
- **Premises and definition in source:**
  - On $\mathbb{R}^N$, the space $\mathcal{R}$ of infinitesimal rigid motions / rigid displacements (the kernel of $\varepsilon(u) = 0$) consists of vector fields $r : \mathbb{R}^N \to \mathbb{R}^N$ of the form $r(x) = a + B x$, where $a \in \mathbb{R}^N$ and $B$ is an $N \times N$ skew-symmetric real matrix (equivalently, a skew-adjoint linear map $\langle B x, y \rangle = -\langle x, B y \rangle$).

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.IsRigidMotion` in `AnalysisBase.Spec.BoundedVariation.Deformation`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | `source` | Dimension $N$ of $\mathbb{R}^N$ in Temam–Strang (2.10)–(2.11) (includes $d = 0$ harmlessly, where only $r = 0$ exists). |
| `(r : E d → E d)` | `source` | Vector field $r : \mathbb{R}^d \to \mathbb{R}^d$ being tested for membership in $\mathcal{R}$. |

## Definition verdicts

1. **Body:** PASS. `∃ (a : E d) (B : E d →L[ℝ] E d), (∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫) ∧ ∀ x, r x = a + B x` matches Temam–Strang (2.10)–(2.11) verbatim (every linear map on finite-dimensional `E d` is continuous, and skew-adjointness is matrix skew-symmetry in any orthonormal basis).
2. **Carrier or type:** PASS. Predicate `Prop` on `r : E d → E d` (`E d = EuclideanSpace ℝ (Fin d)`).
3. **Well-definedness independent of representatives:** PASS. Pointwise predicate on functions `E d → E d`; no quotients or equivalence-class representatives appear. (Theorems on a.e. equivalence classes use `∃ r, IsRigidMotion r ∧ u =ᵐ[volume.restrict Ω] r`.)
4. **Characterization vs. mere consistency:** PASS. Gives an exact if-and-only-if characterization of $\mathcal{R}$ in Temam–Strang (2.10)–(2.11).
5. **Arbitrary choice / junk values:** PASS. Pure existential predicate with no `Classical.choose`, derivative, integral, supremum, infimum, or division.

## Source vs. note vs. Lean

- **Source against note:** Faithfully cites Temam–Strang (1980), (2.10)–(2.11), p. 17, and clarifies that these are infinitesimal rigid motions (skew-adjoint $B$), not isometries.
- **Note against Lean:** Matches `AnalysisBase.BoundedVariation.IsRigidMotion` verbatim.

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure. It prints two administrative/vault-linking warnings for `Rigid-Displacement`:
- `FAIL: Rigid-Displacement: statement depends on Bounded-Variation, but doesn't link to it`
- `FAIL: Rigid-Displacement: task BD-DEFINITIONS points to note Bounded-Deformation`
