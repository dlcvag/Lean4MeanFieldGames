# Audit comparison: `BD-Derivative`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged (only the wikilink to `[[Bounded-Variation]]` and the front-matter `task` pointer were fixed, resolving the two coherence warnings noted below).

## Source reconstruction (before reading note and Lean)

- **Source:** Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), Definition 1.1 and eq. (1.2), p. 9.
- **Definition in source:** For a vector field $u \in L^1(\Omega; \mathbb{R}^d)$, its distributional symmetric gradient is the symmetric matrix of distributions $\varepsilon_{ij}(u) = \frac{1}{2}(\partial_j u_i + \partial_i u_j)$, which is represented by a symmetric family of finite signed Radon measures $(\varepsilon_{ij})$ on $\Omega$ when
  $$\int_\Omega \frac{u_i \partial_j \varphi + u_j \partial_i \varphi}{2}\,dx = -\int_\Omega \varphi\,d\varepsilon_{ij}$$
  for every $\varphi \in C_c^\infty(\Omega)$ and all $i, j$.

## Binder table

Target declarations in `AnalysisBase.Spec.BoundedVariation.Deformation`:
`SmoothTest` (and its generated constructor/projections) and `HasBDDerivative`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` (both) | source | Spatial dimension $N$ of $\mathbb{R}^N$ in Temam–Strang (1.2) (extended to include $d = 0$ per `plan.md` section 14). |
| `Ω : Set (E d)` (both) | ruled | Domain $\Omega \subseteq \mathbb{R}^d$; openness/boundedness/$C^1$-boundary are left to theorems, matching `MemBV` and `plan.md` section 14. |
| `val : E d → ℝ` (field of `SmoothTest`) | source | Scalar test function $\varphi \in C_c^\infty(\Omega)$. |
| `smooth : ContDiff ℝ ∞ val` (field of `SmoothTest`) | source | Smoothness $\varphi \in C^\infty$. |
| `compact : HasCompactSupport val` (field of `SmoothTest`) | source | Compact support of $\varphi$. |
| `inside : tsupport val ⊆ Ω` (field of `SmoothTest`) | source | Support contained in $\Omega$ (properly encoding $C_c^\infty(\Omega)$). |
| `u : E d → E d` (`HasBDDerivative`) | source | Ambient representative of the vector field $u : \Omega \to \mathbb{R}^d$. |
| `ε : Fin d → Fin d → SignedMeasure (E d)` (`HasBDDerivative`) | source | Family of signed measures representing $\varepsilon_{ij}(u)$ on $\Omega$ (extended by zero outside $\Omega$). |

## Definition verdicts

1. **Body:** PASS. `SmoothTest d Ω` encodes $C_c^\infty(\Omega)$. `HasBDDerivative Ω u ε` requires `Integrable u (volume.restrict Ω)`, symmetry `ε i j = ε j i`, finite total variation `(ε i j).variation univ < ⊤`, zero mass outside `Ω` `(ε i j).variation Ωᶜ = 0`, explicit `(ε i j).Integrable φ.val`, and `∫ x in Ω, (u x i * coordDeriv φ.val j x + u x j * coordDeriv φ.val i x) / 2 = -(∫ᵛ x, φ.val x ∂• ε i j)`.
2. **Carrier or type:** PASS. `SmoothTest d Ω : Type`, `HasBDDerivative Ω u ε : Prop`.
3. **Well-definedness independent of representatives:** PASS. Depends on `u` only through `volume.restrict Ω` (`Integrable` and `∫ x in Ω, ...`), so a.e.-equal modifications on `Ω` or changes outside `Ω` leave `HasBDDerivative Ω u ε` unchanged.
4. **Characterization vs. mere consistency:** PASS. For open `Ω`, characterizes Temam–Strang's bounded symmetric strain measure on `Ω`, and the no-mass-outside clause `(ε i j).variation Ωᶜ = 0` pins down `ε i j` uniquely on all of `E d`.
5. **Arbitrary choice / junk values:** PASS. `coordDeriv φ.val j` is genuine by `φ.smooth`; `(ε i j).Integrable φ.val` is explicitly asserted; `Integrable u (volume.restrict Ω)` makes the LHS integrand integrable since `coordDeriv φ.val j` is bounded with compact support. No `Classical.choose` or division by 0 occurs.

## Coherence warnings

`mfg.py coherence` currently flags `BD-Derivative: statement depends on Bounded-Variation, but doesn't link to it` and `task BD-DEFINITIONS points to note Bounded-Deformation` (housekeeping items, not mathematical fidelity issues).

## Verdict

Definition verdict: **PASS**. `SmoothTest` and `HasBDDerivative` faithfully formalize the measure-valued symmetric gradient of a $BD$ field from Temam–Strang (1980), p. 9.
