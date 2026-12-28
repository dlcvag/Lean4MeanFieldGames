# Fidelity Audit: `AG-Dense-Energy-Density`

Verdict: PASS
Rechecked on 21 December 2026; the statement is unchanged (moved unchanged to Challenges.Papers.AshrafyanGomes2026.Supplementary; Fidelity now points to [[AG-Dense-Energy-Reduction]]).
Rechecked on 15 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.2 ("The dense collision energy", lines 641–717).

- **Explicit premises:**
  - Pointwise second partial derivatives $h_{11} = \psi_{xx}$, $h_{12} = \psi_{xy}$, $h_{22} = \psi_{yy} \in \mathbb{R}$ of a stream function $\psi \in C^2(\overline\Omega)$, forming the symmetric velocity gradient
    $$A[\psi] = \begin{pmatrix} h_{12} & \frac{1}{2}(h_{22} - h_{11}) \\ \frac{1}{2}(h_{22} - h_{11}) & -h_{12} \end{pmatrix}.$$
- **Conclusions (lines 661–717):**
  1. $A[\psi]$ is traceless with eigenvalues $\pm \lambda$, where $\lambda = \sqrt{h_{12}^2 + \frac{1}{4}(h_{11} - h_{22})^2}$.
  2. $I(A[\psi]) = \int_0^{2\pi} (e(\theta)^\top A[\psi] e(\theta))^- \, d\theta = 2\lambda = \sqrt{4 h_{12}^2 + (h_{11} - h_{22})^2} = |TD^2\psi|$.
  3. $|A[\psi]|_F^2 = \frac{1}{2}(4 h_{12}^2 + (h_{11} - h_{22})^2)$, i.e., $|E(D^\perp\psi)|_F = |TD^2\psi|/\sqrt{2}$.

## 2. Table of binders and hypotheses

The note covers three theorems in `Papers.AshrafyanGomes2026.CollisionIntegral` (and `Challenges.Papers.AshrafyanGomes2026.Supplementary`), using `CrowdCollision.symVelGrad` and `CrowdCollision.collisionIntegral`. Every binder across the three theorems is classified below:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(h₁₁ : ℝ)` (all three theorems) | `source` | Pointwise second partial derivative $\psi_{xx} \in \mathbb{R}$ (§4.2, line 656). |
| `(h₁₂ : ℝ)` (all three theorems) | `source` | Pointwise mixed partial derivative $\psi_{xy} \in \mathbb{R}$ (§4.2, line 656). |
| `(h₂₂ : ℝ)` (all three theorems) | `source` | Pointwise second partial derivative $\psi_{yy} \in \mathbb{R}$ (§4.2, line 656). |

## 3. Constants and witnesses in the conclusion

All three theorems are exact pointwise identities with explicit formulas matching §4.2 verbatim; no unspecified constants or existential witnesses appear.

## 4. Source against note

- The paper computes the eigenvalues, collision integral, and Frobenius norm of $A[\psi]$ pointwise from $\psi_{xx}, \psi_{xy}, \psi_{yy}$ and then integrates over $\Omega$ to write $J[\psi] = \pi^{-1} \int_\Omega |TD^2\psi| = \frac{\sqrt{2}}{\pi} \int_\Omega |E(D^\perp\psi)|$.
- Stating the three pointwise identities for arbitrary reals $(h_{11}, h_{12}, h_{22})$ captures the exact algebraic/analytic content of §4.2 (lines 650–717), and the Fidelity section now points to `[[AG-Dense-Energy-Reduction]]` for the stream-function identities and their integrals.

## 5. Note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Dense-Energy-Density.md`, the challenge signatures in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean`, and the proved theorem signatures (`charpoly_symVelGrad`, `collisionIntegral_symVelGrad`, `sum_sq_symVelGrad`) in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/CollisionIntegral.lean` agree completely.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (unconditionally true for all $(h_{11}, h_{12}, h_{22}) \in \mathbb{R}^3$; e.g., $(1, 1, 0)$ gives $\lambda = \sqrt{5}/2$, $I(A) = \sqrt{5}$, $\sum A_{ij}^2 = 5/2$).
- **Junk values:** All arguments to `Real.sqrt` are sums of squares (nonnegative), and `collisionIntegral` integrates a continuous function on $[0, 2\pi]$.
- **Definitions:** `symVelGrad h₁₁ h₁₂ h₂₂ = !![h₁₂, (h₂₂ - h₁₁)/2; (h₂₂ - h₁₁)/2, -h₁₂]` matches `A[ψ]` at line 656 verbatim.
- **Readability:** Clear and concise.
- **Weak targets / known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1859 notes, 0 problems` and no warnings for `AG-Dense-Energy-Density`.
