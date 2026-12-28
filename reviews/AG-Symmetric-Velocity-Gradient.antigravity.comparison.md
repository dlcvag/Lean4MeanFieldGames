# Fidelity Audit: `AG-Symmetric-Velocity-Gradient`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.2 (lines 650–660).

- For second derivatives $h_{11} = \psi_{xx}$, $h_{12} = \psi_{xy}$, $h_{22} = \psi_{yy}$ of a stream function $\psi$, the symmetric velocity gradient of $D^\perp\psi$ is
  $$A[\psi] := \begin{pmatrix} h_{12} & \frac{1}{2}(h_{22} - h_{11}) \\ \frac{1}{2}(h_{22} - h_{11}) & -h_{12} \end{pmatrix}.$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.symVelGrad` has three parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(h₁₁ : ℝ)` | `source` | Pointwise $\psi_{xx}$ (§4.2, line 657). |
| `(h₁₂ : ℝ)` | `source` | Pointwise $\psi_{xy}$ (§4.2, line 657). |
| `(h₂₂ : ℝ)` | `source` | Pointwise $\psi_{yy}$ (§4.2, line 657). |

## 3. Definition verdicts

- **Body:** `!![h₁₂, (h₂₂ - h₁₁) / 2; (h₂₂ - h₁₁) / 2, -h₁₂]` matches $A[\psi]$ at line 656 verbatim.
- **Carrier / type:** Returns `Matrix (Fin 2) (Fin 2) ℝ`.
- **Well-definedness independently of representatives:** Explicit $2 \times 2$ matrix in `(h₁₁, h₁₂, h₂₂)`; no representatives involved.
- **Characterization vs. consistency:** Exact characterization of the pointwise symmetric velocity gradient matrix.
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Symmetric-Velocity-Gradient.md` and `CrowdCollision.symVelGrad` match §4.2 verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Symmetric-Velocity-Gradient`.
