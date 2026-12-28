# Fidelity Audit: `AG-BD-Pairing`

Verdict: PASS

Rechecked on 9 December 2026: the Lean definition `CrowdCollision.symGradPairing` is unchanged; the note's Statement and Fidelity sections were updated to state explicitly the intended domain ($w$ locally integrable on $\Omega$, $\sigma_{ij}$ test functions on $\Omega$) and the total-definition convention outside it. Every row of the binder table and every definition verdict still holds.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §2 (Notation, lines 406–415).

- For $w = (w_1, w_2) \in L^1(\Omega; \mathbb{R}^2)$, $Ew = (Dw + Dw^\top)/2$ in the sense of distributions. Against a symmetric matrix test field $\Sigma = \begin{pmatrix} \sigma_{11} & \sigma_{12} \\ \sigma_{12} & \sigma_{22} \end{pmatrix} \in C_c^\infty(\Omega; \mathbb{R}^{2\times 2}_{\mathrm{sym}})$, integration by parts gives
  $$\langle Ew, \Sigma \rangle = -\int_\Omega w \cdot \operatorname{div} \Sigma = -\int_\Omega \bigl(w_1(\partial_x\sigma_{11} + \partial_y\sigma_{12}) + w_2(\partial_x\sigma_{12} + \partial_y\sigma_{22})\bigr)\, dx\,dy.$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.symGradPairing` in `Papers.AshrafyanGomes2026.Spec.Definitions` (and `Challenges.Papers.AshrafyanGomes2026.MainTheorems`) has six parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(w₁ : ℝ × ℝ → ℝ)` | `source` | First component of vector field $w = (w_1, w_2)$ (§2, line 406). |
| `(w₂ : ℝ × ℝ → ℝ)` | `source` | Second component of vector field $w = (w_1, w_2)$ (§2, line 406). |
| `(σ₁₁ : ℝ × ℝ → ℝ)` | `source` | $(1,1)$-component of symmetric test field $\Sigma$ (§2, line 409). |
| `(σ₁₂ : ℝ × ℝ → ℝ)` | `source` | Off-diagonal $(1,2)=(2,1)$-component of symmetric test field $\Sigma$ (§2, line 409). |
| `(σ₂₂ : ℝ × ℝ → ℝ)` | `source` | $(2,2)$-component of symmetric test field $\Sigma$ (§2, line 409). |

## 3. Definition verdicts

- **Body:** `-∫ p in Ω, (w₁ p * (dx σ₁₁ p + dy σ₁₂ p) + w₂ p * (dx σ₁₂ p + dy σ₂₂ p))` matches $-\int_\Omega w \cdot \operatorname{div}\Sigma$ verbatim.
- **Carrier / type:** Returns `ℝ`, taking unbundled domain `Ω : Set (ℝ × ℝ)` and scalar component functions `ℝ × ℝ → ℝ`; symmetry $\sigma_{12} = \sigma_{21}$ is built directly into the three-component representation.
- **Well-definedness independently of representatives:** Modifying `w₁` or `w₂` on a Lebesgue-null subset of `Ω` leaves the Lebesgue integral unchanged, so the pairing depends only on the a.e. equivalence class of $w$.
- **Characterization vs. consistency:** Exact characterization of the distributional pairing $\langle Ew, \Sigma \rangle$ for $w \in L^1(\Omega; \mathbb{R}^2)$ and $\Sigma \in C_c^\infty(\Omega; \mathbb{R}^{2\times 2}_{\mathrm{sym}})$.
- **Arbitrary choice / junk values:** No `Classical.choose`. Outside the intended regime (if the integrand is not integrable on `Ω` or `σ` is not differentiable), Bochner integration and `fderiv` return `0`, which is standard in Lean; all theorems and `symGradVariation` apply it only to smooth compactly supported test functions and integrable fields.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-BD-Pairing.md` and the definition `CrowdCollision.symGradPairing` match the paper's distributional symmetric gradient pairing verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-BD-Pairing`.
