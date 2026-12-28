# Fidelity Audit: `AG-BD-Variation`

Verdict: PASS

Rechecked on 9 December 2026: the Lean definition `CrowdCollision.symGradVariation` is unchanged; the note's Statement and Fidelity sections were updated to state explicitly the intended domain ($w$ locally integrable on $\Omega$) and the total-definition convention outside it. Every row of the binder table and every definition verdict still holds.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §2 (Notation, lines 406–415).

- For $w \in L^1(\Omega; \mathbb{R}^2)$, $|Ew|(\Omega)$ is the total variation mass of the distributional symmetric gradient $Ew = (Dw + Dw^\top)/2$ with respect to the Frobenius norm on $\mathbb{R}^{2\times 2}_{\mathrm{sym}}$:
  $$|Ew|(\Omega) = \sup\left\{\langle Ew, \Sigma \rangle : \Sigma \in C_c^\infty(\Omega; \mathbb{R}^{2\times 2}_{\mathrm{sym}}),\ |\Sigma|_F \le 1\right\} \in [0, \infty].$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.symGradVariation` has three parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(w₁ : ℝ × ℝ → ℝ)` | `source` | First component of vector field $w = (w_1, w_2)$ (§2, line 406). |
| `(w₂ : ℝ × ℝ → ℝ)` | `source` | Second component of vector field $w = (w_1, w_2)$ (§2, line 406). |

## 3. Definition verdicts

- **Body:** `⨆ (σ₁₁ σ₁₂ σ₂₂ : ℝ × ℝ → ℝ) (_ : IsTestFn Ω σ₁₁) (_ : IsTestFn Ω σ₁₂) (_ : IsTestFn Ω σ₂₂) (_ : ∀ p, σ₁₁ p ^ 2 + 2 * σ₁₂ p ^ 2 + σ₂₂ p ^ 2 ≤ 1), ENNReal.ofReal (symGradPairing Ω w₁ w₂ σ₁₁ σ₁₂ σ₂₂)`. Since $|\Sigma|_F^2 = \sigma_{11}^2 + 2\sigma_{12}^2 + \sigma_{22}^2$ and the test class is symmetric under $\Sigma \mapsto -\Sigma$, this equals $|Ew|(\Omega)$ in $[0, \infty]$ verbatim.
- **Carrier / type:** Returns `ENNReal` ($[0, \infty]$).
- **Well-definedness independently of representatives:** Modifying $w_1$ or $w_2$ on a Lebesgue-null subset of $\Omega$ leaves every `symGradPairing` unchanged, hence leaves the supremum unchanged.
- **Characterization vs. consistency:** Exact characterization of $|Ew|(\Omega)$ (by Riesz representation, $Ew \in \mathcal{M}(\Omega; \mathbb{R}^{2\times 2}_{\mathrm{sym}})$ iff `symGradVariation Ω w₁ w₂ < ⊤`).
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values for $w \in L^1(\Omega; \mathbb{R}^2)$. (For non-integrable $w$, individual pairings may evaluate the Bochner integral to `0`; theorems using `symGradVariation` assume $w_1, w_2$ are integrable.)

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-BD-Variation.md` and `CrowdCollision.symGradVariation` match §2 (lines 406–415) faithfully.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-BD-Variation`.
