# Fidelity Audit: `AG-TD2-Variation`

Verdict: PASS

Rechecked on 9 December 2026: the Lean definition `CrowdCollision.TD2Variation` is unchanged; the note's Statement and Fidelity sections were updated to state explicitly the intended domain ($\psi \in L^1_{\mathrm{loc}}(\Omega)$) and the total-definition convention outside it. Every row of the binder table and every definition verdict still holds.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §2 (line 399), §4.4 (line 919), and §5.1 (lines 1108–1145).

- For $\psi \in W^{1,1}(\Omega)$, $|TD^2\psi|(\Omega)$ is the total mass of the total variation measure of the distributional vector measure $TD^2\psi \in \mathcal{M}(\Omega; \mathbb{R}^2)$, equivalently
  $$|TD^2\psi|(\Omega) = \sup\left\{\langle TD^2\psi, \Phi \rangle : \Phi \in C_c^\infty(\Omega; \mathbb{R}^2),\ |\Phi| \le 1\right\} \in [0, \infty].$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.TD2Variation` has two parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(ψ : ℝ × ℝ → ℝ)` | `source` | Stream function $\psi$ (§5.1, line 1108). |

## 3. Definition verdicts

- **Body:** `⨆ (Φ₁ Φ₂ : ℝ × ℝ → ℝ) (_ : IsTestFn Ω Φ₁) (_ : IsTestFn Ω Φ₂) (_ : ∀ p, Φ₁ p ^ 2 + Φ₂ p ^ 2 ≤ 1), ENNReal.ofReal (TD2Pairing Ω ψ Φ₁ Φ₂)`. By symmetry $\Phi \mapsto -\Phi$, this equals $\sup |\langle TD^2\psi, \Phi \rangle| \in [0, \infty]$ verbatim.
- **Carrier / type:** Returns `ENNReal` ($[0, \infty]$).
- **Well-definedness independently of representatives:** Modifying $\psi$ on a Lebesgue-null subset of $\Omega$ leaves every `TD2Pairing` unchanged, hence leaves the supremum unchanged.
- **Characterization vs. consistency:** Exact characterization of $|TD^2\psi|(\Omega)$ (by Riesz representation, $TD^2\psi \in \mathcal{M}(\Omega; \mathbb{R}^2)$ iff `TD2Variation Ω ψ < ⊤`).
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values for $\psi \in L^1_{\mathrm{loc}}(\Omega)$ (all theorems using `TD2Variation` assume $\psi \in W^{1,1}(\Omega)$ or `IntegrableOn ψ Ω`).

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-TD2-Variation.md` and `CrowdCollision.TD2Variation` match §5.1 faithfully.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-TD2-Variation`.
