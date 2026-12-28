# Fidelity Audit: `AG-TD2-Density`

Verdict: PASS

Rechecked on 9 December 2026: the Lean definition `CrowdCollision.HasTD2Density` is unchanged; the note's Statement and Fidelity sections were updated to state explicitly the intended domain ($\psi \in L^1_{\mathrm{loc}}(\Omega)$) and the total-definition convention outside it. Every row of the binder table and every definition verdict still holds.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.3 (`eq:dense_lifting_assumption`, line 732; `eq:unrelaxed_class_A`, line 751) and §5.1 (lines 1111–1122).

- On a planar domain $\Omega \subset \mathbb{R}^2$, $TD^2\psi \in L^1(\Omega; \mathbb{R}^2)$ in the sense of distributions means there exists $(g_1, g_2) \in L^1(\Omega; \mathbb{R}^2)$ such that
  $$\langle TD^2\psi, \Phi \rangle = \int_\Omega (g_1 \Phi_1 + g_2 \Phi_2)\,dx\,dy \qquad \forall\,\Phi = (\Phi_1, \Phi_2) \in C_c^\infty(\Omega; \mathbb{R}^2).$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.HasTD2Density` has four parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(ψ : ℝ × ℝ → ℝ)` | `source` | Stream function $\psi$ (`eq:unrelaxed_class_A`, line 751). |
| `(g₁ : ℝ × ℝ → ℝ)` | `source` | First component of the $L^1$ density of $TD^2\psi$ (line 751). |
| `(g₂ : ℝ × ℝ → ℝ)` | `source` | Second component of the $L^1$ density of $TD^2\psi$ (line 751). |

## 3. Definition verdicts

- **Body:** `IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧ ∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ → TD2Pairing Ω ψ Φ₁ Φ₂ = ∫ p in Ω, (g₁ p * Φ₁ p + g₂ p * Φ₂ p)` matches the distributional representation $TD^2\psi = (g_1, g_2) \in L^1(\Omega; \mathbb{R}^2)$ verbatim.
- **Carrier / type:** Returns `Prop`.
- **Well-definedness independently of representatives:** Modifying $\psi, g_1, g_2$ on a Lebesgue-null subset of $\Omega$ leaves both integrability and all integrals unchanged.
- **Characterization vs. consistency:** Exact characterization of $(g_1, g_2)$ being an $L^1$ density of $TD^2\psi$ on $\Omega$.
- **Arbitrary choice / junk values:** No `Classical.choose`. Since `g₁, g₂` are required to be `IntegrableOn` $\Omega$ and $\Phi_1, \Phi_2$ are smooth with compact support, the right-hand side integral is always genuine (and the left-hand side is genuine whenever $\psi \in L^1_{\mathrm{loc}}(\Omega)$).

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-TD2-Density.md` and `CrowdCollision.HasTD2Density` match §4.3 and §5.1 verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-TD2-Density`.
