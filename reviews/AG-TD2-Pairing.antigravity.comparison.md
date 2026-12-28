# Fidelity Audit: `AG-TD2-Pairing`

Verdict: PASS

Rechecked on 9 December 2026: the Lean definition `CrowdCollision.TD2Pairing` is unchanged; the note's Statement and Fidelity sections were updated to state explicitly the intended domain ($\psi \in L^1_{\mathrm{loc}}(\Omega)$, $\Phi_1, \Phi_2$ test functions on $\Omega$) and the total-definition convention outside it. Every row of the binder table and every definition verdict still holds.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §5.1 (lines 1111–1122).

- For $\psi \in W^{1,1}(\Omega)$ and $\Phi = (\Phi_1, \Phi_2) \in C_c^\infty(\Omega; \mathbb{R}^2)$,
  $$\langle TD^2\psi, \Phi \rangle = \int_\Omega \psi\bigl(2\partial_{xy}\Phi_1 + (\partial_{xx} - \partial_{yy})\Phi_2\bigr)\,dx\,dy.$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.TD2Pairing` has four parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(ψ : ℝ × ℝ → ℝ)` | `source` | Stream function $\psi$ (§5.1, line 1115). |
| `(Φ₁ : ℝ × ℝ → ℝ)` | `source` | First component of test field $\Phi = (\Phi_1, \Phi_2)$ (§5.1, line 1113). |
| `(Φ₂ : ℝ × ℝ → ℝ)` | `source` | Second component of test field $\Phi = (\Phi_1, \Phi_2)$ (§5.1, line 1113). |

## 3. Definition verdicts

- **Body:** `∫ p in Ω, ψ p * (2 * dx (dy Φ₁) p + (dx (dx Φ₂) p - dy (dy Φ₂) p))` matches lines 1115–1121 verbatim.
- **Carrier / type:** Returns `ℝ`.
- **Well-definedness independently of representatives:** Modifying $\psi$ on a Lebesgue-null subset of $\Omega$ leaves the Lebesgue integral unchanged.
- **Characterization vs. consistency:** Exact characterization of the distributional pairing $\langle TD^2\psi, \Phi \rangle$ for $\psi \in L^1_{\mathrm{loc}}(\Omega)$ and $\Phi_1, \Phi_2 \in C_c^\infty(\Omega)$.
- **Arbitrary choice / junk values:** No `Classical.choose`. Outside the intended regime (non-integrable integrand or non-smooth $\Phi_i$), Bochner integration and `fderiv` return `0` (transparently documented in the Fidelity section); all uses apply it to integrable $\psi$ and `IsTestFn` test functions.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-TD2-Pairing.md` and `CrowdCollision.TD2Pairing` match §5.1 verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-TD2-Pairing`.
