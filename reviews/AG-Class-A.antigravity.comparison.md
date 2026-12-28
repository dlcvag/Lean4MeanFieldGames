# Fidelity Audit: `AG-Class-A`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.2 (`eq:dense_energy_TD2`, line 705) and §4.3 (`eq:unrelaxed_class_A`, lines 746–755).

- Given a domain $\Omega \subset \mathbb{R}^2$ and a boundary lifting $\psi_b$:
  $$\mathcal{A} := \left\{\psi \in W^{1,1}(\Omega) : TD^2\psi \in L^1(\Omega; \mathbb{R}^2),\ \psi - \psi_b \in W^{1,1}_0(\Omega)\right\},$$
  and for $\psi \in \mathcal{A}$,
  $$J[\psi] := \frac{1}{\pi}\int_\Omega |TD^2\psi| \, dx\,dy.$$

## 2. Table of binders and hypotheses

The note covers two definitions (`CrowdCollision.classA` and `CrowdCollision.energyA`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` (both definitions) | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(ψb : ℝ × ℝ → ℝ)` (`classA`) | `source` | Boundary lifting $\psi_b$ (`eq:unrelaxed_class_A`, line 753). |
| `(ψ : ℝ × ℝ → ℝ)` (`energyA`) | `source` | Stream function $\psi$ (`eq:dense_energy_TD2`, line 706). |

## 3. Definition verdicts

- **Body:** `classA Ω ψb = {ψ | MemW11 Ω ψ ∧ (∃ g₁ g₂, HasTD2Density Ω ψ g₁ g₂) ∧ MemW110 Ω (fun p => ψ p - ψb p)}` matches `eq:unrelaxed_class_A` verbatim. `energyA Ω ψ` is `π⁻¹ * ∫ p in Ω, √((Classical.choose h).1 p ^ 2 + (Classical.choose h).2 p ^ 2)` when `h : ∃ g, HasTD2Density Ω ψ g.1 g.2` holds, and `0` otherwise, matching `eq:dense_energy_TD2`.
- **Carrier / type:** `classA` returns `Set (ℝ × ℝ → ℝ)`; `energyA` returns `ℝ`.
- **Well-definedness independently of representatives:** On an open set $\Omega$, any two $L^1$ densities of $TD^2\psi$ agree a.e., so the integral in `energyA` does not depend on the representative picked by `Classical.choose`, and modifying $\psi$ on a null set leaves both `classA` membership and `energyA` unchanged.
- **Characterization vs. consistency:** Exact characterization of $\mathcal{A}$ and $J[\psi]$ for $\psi \in \mathcal{A}$.
- **Arbitrary choice / junk values:** `energyA` uses `Classical.choose` to pick a density `(g₁, g₂)` (value-independent as noted above) and returns the junk value `0` when no density exists (outside $\mathcal{A}$, transparently documented in the Fidelity section). All theorems using `energyA` assume `ψ ∈ classA` or `∃ g₁ g₂, HasTD2Density`.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Class-A.md` and the Lean definitions `CrowdCollision.classA` and `CrowdCollision.energyA` match `eq:unrelaxed_class_A` and `eq:dense_energy_TD2` faithfully.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Class-A`.
