# Fidelity Audit: `AG-Class-B`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §5.1 (`eq:XT_definition`, `eq:relaxed_class_B`, lines 1102–1145).

- Given a domain $\Omega \subset \mathbb{R}^2$ and a boundary lifting $\psi_b$:
  $$\mathcal{B} := \left\{\psi \in W^{1,1}(\Omega) : TD^2\psi \in \mathcal{M}(\Omega; \mathbb{R}^2),\ \psi - \psi_b \in W^{1,1}_0(\Omega)\right\},$$
  and $\mathcal{J}[\psi] := \frac{1}{\pi} |TD^2\psi|(\Omega)$.

## 2. Table of binders and hypotheses

The note covers two definitions (`CrowdCollision.classB` and `CrowdCollision.energyB`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` (both definitions) | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(ψb : ℝ × ℝ → ℝ)` (`classB`) | `source` | Boundary lifting $\psi_b$ (`eq:relaxed_class_B`, line 1131). |
| `(ψ : ℝ × ℝ → ℝ)` (`energyB`) | `source` | Stream function $\psi$ (line 1142). |

## 3. Definition verdicts

- **Body:** `classB Ω ψb = {ψ | MemW11 Ω ψ ∧ TD2Variation Ω ψ < ⊤ ∧ MemW110 Ω (fun p => ψ p - ψb p)}` and `energyB Ω ψ = ENNReal.ofReal π⁻¹ * TD2Variation Ω ψ` match `eq:relaxed_class_B` and $\mathcal{J}[\psi] = \pi^{-1}|TD^2\psi|(\Omega)$ verbatim (with $TD^2\psi \in \mathcal{M}(\Omega; \mathbb{R}^2)$ characterized by finite total variation `TD2Variation Ω ψ < ⊤` via Riesz representation).
- **Carrier / type:** `classB` returns `Set (ℝ × ℝ → ℝ)`; `energyB` returns `ENNReal` ($[0, \infty]$).
- **Well-definedness independently of representatives:** Modifying $\psi$ on a Lebesgue-null subset of $\Omega$ leaves `MemW11`, `TD2Variation`, `MemW110`, `classB`, and `energyB` unchanged.
- **Characterization vs. consistency:** Exact characterization of $\mathcal{B}$ and $\mathcal{J}[\psi]$ (by Riesz representation, a distribution on an open set $\Omega$ is a finite Radon measure iff its total variation over smooth compactly supported test functions with $|\Phi| \le 1$ is finite).
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values (`ENNReal` naturally accommodates $+\infty$ outside $\mathcal{B}$).

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Class-B.md` and the Lean definitions `CrowdCollision.classB` and `CrowdCollision.energyB` match §5.1 faithfully.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Class-B`.
