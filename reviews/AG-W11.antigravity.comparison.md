# Fidelity Audit: `AG-W11`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §2 (line 394).

- Standard Sobolev space $W^{1,1}(\Omega)$: functions $u \in L^1(\Omega)$ admitting weak partial derivatives $(g_1, g_2) \in L^1(\Omega; \mathbb{R}^2)$.

## 2. Table of binders and hypotheses

The definition `CrowdCollision.MemW11` has two parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(u : ℝ × ℝ → ℝ)` | `standing` | Scalar function $u$ tested for membership in $W^{1,1}(\Omega)$ (§2, line 394). |

## 3. Definition verdicts

- **Body:** `IntegrableOn u Ω ∧ ∃ g₁ g₂, IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧ HasWeakGrad Ω u g₁ g₂` matches $u \in W^{1,1}(\Omega)$ verbatim.
- **Carrier / type:** Returns `Prop`.
- **Well-definedness independently of representatives:** Modifying `u` on a Lebesgue-null subset of `Ω` leaves integrability and `HasWeakGrad` unchanged.
- **Characterization vs. consistency:** Exact characterization of $W^{1,1}(\Omega)$ on an open set $\Omega \subseteq \mathbb{R}^2$.
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values (`u, g₁, g₂` are all explicitly required to be `IntegrableOn` $\Omega$, so all integrals in `HasWeakGrad` are genuine).

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-W11.md` and `CrowdCollision.MemW11` match §2 verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-W11`.
