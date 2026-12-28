# Fidelity Audit: `AG-Unit-Square`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §6.3, Proposition 6.3 (`eq:psi_a_nonunique`, lines 2408 and 2421–2423).

- Open unit square: $\Omega = (0, 1)^2$.
- Competitor family: $\psi_a(x, y) := xy + a \sin(\pi x)\sin(\pi y)$.

## 2. Table of binders and hypotheses

The note covers two definitions (`CrowdCollision.unitSquare`, which takes no parameters, and `CrowdCollision.squareFamily`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(a : ℝ)` (`squareFamily`) | `source` | Family parameter $a$ (`eq:psi_a_nonunique`, line 2421). |
| `(p : ℝ × ℝ)` (`squareFamily`) | `source` | Point $(x, y) \in \mathbb{R}^2$ (`eq:psi_a_nonunique`, line 2421). |

## 3. Definition verdicts

- **Body:** `unitSquare = Set.Ioo 0 1 ×ˢ Set.Ioo 0 1` and `squareFamily a p = p.1 * p.2 + a * sin (π * p.1) * sin (π * p.2)` match $(0, 1)^2$ and `eq:psi_a_nonunique` verbatim.
- **Carrier / type:** `unitSquare` has type `Set (ℝ × ℝ)`; `squareFamily` returns `ℝ`.
- **Well-definedness independently of representatives:** Explicit set product and elementary formula; no representatives involved.
- **Characterization vs. consistency:** Exact characterizations of $(0, 1)^2$ and $\psi_a$.
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Unit-Square.md` and `CrowdCollision.unitSquare`, `CrowdCollision.squareFamily` match §6.3 verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Unit-Square`.
