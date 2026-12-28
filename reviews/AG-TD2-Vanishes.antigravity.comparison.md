# Fidelity Audit: `AG-TD2-Vanishes`

Verdict: PASS

Rechecked on 9 December 2026: the Lean definition `CrowdCollision.TD2VanishesOn` is unchanged; the note's Statement and Fidelity sections were updated to state explicitly the intended domain ($u \in L^1_{\mathrm{loc}}(\Omega)$) and the total-definition convention outside it. Every row of the binder table and every definition verdict still holds.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.3, Lemma 4.1 (line 776) and §5.1 (lines 1111–1122).

- On a planar domain $\Omega \subset \mathbb{R}^2$, $TD^2 u = 0$ in distributions means $2 u_{xy} = 0$ and $u_{xx} - u_{yy} = 0$ in $\mathcal{D}'(\Omega)$, i.e., for every $\varphi \in C_c^\infty(\Omega)$,
  $$\int_\Omega u \, \partial_{xy}\varphi \, dx\,dy = 0 \qquad \text{and} \qquad \int_\Omega u \, (\partial_{xx}\varphi - \partial_{yy}\varphi) \, dx\,dy = 0.$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.TD2VanishesOn` has two parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(u : ℝ × ℝ → ℝ)` | `source` | Function $u$ (Lemma 4.1, line 775). |

## 3. Definition verdicts

- **Body:** `∀ φ, IsTestFn Ω φ → ∫ p in Ω, u p * dx (dy φ) p = 0 ∧ ∫ p in Ω, u p * (dx (dx φ) p - dy (dy φ) p) = 0` matches $TD^2 u = 0$ in $\mathcal{D}'(\Omega)$ verbatim (dropping the nonzero factor $2$ from the first component is equivalent).
- **Carrier / type:** Returns `Prop`.
- **Well-definedness independently of representatives:** Modifying `u` on a Lebesgue-null subset of `Ω` leaves both integrals unchanged.
- **Characterization vs. consistency:** Exact characterization of $TD^2 u = 0$ in distributions for $u \in L^1_{\mathrm{loc}}(\Omega)$.
- **Arbitrary choice / junk values:** No `Classical.choose`. For $u \in L^1_{\mathrm{loc}}(\Omega)$ (as in `MemW11` and `MemW110`) and smooth compactly supported $\varphi$, both integrals are genuine.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-TD2-Vanishes.md` and `CrowdCollision.TD2VanishesOn` match Lemma 4.1 verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-TD2-Vanishes`.
