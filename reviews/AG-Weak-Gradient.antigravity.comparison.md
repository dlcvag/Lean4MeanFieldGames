# Fidelity Audit: `AG-Weak-Gradient`

Verdict: PASS

Rechecked on 9 December 2026: the Lean definition `CrowdCollision.HasWeakGrad` is unchanged; the note's Statement and Fidelity sections were updated to state explicitly the intended domain ($u, g_1, g_2 \in L^1_{\mathrm{loc}}(\Omega)$) and the total-definition convention outside it. Every row of the binder table and every definition verdict still holds.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §2 (line 394, standard Sobolev space $W^{1,1}(\Omega)$).

- On a planar domain $\Omega \subset \mathbb{R}^2$, $(g_1, g_2)$ is the weak gradient of $u$ on $\Omega$ if for every $\varphi \in C_c^\infty(\Omega)$,
  $$\int_\Omega u\,\partial_x\varphi\,dx\,dy = -\int_\Omega g_1\varphi\,dx\,dy \qquad \text{and} \qquad \int_\Omega u\,\partial_y\varphi\,dx\,dy = -\int_\Omega g_2\varphi\,dx\,dy.$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.HasWeakGrad` has four parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(u : ℝ × ℝ → ℝ)` | `standing` | Scalar function $u$ (§2, line 394). |
| `(g₁ : ℝ × ℝ → ℝ)` | `standing` | Weak $x$-derivative $\partial_x u$ (§2, line 394). |
| `(g₂ : ℝ × ℝ → ℝ)` | `standing` | Weak $y$-derivative $\partial_y u$ (§2, line 394). |

## 3. Definition verdicts

- **Body:** `∀ φ, IsTestFn Ω φ → ∫ p in Ω, u p * dx φ p = -∫ p in Ω, g₁ p * φ p ∧ ∫ p in Ω, u p * dy φ p = -∫ p in Ω, g₂ p * φ p` matches the standard weak-gradient integration-by-parts identity verbatim.
- **Carrier / type:** Returns `Prop`.
- **Well-definedness independently of representatives:** Modifying `u, g₁, g₂` on a Lebesgue-null subset of `Ω` leaves both integrals unchanged.
- **Characterization vs. consistency:** Exact characterization of $(g_1, g_2)$ being the weak gradient of $u$ on $\Omega$ for $u, g_1, g_2 \in L^1_{\mathrm{loc}}(\Omega)$.
- **Arbitrary choice / junk values:** No `Classical.choose`. Integrability is not bundled into `HasWeakGrad` (so non-integrable functions could hit the `0` junk value of Bochner integration), which is transparently documented in the Statement and Fidelity sections; `MemW11` and every theorem using `HasWeakGrad` assume `IntegrableOn` for `u, g₁, g₂`.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Weak-Gradient.md` and `CrowdCollision.HasWeakGrad` match the standard definition used in §2 verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Weak-Gradient`.
