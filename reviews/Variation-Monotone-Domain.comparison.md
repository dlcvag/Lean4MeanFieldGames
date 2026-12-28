# Audit comparison: `Variation-Monotone-Domain`

Verdict: PASS

## Source reconstruction

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.1, Definition 5.1(i) (printed p. 194) with the standing open-set convention of §5.1 (printed p. 193). Not a separately numbered theorem in the source, but an immediate consequence of the variational supremum definition on open sets.
- **Premises in source:**
  - Dimension $d \in \mathbb{N}$, open sets $\Omega', \Omega \subseteq \mathbb{R}^d$ with $\Omega' \subseteq \Omega$.
  - A function $u \in L^1(\Omega)$ (the domain of Definition 5.1(i)).
- **Conclusion in source:** $V_{\Omega'}(u) \le V_\Omega(u)$ in $[0, \infty]$.

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.variation_monotone_domain` in `Challenges.AnalysisBase.BoundedVariation.VariationAlgebra`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Ambient Euclidean dimension $d$ of $\mathbb{R}^d$ (includes $d = 0$, where both variations are `0`). |
| `{Ω' Ω : Set (E d)}` | source | Domains $\Omega', \Omega \subseteq \mathbb{R}^d$. |
| `(hΩ' : IsOpen Ω')` | standing | Open-set convention of Evans–Gariepy §5.1 (p. 193) for BV domains. |
| `(hΩ : IsOpen Ω)` | standing | Open-set convention of Evans–Gariepy §5.1 (p. 193) for BV domains. |
| `(hsub : Ω' ⊆ Ω)` | source | Domain inclusion $\Omega' \subseteq \Omega$. |
| `{u : E d → ℝ}` | source | Ambient real-valued function $u$. |
| `(hu : IntegrableOn u Ω volume)` | source | Integrability $u \in L^1(\Omega)$ from Evans–Gariepy Definition 5.1(i) (p. 194), ensuring all divergence pairings are genuine integrals rather than junk defaults. |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** `hu : IntegrableOn u Ω volume` ensures `u` is integrable on `Ω` and hence on `Ω'`, so `u * div φ.val` is integrable for every compactly supported `C¹` vector field `φ : UnitField d Ω'` or `UnitField d Ω`. The inequality holds in `ℝ≥0∞`, allowing infinite variation on either or both domains.
- **Note vs. Lean:** The note's Statement and Fidelity section match `variation_monotone_domain` faithfully and honestly note that global integrability on $\Omega$ is assumed (not merely local integrability).

## Coherence warnings

None reported by `mfg.py coherence` for `Variation-Monotone-Domain`.
