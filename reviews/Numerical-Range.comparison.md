# Audit comparison: `Numerical-Range`

Verdict: PASS

## Source reconstruction

- **Source:** H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), §11.4, Proposition 11.33 (printed p. 367).
- **Premises in source:**
  - A complex Hilbert space $H$ (with inner product $(\cdot, \cdot)$ linear in the first argument and conjugate-linear in the second).
  - A bounded linear operator $T \in \mathcal{L}(H)$.
- **Definition in source:** $W(T) = \{ (Tu, u) \in \mathbb{C} : u \in H,\ \|u\| = 1 \} \subseteq \mathbb{C}$.

## Binder table

Target declaration: `AnalysisBase.FunctionalAnalysis.numericalRange` in `AnalysisBase.Spec.FunctionalAnalysis.NumericalRange`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{H : Type u_1}` | source | Ambient complex inner product space $H$ in Brezis §11.4, Proposition 11.33. |
| `[NormedAddCommGroup H]`, `[InnerProductSpace ℂ H]` | ruled | Generalizes Brezis's complex Hilbert space to a complex inner product space by omitting completeness (not needed for the definition), as permitted by plan.md section 14; see generalization note below. |
| `(T : H →L[ℂ] H)` | source | Continuous complex-linear operator $T \in \mathcal{L}(H)$ in Brezis Proposition 11.33. |

## Generalization note

Every complex Hilbert space is a complex inner product space, and the set $\{ \langle u, Tu \rangle : \|u\| = 1 \}$ is well-defined without completeness.

## Definition verdicts

- **Body:** `{z | ∃ u : H, ‖u‖ = 1 ∧ ⟪u, T u⟫_ℂ = z}`. Pass. Because Mathlib's `⟪·, ·⟫_ℂ` is conjugate-linear in the first slot and linear in the second, `⟪u, T u⟫_ℂ` equals Brezis's `(Tu, u)` (in particular, `⟪u, λ • u⟫_ℂ = λ` for unit `u`, so point spectrum lies in `W(T)`).
- **Carrier or type:** `Set ℂ`. Pass. Matches $W(T) \subseteq \mathbb{C}$.
- **Well-defined independently of representatives:** Pass. No quotient or representative choice is involved.
- **Characterizes what the source means:** Pass. The set comprehension is the literal definition of $W(T)$ on p. 367 of Brezis.
- **Dependence on arbitrary choices or junk values:** Pass. Uses only existential membership, norm, and inner product, with no `Classical.choose` or junk defaults.

## Note vs. Lean

The note's Statement and Fidelity section match `AnalysisBase.FunctionalAnalysis.numericalRange` faithfully and clearly explain the inner-product linearity convention.

## Coherence warnings

None reported by `mfg.py coherence` for `Numerical-Range`.
