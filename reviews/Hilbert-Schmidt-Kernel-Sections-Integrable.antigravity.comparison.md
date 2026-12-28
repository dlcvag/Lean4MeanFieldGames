# Audit comparison: `Hilbert-Schmidt-Kernel-Sections-Integrable`

Verdict: PASS

## Source reconstruction

- **Source:** Project lemma (`sources: []`), standard measure-theoretic helper (Fubini–Tonelli + Cauchy–Schwarz) for Hilbert–Schmidt integral operators.
- **Premises:**
  - Two $\sigma$-finite measure spaces $(X, \mu)$ and $(Y, \nu)$.
  - A scalar field $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$.
  - A kernel $K : X \times Y \to \mathbb{K}$ in $L^2(\mu \times \nu)$ and a function class $f \in L^2(Y, \nu; \mathbb{K})$.
- **Conclusion:** For $\mu$-almost every $x \in X$, $y \mapsto K(x, y) f(y)$ is $\nu$-integrable.

## Binder table

Target declaration: `AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator_integrable_ae` in `Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type u_1}`, `{Y : Type u_2}` | source | Underlying sets of the measure spaces $X$ and $Y$. |
| `[MeasurableSpace X]`, `[MeasurableSpace Y]` | source | Measurable structures on $X$ and $Y$. |
| `{𝕜 : Type u_3}`, `[RCLike 𝕜]` | source | Scalar field $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. |
| `(μ : Measure X)`, `(ν : Measure Y)` | source | Measures $\mu$ on $X$ and $\nu$ on $Y$. |
| `[SigmaFinite μ]`, `[SigmaFinite ν]` | source | $\sigma$-finiteness of $\mu$ and $\nu$, required for the product measure `μ.prod ν` and Fubini–Tonelli. |
| `(K : X × Y → 𝕜)` | source | Integral kernel $K : X \times Y \to \mathbb{K}$. |
| `(hK : MemLp K 2 (μ.prod ν))` | source | Square-integrability $K \in L^2(\mu \times \nu)$. |
| `(f : Lp 𝕜 2 ν)` | source | Square-integrable function class $f \in L^2(Y, \nu; \mathbb{K})$. |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** The conclusion is the `Integrable` predicate for `μ`-a.e. `x`, independent of the representative chosen for `f : Lp 𝕜 2 ν` (modifying `f` on a `ν`-null set preserves `Integrable ... ν`).
- **Note vs. Lean:** The note's Statement and Fidelity section match `hilbertSchmidtOperator_integrable_ae` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Hilbert-Schmidt-Kernel-Sections-Integrable`.
