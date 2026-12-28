# Audit comparison: `Hilbert-Schmidt-Kernel-Conjugate-Transpose`

Verdict: PASS

## Source reconstruction

- **Source:** Project lemma (`sources: []`), standard measure-theoretic helper for the adjoint of a Hilbert–Schmidt integral operator.
- **Premises:**
  - Two $\sigma$-finite measure spaces $(X, \mu)$ and $(Y, \nu)$.
  - A scalar field $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$.
  - A kernel $K : X \times Y \to \mathbb{K}$ belonging to $L^2(X \times Y, \mu \times \nu)$.
- **Conclusion:** The conjugate-transposed kernel $(y, x) \mapsto \overline{K(x, y)}$ belongs to $L^2(Y \times X, \nu \times \mu)$.

## Binder table

Target declaration: `AnalysisBase.FunctionalAnalysis.memLp_conj_swap` in `Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type u_1}`, `{Y : Type u_2}` | source | Underlying sets of the measure spaces $X$ and $Y$. |
| `[MeasurableSpace X]`, `[MeasurableSpace Y]` | source | Measurable structures on $X$ and $Y$. |
| `{𝕜 : Type u_3}`, `[RCLike 𝕜]` | source | Scalar field $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with conjugation `starRingEnd 𝕜`. |
| `(μ : Measure X)`, `(ν : Measure Y)` | source | Measures $\mu$ on $X$ and $\nu$ on $Y$. |
| `[SigmaFinite μ]`, `[SigmaFinite ν]` | source | $\sigma$-finiteness of $\mu$ and $\nu$ so that product measures `μ.prod ν` and `ν.prod μ` are well defined and `Prod.swap` is measure-preserving. |
| `{K : X × Y → 𝕜}` | source | Integral kernel $K : X \times Y \to \mathbb{K}$. |
| `(hK : MemLp K 2 (μ.prod ν))` | source | Square-integrability $K \in L^2(\mu \times \nu)$. |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** Both hypothesis and conclusion are `MemLp ... 2` predicates on well-defined product measures (`SigmaFinite μ`, `SigmaFinite ν`), so no Bochner integral fallback can make the conclusion vacuous.
- **Note vs. Lean:** The note's Statement and Fidelity section match `memLp_conj_swap` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Hilbert-Schmidt-Kernel-Conjugate-Transpose`.
