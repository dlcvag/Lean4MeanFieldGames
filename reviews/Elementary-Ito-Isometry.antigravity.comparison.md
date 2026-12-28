Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 3.1, Lemma 3.1.5, (3.1.9)–(3.1.11), printed p. 26:

> If $\varphi(t, \omega)$ is bounded and elementary then
> $$E\left[\left(\int_S^T \varphi(t, \omega)\,dB_t(\omega)\right)^2\right] = E\left[\int_S^T \varphi(t, \omega)^2\,dt\right]. \quad (3.1.11)$$

## Declarations

`Challenges.AnalysisBase.Stochastic.ItoIsometry` states:

1. `ElementaryGen.toLp_ae_eq`: `g.toLp P =ᵐ[(timeVolume S T).prod P] Function.uncurry g.process`
2. `ElementaryGen.integral_ae_eq`: `g.integral B P =ᵐ[P] fun ω ↦ g.e ω * (B g.b ω - B g.a ω)`
3. `norm_elementaryIntegral`: `‖elementaryIntegral B ℱ P S T φ‖ = ‖elementaryEmbedding ℱ P S T φ‖`
4. `integral_sq_elementary`:
```lean
∫ ω, (φ.sum fun g c ↦ c * (g.e ω * (B g.b ω - B g.a ω))) ^ 2 ∂P =
  ∫ ω, ∫ t, (φ.sum fun g c ↦ c * g.process t ω) ^ 2 ∂(timeVolume S T) ∂P
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `{mΩ : MeasurableSpace Ω}`, `{ℱ : Filtration ℝ≥0 mΩ}`, `{P : Measure Ω}` | source | Filtered measure space $(\Omega, \mathcal F, (\mathcal F_t), P)$. |
| `{S T : ℝ≥0}` | source | Time interval endpoints $S, T \ge 0$. |
| `g : ElementaryGen ℱ S T` / `φ : ElementaryGen ℱ S T →₀ ℝ` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST2) | Bounded adapted step generators on `[S, T]` and their finite linear combinations (strictly generalizing partition-based bounded elementary functions in (3.1.9)). |
| `[IsFiniteMeasure P]` (part 1) | source | Ensures the bounded generator lies in $L^2(dt \otimes P)$ (generalizing probability measure). |
| `hB : IsFilteredPreBrownianReal B ℱ P` (parts 2–4) | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion for `ℱ` (implies `IsProbabilityMeasure P` and increment independence). |

## Conclusion and non-vacuity

- Parts 1–2 explicitly certify that `ElementaryGen.toLp` and `ElementaryGen.integral` agree almost everywhere with the intended functions rather than taking the fallback value `0`.
- Part 3 is the exact $L^2$ norm isometry used for continuous extension, and part 4 is Øksendal's (3.1.11) written directly on functions with genuine integrability on both sides.
- Works for all $S, T \ge 0$ (including $S \ge T$, where both sides are $0$).

## Note vs Lean

`vault/AnalysisBase/Stochastic/Elementary-Ito-Isometry.md` matches all four declarations and Øksendal Lemma 3.1.5 accurately.

## Verdict

Verdict: PASS.
