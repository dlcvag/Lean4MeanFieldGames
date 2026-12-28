# Fidelity comparison: Wave-Duhamel-Initial-Value-1D

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before opening Lean or challenges

Evans2010.pdf §2.4.2, printed p. 81, Theorem 4(iii) and Example (i): for the one-dimensional integral u(x,t)=1/2 integral_0^t integral_{x-t+s}^{x+t-s} f(y,s) dy ds, the initial displacement is zero and the joint limit as (x,t)->(x0,0), t>0, is zero for every x0. The displayed general theorem assumes n>=2; the one-dimensional formula is the example. C^1 regularity on R x [0,infinity) suffices; continuity already suffices for this particular conclusion. No global bound or compact support is assumed.

Sources checked locally under `literature/books/foundations/`; bibliography keys were checked in `bibliography/mfgv10_nn.bib`. This section was written before reading the formal declarations. Other reviewers' comparisons were not read.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| f : ℝ → ℝ → ℝ | source |
| hf : ContDiffOn ℝ 1 (uncurried f) (univ ×ˢ Ici 0), the one-dimensional Example (i) case (plan.md §7 restricted cases) | ruled |
| x₀ : ℝ | source |
| p : ℝ×ℝ in the joint limit | source |
| 0<p.2 restricting the approach | source |
| waveDuhamel f x t: inner spatial binder y | source |
| waveDuhamel f x t: outer time binder s | source |

No project-defined structure or hypothesis bundle occurs. `waveDuhamel` is a plain definition with the parameters and integration binders listed above.

## Source against note, and note against Lean

The title and Statement explicitly restrict to one dimension. The Fidelity section identifies Evans's Theorem 4 and its one-dimensional Example (i), not a general-dimensional theorem. Strictly speaking Theorem 4's header has n>=2; “specialization” here means its one-dimensional analogue provided by the adjacent example, not substitution of n=1 into that header. This disclosed restriction is permitted by plan.md §7. The sufficient C1 regularity is independently checked below. The production signature in `lean/PDEBase/Hyperbolic/WaveDuhamel.lean` agrees with the human Statement. No independent challenge was supplied for this declaration; no challenge agreement or compilation receipt is claimed.

The conjunction asserts exact value zero at (x₀,0) and the joint upper-half-plane limit, not merely a time-only limit with x fixed. The filter is `𝓝[{p | 0<p.2}] (x₀,0)`. A sequence (x₀,1/n), n>=1, shows that the approach set accumulates there; this is not an empty-filter limit.

## Definition sub-verdicts and junk-value checks

Inspected `lean/PDEBase/Spec/Hyperbolic/Wave.lean`: `waveDuhamel f x t` is exactly `(integral s in 0..t, integral y in x-(t-s)..x+(t-s), f y s)/2`. **Body PASS:** signs, order of integration and factor 1/2 agree with Evans's Example (i). **Carrier PASS:** ordinary real-valued functions; total extension to negative times is irrelevant here. **Representative independence PASS:** no quotient or representative is used. **Characterization PASS on the stated domain:** it is the displayed formula, with genuine integrals under hf, not merely some solution consistent with the PDE. **Choice check PASS:** no Classical.choose or conditional fallback occurs in this definition; its totalized integral operations are harmless on the theorem's domain.

Indeed hf implies continuity. For each 0<=s<=t the inner section is continuous on its finite interval, and the integrated section is continuous on [0,t] by a spatial primitive or compact-parameter integration. Thus both integrals are integrable. This is also exactly what `waveDuhamel_intervalIntegrable` proves; its signature and proof were inspected. Dividing by 2 cannot be division by zero. The module separately proves `waveDuhamel_contDiffOn hf` with order 2 on the closed half-plane; on t>0 this yields actual two-sided derivatives, including the iterated derivatives used in the equation. Boundary right derivatives use `HasDerivWithinAt`, not an unsupported `deriv` value at zero.

## Independent verification, nonvacuity, and strength

Leibniz differentiation gives u_t=(1/2)∫₀ᵗ[f(x+t-s,s)+f(x-t+s,s)]ds and u_x=(1/2)∫₀ᵗ[f(x+t-s,s)-f(x-t+s,s)]ds. Because f is C1 on the compact regions involved, these differentiate once more: u_tt=f(x,t)+(1/2)∫₀ᵗ[f_x(x+t-s,s)-f_x(x-t+s,s)]ds and u_xx equals just that latter integral. Subtraction proves the full forced equation with no extra hypothesis or singular integral. The given regularity therefore suffices for the one-dimensional analogue.
For f≡1, u(x,t)=t²/2 for t>=0, so u_tt−u_xx=1, u(x,0)=0 and u_t=t→0. This is a nonzero-forcing witness, stronger evidence of nonvacuity than f=0 alone. There is no conclusion constant or existential witness; u is fixed by f. Local auxiliary bounds may depend on f and x₀ but are not asserted uniformly or added as hypotheses. Each note states one named component of Duhamel's theorem and actually proves that component; it does not substitute initial data alone for the PDE or vice versa. Its scalar, one-dimensional formulation is readable and sufficient for the advertised use.

Verdict: PASS

The source's explicitly identified one-dimensional formula, the note's stated component, and the actual Lean declaration agree, with real integrability, differentiability and nontrivial limiting filters where needed.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` returned exit 1 solely for an outdated generated book. It printed no statement-specific or zero-argument Prop warning for this batch; the five task-status warnings concern unrelated FGU/GPSM notes. Nothing was regenerated. This was source and declaration inspection, not a new build or kernel replay. No other comparison was read. None of the compact-support-on-restricted-measure, L-infinity-dual, vector-target or weak-compactness-of-L1 traps occurs here.
