# Fidelity comparison: Volume-Perspective-Geodesic-Convexity

## Premises recorded before opening Lean or the challenge

Source status: the note has `sources: []`, the `project-lemma` tag, and explicitly says that no printed source states this result. There is no cited passage to reconstruct or verify in `literature/` (that directory is absent in this checkout). The appropriate rule is `plan.md` section 7, "Restricted statements and project lemmas". This is not an audit claiming correspondence to a published theorem. The mathematical contract below was reconstructed from the note before opening its Lean or challenge; an independent proof sketch follows in the completed comparison.

For every U of class C^2 on the positive half-line with nonnegative second derivative there, and every two globally C^2 real functions X0,X1 with strictly positive derivatives everywhere, define s_tau=(1-tau)X0prime+tau X1prime and E(tau)=integral_0^1 s_tau U(1/s_tau). The second derivative identity is required for every tau strictly between zero and one, and convexity on the closed interval [0,1], including both endpoints. No degree-one or periodicity assumption is required for this energy calculation.

## Binder and hypothesis inventory

Because there is no claimed printed source, substantive data and assumptions are classified by the project-lemma ruling in section 7, with the independent proof below. Dummy variables of expressions impose no extra assumptions.

| Binder or hypothesis | Classification | Meaning |
|---|---|---|
| `U : ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Energy density. |
| `X₀ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | First spatial map. |
| `X₁ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Second spatial map. |
| `hU : ContDiffOn ℝ 2 U (Ioi 0)` | ruled (plan.md section 7, project-lemma rule) | C^2 on the positive half-line. |
| `hU_conv` | ruled (plan.md section 7, project-lemma rule) | Nonnegative ordinary second derivative throughout that half-line. |
| `s` in `hU_conv` | ruled (plan.md section 7, project-lemma rule) | Every real s. |
| `s ∈ Ioi 0` in `hU_conv` | ruled (plan.md section 7, project-lemma rule) | Condition s>0. |
| `hX₀ : ContDiff ℝ 2 X₀` | ruled (plan.md section 7, project-lemma rule) | Globally C^2 first map. |
| `hX₁ : ContDiff ℝ 2 X₁` | ruled (plan.md section 7, project-lemma rule) | Globally C^2 second map. |
| `hX₀_pos` | ruled (plan.md section 7, project-lemma rule) | Strictly positive derivative of X0 everywhere. |
| `a` in `hX₀_pos` | ruled (plan.md section 7, project-lemma rule) | Every real label. |
| `hX₁_pos` | ruled (plan.md section 7, project-lemma rule) | Strictly positive derivative of X1 everywhere. |
| `a` in `hX₁_pos` | ruled (plan.md section 7, project-lemma rule) | Every real label. |
| `let E : ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Specified integral energy, not a freely chosen function. |
| `τ` in the definition of `E` | typing | Real argument of the defined energy. |
| `a` in the definition of `E` | typing | Integration variable on [0,1]. |
| `s` in the perspective defining `E` | typing | Dummy argument of s*U(1/s). |
| `∀ τ` in the derivative conclusion | ruled (plan.md section 7, project-lemma rule) | Every real interpolation parameter satisfying the next condition. |
| `τ ∈ Ioo 0 1` | ruled (plan.md section 7, project-lemma rule) | Second-derivative assertion on the open parameter interval. |
| `a` in the second-derivative integral | typing | Integration variable on [0,1]. |
| `s` in its differentiated perspective | typing | Dummy argument at which the perspective is differentiated twice. |

## Comparison and independent proof

Verdict: PASS — the interior second-derivative identity and closed-interval convexity match the stated project result, with genuine local differentiation under the integral.

There is no printed-source theorem or standing source convention to import. The note explicitly states the smooth positive-slope result and labels it a project lemma. `lean/PDEBase/FokkerPlanck/QuantileGeodesicConvexity.lean:104` and `Challenges/PDEBase/FokkerPlanck/QuantileGeodesicConvexity.lean:47` have textually identical declaration headers and conclusions. They use the affine interpolation of derivatives inside the perspective, the square of X1'-X0' in the second derivative, `Ioo 0 1` for that identity, and `Icc 0 1` for convexity. This matches the Statement exactly. No project structure, hidden section variable, or separate assumption of integral differentiability occurs. The real `ConvexOn` predicate is the full Jensen inequality on the specified closed interval.

Independently put p=X0', q=X1', d=q-p and s_tau=p+tau*d. These slopes are positive for 0<=tau<=1. On the compact label interval [0,1], p and q have positive minima and finite maxima. Consequently s_tau stays in a compact positive interval for tau in [0,1], and also in a slightly larger open parameter interval. The perspective V(s)=s U(1/s) is C^2 on that positive range, so V(s_tau), V'(s_tau)d, and V''(s_tau)d^2 are continuous and uniformly bounded on compact parameter-label rectangles. Classical differentiation under a finite integral is therefore justified twice:

    E'(tau) = integral_0^1 V'(s_tau(a)) d(a) da,
    E''(tau) = integral_0^1 V''(s_tau(a)) d(a)^2 da.

The independently checked calculus identity V''(s)=s^(-3)U''(1/s) makes the integrand nonnegative. Continuity at the endpoints and nonnegative second derivative in the interior prove convexity on [0,1]. Alternatively, pointwise convexity of V composed with an affine map integrates directly to Jensen's inequality. The local bounds depend on U,X0,X1 and the fixed label interval; no uniform bound independent of these functions is asserted. No existential witness or numerical constant occurs in the conclusion.

## Definitions, vacuity, junk values, and scope

The perspective and local energy definitions pass the five checks: their bodies are the exact displayed formulas; their carriers are real functions; they use no quotient representatives; they determine the claimed functions exactly; and they involve no arbitrary choice. Values at nonpositive slopes can be arbitrary or totalized by Lean outside the asserted parameter domain. They do not affect any derivative or convexity conclusion here, because positivity persists uniformly on the compact integration interval near each parameter under consideration. All integrals used in the conclusion are finite integrals of continuous functions. The proof sketch uses compactness in the label variable; it does not silently assume a globally uniform lower bound on slopes over the whole real line.

A nontrivial example is U(r)=r^2, X0(a)=a, X1(a)=2a. Then E(tau)=1/(1+tau) on [0,1], its second derivative is 2/(1+tau)^3, and every hypothesis holds. Equal endpoint slopes give the legitimate constant case. The statement includes both endpoints in its convexity assertion; the derivative formula is advertised only in the interior. The same compact-positivity argument would extend that formula to endpoints, but this auxiliary lemma does not claim a maximal derivative-domain theorem or omit an endpoint of a cited source result. No exponent endpoint is involved.

The title and Statement concern linear interpolation of spatial maps. They do not prove that arbitrary lifts produce an optimal Wasserstein coupling on the circle. The motivating application to density energies additionally uses the degree-one lift/Jacobian hypotheses in Perspective-Energy-Representation; those are not hidden premises of the present energy calculation. Compact support, L-infinity duality, vector-valued estimates, and weak L1 compactness are irrelevant here.

## Mechanical evidence

`mfg.py coherence` emitted no warning specific to this statement, including no zero-argument Prop warning. It exited 1 for a stale `docs/ledger.csv`, and reported the still-claimed task of Periodic-Mass-Coordinates-Existence and the aggregate 379-upstream-note backlog. No record was changed. The implemented proof establishes actual `HasDerivAt` facts for the integral, and was inspected as supporting evidence, not used in place of the independent argument. No fresh kernel replay or other system's comparison was used.


Form validation: `mfg.py audit-form` accepted this comparison with PASS; the required verdict line, binder table, classifications, ruling references, and relative-path form passed.
