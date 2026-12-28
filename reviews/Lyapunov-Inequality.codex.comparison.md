# Fidelity audit: Lyapunov-Inequality

Auditor: codex (OpenAI); 2026-11-27. Independent comparison; no other auditor comparison consulted.

## Source premises recorded before reading Lean

No printed source is claimed (project lemma). Independently reconstructed interpolation claim: for every measurable normed-space-valued function, any exponents p,q,r with reciprocal relation 1/p=theta/q+(1-theta)/r and 0≤theta≤1, the intermediate Lp seminorm is at most ||f||q^theta ||f||r^(1-theta), whenever the endpoint memberships make the expressions meaningful. The multiplicative constant is exactly one and independent of the function and measure. The extended exponents, zero exponent and endpoint weights need explicit conventions. `docs/SPEC_CHANGES.md`, 1 November 2026, records inclusion of infinity in all three exponents.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| α : Type* | typing | Underlying carrier |
| m : MeasurableSpace α | ruled | plan.md section 14 general measures; norm-only proof below |
| μ : Measure α | ruled | plan.md section 14 general measures |
| F : Type* | typing | Value carrier |
| [NormedAddCommGroup F] | ruled | plan.md section 14 asks only for the structure used; proof uses only the norm |
| p₀ : ℝ≥0∞ | ruled | plan.md section 7 project-lemma decision of 22 November 2026; independent proof below; docs/SPEC_CHANGES.md 1 November 2026 includes infinity |
| p₁ : ℝ≥0∞ | ruled | plan.md section 7 project-lemma decision of 22 November 2026; independent proof below; docs/SPEC_CHANGES.md 1 November 2026 includes infinity |
| p_θ : ℝ≥0∞ | ruled | plan.md section 7 project-lemma decision of 22 November 2026; independent proof below; docs/SPEC_CHANGES.md 1 November 2026 includes infinity |
| f : α → F | ruled | plan.md section 7 project-lemma decision of 22 November 2026; independent proof below |
| hp₀ : p₀ ≠ 0 | ruled | plan.md section 7 project-lemma decision of 22 November 2026; independent proof below; excludes zero-exponent convention |
| hp₁ : p₁ ≠ 0 | ruled | plan.md section 7 project-lemma decision of 22 November 2026; independent proof below |
| θ : ℝ | ruled | plan.md section 7 project-lemma decision of 22 November 2026; independent proof below; interpolation weight |
| hθ : 0 ≤ θ | ruled | plan.md section 7 project-lemma decision of 22 November 2026; independent proof below |
| hθ_le : θ ≤ 1 | ruled | plan.md section 7 project-lemma decision of 22 November 2026; independent proof below |
| hp_rel : p_θ⁻¹ = ofReal (1-θ)*p₀⁻¹ + ofReal θ*p₁⁻¹ | ruled | docs/SPEC_CHANGES.md 1 November 2026: extended-real exponent relation |
| hf : AEStronglyMeasurable f μ | ruled | plan.md section 7 project-lemma decision of 22 November 2026; independent proof below; ensures the intended seminorm branches |
| eLpNorm f p_θ ≤ (eLpNorm f p₀)^(1-θ) * (eLpNorm f p₁)^θ | ruled | plan.md section 7 project-lemma decision of 22 November 2026; independent proof below; universal bound with constant one |

## Note → Lean and independent proof

Verdict: PASS

The note expressly identifies a project lemma with no printed source. Its actual Statement is stronger than an interpolation theorem restricted to finite endpoint norms: it allows extended-valued seminorms under a.e. strong measurability alone. That stronger formulation is valid. It matches `lean/AnalysisBase/Lp/Lyapunov.lean:29` and the challenge, including the weight order, all infinite-exponent cases, and x^0=1 and 0*infinity=0 conventions. `docs/SPEC_CHANGES.md`, 1 November 2026, records the endpoint enlargement.

Proof independent of the implementation: theta=0 or theta=1 makes the reciprocal relation force p_theta equal to the corresponding endpoint; the bound is equality, even when the other seminorm is zero or infinity. Suppose 0<theta<1. If either endpoint seminorm is zero, positive endpoint exponent and a.e. measurability force f=0 a.e., so every seminorm is zero and the inequality holds. Otherwise, if one endpoint seminorm is infinite, the right side is infinite and the assertion is immediate. It remains to treat finite positive endpoint seminorms. For finite endpoints, integrate ||f||^((1-theta)*p_theta) times ||f||^(theta*p_theta) and apply Hölder with exponents p0/((1-theta)*p_theta) and p1/(theta*p_theta), whose reciprocals sum to one. Take the p_theta-th root. If one endpoint is infinity, bound its factor by the essential supremum and integrate the remaining finite-exponent factor. If both are infinity, so is p_theta and the bound is equality. This proof uses a scalar norm only, hence works on any measure and for any normed additive commutative target, including incomplete targets and exponents below one.

The right side of hp_rel is finite: both endpoint inverse exponents are finite because p0,p1 are nonzero, and the two coefficients are finite. Thus p_theta cannot be zero (its inverse would be infinity). Infinity exponents have inverse zero; Lean's `toReal` zero at infinity is never used as the exponent relation. All potentially singular endpoints are treated explicitly. No endpoint membership or finite-measure hypothesis is missing.

## Definitions, witnesses and traps

The scalar quantities are extended `eLpNorm`, not a real-valued Bochner integral or a real norm that silently maps infinity to zero. I inspected the current upstream definition: a.e. strong measurability is tested before the p=0/p=infinity/finite-positive branches, with infinity on failure. hf rules out that exceptional branch. At finite positive exponent the nonnegative integral may honestly equal infinity. At infinity it is the essential supremum. These definitions have the intended bodies and carriers, are invariant under a.e. equality, characterize the stated extended seminorms, and are not dependent on a chosen representative. There are no project-defined bundles in the target.

There is no existential witness and no variable constant: the multiplicative constant is exactly one, independent of the function, measure and exponents. The zero function, nonzero constants on a probability space, and functions with infinite endpoint seminorm demonstrate the actual boundary cases rather than empty premises. The note's L1–L-infinity example follows by p0=1, p1=infinity and theta=1-1/p. No derivative, compact-support convention, false scalar-dual identification or L1 weak-compactness assertion is involved. This is the full intended interpolation bound, including the endpoints which the earlier challenge omitted.

## Mechanical and scope checks

`python3 tools/mfg.py coherence` completed with no warning for this statement and no nullary-Prop warning in its closure. Its three task warnings concern unrelated paper results; its sole failure is the stale built book edition. No regeneration or new Lean compilation was performed. The production signature agrees with the named challenge. No other auditor comparison or seeded-test expectation was read.

