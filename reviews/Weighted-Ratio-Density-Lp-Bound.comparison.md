# Fidelity comparison: Weighted-Ratio-Density-Lp-Bound

Auditor: codex. Date: 2026-11-29.

## Source premises and quantifiers — recorded before reading Lean

GPV, literature/books/GomesPimentelVoskanyan2016.pdf, §4.5, printed/PDF pp. 46–47, Lemma 4.24 and (4.38)–(4.42). Fix smooth common drift b; positive m solving m_t+div(bm)=Δm; ρ solving the same equation; ρ=θm. The entropy context uses nonnegative densities and p>1 (explicit on p. 46); r>1 and q=pr/(r+p−1)>1. For each time, ∫ρ^q=∫θ^q m^q≤C∫θ^p m+C∫m^r. The printed proof is algebraic weighted Young with a=q/p∈(0,1), and actually permits C=1. No PDE fact is used by that estimate. General measures and nonnegative measurable functions with the necessary finite moments should admit the same proof. The source does not state a multiplicative Hölder bound, so that strengthening needs an independent proof.

Verdict: FAIL

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| α : Type* (both theorems) | typing | Underlying measure-space carrier; universe is bookkeeping. |
| [MeasurableSpace α] (both) | typing | Sigma algebra for measures and integrability. |
| μ : Measure α (both) | ruled | plan.md section 14 explicitly permits general measures for Lp estimates; independent proof below. |
| p : ℝ (both) | standing | Finite real exponent in GPV §4.5. |
| r : ℝ (both) | source | Density exponent in Lemma 4.24. |
| hp : 1<p (both) | standing | p>1 is explicit in (4.36), GPV p. 46; endpoint coverage is discussed below. |
| hr : 1<r (both) | source | Equation (4.39); endpoint coverage is discussed below. |
| m : α→ℝ (both) | source | Density, abstracted from the torus by plan.md section 14. |
| θ : α→ℝ (both) | source | Ratio in ρ=θm. |
| hm_pos (both) | source | m>0, weakened to almost everywhere since only integrals are involved. |
| hθ_nonneg (both) | standing | Nonnegative density-ratio/entropy regime; real powers are used on nonnegative bases. |
| hθm (both) | ruled | plan.md section 14: finite weighted moment replaces smoothness on the compact torus in the general measure setting; proof below. |
| hmr (both) | ruled | plan.md section 14: finite r moment in that same generalization. |
| q := p*r/(r+p−1) (both) | source | Definition (4.38), not an independently quantified exponent. |
| x in positivity and integrability expressions (both) | typing | Integration/a.e. variable in α; no new premise. |

Both Lean inequalities and the note are mathematically correct in their stated range. The failure is the explicit endpoint requirement of plan.md §§7 and 14: the note excludes p=1 and r=1 without explaining why, although the estimates remain valid there. This is a fidelity/coverage objection, not a refutation of the interior inequalities.

## Source against note; note against Lean

Read the two declarations at `lean/AnalysisBase/Lp/RegularityInequalities.lean:646` and `:689`, and their declarations in `Challenges/AnalysisBase/Lp/RegularityInequalities.lean`. The table applies separately to each theorem: they have identical inputs, with the same derived q, and different right-hand sides. Both conclude integrability of (θm)^q as well as the bound. There is no omitted measurability hypothesis: with a=q/p, the integrable nonnegative functions F=θ^p m and G=m^r have measurable positive powers, and their product agrees a.e. with (θm)^q. That identity gives the necessary measurability. No local structure hides a premise.

The note faithfully reports the additive GPV estimate and extends it to general measures, making the sufficient finite-moment conditions explicit and removing unused PDE assumptions. The multiplicative estimate is a valid strengthening by Hölder, rather than text literally printed in Lemma 4.24. The note’s explanation identifies that mechanism. The inherited positivity conditions are justified in the nonnegative-density setting; they are not a claim that arbitrary signed real powers obey these identities.

## Independent proof of the generalization

Since p,r>1, r+p−1>0 and a=r/(r+p−1) lies in (0,1). We have pa=q and a+r(1−a)=q. Thus a.e., (θm)^q=F^a G^(1−a). Hölder with conjugate exponents 1/a and 1/(1−a) proves integrability and ∫(θm)^q≤(∫F)^a(∫G)^(1−a). Weighted Young bounds this by a∫F+(1−a)∫G≤∫F+∫G. The proof uses no compactness, dimension, probability normalization, sigma-finiteness or PDE, so plan.md section 14 authorizes the measure-space generalization for restricted Lebesgue measures and periodic cells.

## Endpoint failure and concrete excluded cases

The plan.md §7 paragraph “Endpoints still need a reason” explicitly says the restricted-statement ruling does not excuse an endpoint where the result holds. Neither the Statement nor Fidelity gives a reason for excluding the following cases.

At p=1 and any r>1, q=1. The multiplicative conclusion reduces to the identity bound ∫θm≤∫θm, and the additive conclusion follows by adding ∫m^r≥0; integrability is already hθm. On [0,1] with Lebesgue measure, m=1,θ=2,p=1,r=2, the multiplicative estimate is 2≤2 and the additive one 2≤3. This is an explicit nonzero instance excluded solely by hp, and a counterexample to any contention that the endpoint must be excluded.

At r=1,p>1, q=1 and a=1/p. The same weighted Hölder proof still works, using F=θ^p m and G=m, and again gives both conclusions. On [0,1], m=1,θ=2,p=2,r=1, the estimates are 2≤2 and 2≤5. More strongly, this endpoint is valid for every admissible m,θ by the preceding proof. Thus even a degenerate-a justification for excluding p=1 would not explain excluding r=1. These are counterexamples to completeness/necessity of the range restriction, not counterexamples to the stated theorem. Infinity endpoints would require a separate norm formulation rather than literal substitution into real rpow; that does not resolve the finite endpoints above.

## Vacuity, constants, definitions and readability

All input integrals are explicitly integrable, and the output integrability is part of each conclusion, so no junk zero-integral proof is possible. Positive denominator and p>1 prevent zero division; nonnegative bases make real-power identities legitimate. The constant is exactly one, independent of α,μ,p,r,m,θ and dimension. The zero measure is harmless; the unit-interval examples show nonvacuity for positive measure and nonzero densities. No witnesses or arbitrary choices occur. The statement is readable and is not a weak lemma masquerading as the source PDE theorem: the source lemma’s analytic estimate is actually obtained. The support, L∞ duality, vector-target and weak-L¹ compactness traps are absent. Remedy: include endpoint results with accurate limiting formulations, or give a valid endpoint exclusion explanation under the project policy.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` reported no warning for this statement, including no argument-free `Prop` warning. Its exit 1 came from the unrelated missing notes `Box-C1-Poincare-Wirtinger-Top` and `Interval-C1-Poincare-Top`; it also printed five unrelated paper/task status warnings and an aggregate notice of 388 upstream declarations without notes. No other comparison or seeded fixture was read, no build was claimed, and no audit or git write command was run.
