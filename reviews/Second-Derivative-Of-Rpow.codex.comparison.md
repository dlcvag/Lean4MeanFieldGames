# Fidelity comparison: Second-Derivative-Of-Rpow

Auditor: codex.

## Premises first — source reconstruction

Written before opening the full note, its Lean module, or its challenge. The citation metadata says `sources: []`. There is no cited printed source from which to reconstruct premises, quantifiers, standing assumptions, or conventions. The citation/fidelity search identifies this as a project lemma, not a transcription of a published theorem. No source premise will be inferred from the implementation or attributed to a paper. The applicable route is the project-lemma ruling in plan.md section 7: inspect the disclosure and supply an independent mathematical proof sketch. The reconstruction of the proposed lemma below is explicitly a reconstruction of the project claim, not of an unavailable source.

## Project claim and comparison

Quantify over every open I⊆ℝ, every positive C² function F:ℝ→ℝ on I, every real exponent a, and every t∈I. The claim is

(F^a)″(t)=a F(t)^(a−2) [F(t)F″(t)+(a−1)F′(t)²].

No restriction on a's sign, boundedness of I, or behavior of F outside I is assumed. There is no cited printed source; the note labels this an elementary project lemma and has the required tag. `lean/AnalysisBase/Convex/PowerLogCriteria.lean:31` and `Challenges/AnalysisBase/Convex/PowerLogCriteria.lean:19` have matching full signatures, and each factor, exponent and universal quantifier matches the note.

## Binder and hypothesis table

The mathematical data are universally quantified. Since no printed source is cited, the proposed mathematical assumptions are classified under the project-lemma ruling, not as source assumptions.

| Binder or hypothesis | Classification |
|---|---|
| `I : Set ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hI : IsOpen I` | ruled (plan.md section 7, project-lemma ruling) |
| `F : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hF_cd : ContDiffOn ℝ 2 F I` | ruled (plan.md section 7, project-lemma ruling) |
| `hF_pos : ∀ t ∈ I, 0 < F t` | ruled (plan.md section 7, project-lemma ruling) |
| `a : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| conclusion `t : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| conclusion membership `t ∈ I` | ruled (plan.md section 7, project-lemma ruling) |
| bound `t : ℝ` in `hF_pos` | typing |
| bound membership `t ∈ I` in `hF_pos` | ruled (plan.md section 7, project-lemma ruling) |
| bound `τ : ℝ` in the power function | typing |

## Independent proof and semantic checks

Fix t∈I. Since I is open, F is C² and positive on a neighborhood of t. The scalar function x↦x^a is smooth on (0,∞) for every real a. Thus throughout this neighborhood,

(F^a)′=aF^(a−1)F′.

Differentiating the product gives a(a−1)F^(a−2)(F′)²+aF^(a−1)F″. The positive-base identity F^(a−1)=F·F^(a−2) factors this into the claimed right side. The neighborhood identity is essential: equality of first derivatives only at t would not justify differentiating it.

`ContDiffOn ℝ 2`, openness, and positivity ensure both nested `deriv` operations denote genuine ordinary derivatives at t. Real exponentiation has its standard positive-base meaning; negative exponents and a−2 pose no singularity. There are no integrals or divisions. Definition checks pass for the bodies, carriers and characterization of these upstream notions; there are no project bundles, quotient representatives, or choice-dependent outputs. F outside I is irrelevant by locality of differentiation.

Nonvacuity: F≡1 on ℝ gives 0=0 for all a. A nonzero test is F(t)=t on I=(1,2), a=2, where both sides are 2. At a=0 both sides are 0; at a=1 the identity reduces to F″=F″. Negative exponents are included. An empty I makes a legitimate empty universal statement, but the preceding nonempty examples rule out systematic vacuity.

All variables and the evaluation point are universal; the coefficients a and a−1 and the exponent a−2 are explicit, with no existential constant or witness. This is the full differential identity advertised by the note. It is readable elementary calculus, and the compact-support, duality, weak-compactness and vector-target traps do not apply.

Verdict: PASS
The local smoothness hypotheses eliminate derivative and real-power junk values, and the full all-real-exponent identity matches the note and challenge.

## Mechanical warnings and scope of validation

`mfg.py coherence` reported an out-of-date `docs/ledger.csv` (1641 notes, one problem), plus claimed-task warnings for Power-Convexity-Criterion and Trace-Product-Square-Dimension-Bound. No statement-specific warning was printed. The global notice that 379 upstream declarations lack notes is a documentation backlog, not an extra premise. No argument-free project `Prop` warning occurred. The existing export contains only the target theorem in each local statement closure; direct inspection agrees that there are no project-defined bundles or hidden hypothesis fields. These modules import Mathlib only. No other auditor’s comparison was read. This is a fidelity audit, not a new build or kernel replay. The comparison is checked with `mfg.py audit-form`.
