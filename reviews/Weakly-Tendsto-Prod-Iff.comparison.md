# Fidelity comparison — codex, 2026-11-28

## Premises reconstructed before reading the note statement or Lean

No printed source is listed in citation metadata. Independently, a net/filter in the binary product of real normed spaces converges weakly to (x,y) iff its two coordinates converge weakly to x and y. Compose with continuous coordinate projections for necessity, and decompose an arbitrary dual functional into its restrictions along the two injections for sufficiency. No completeness or proper-filter assumption is required.

## Binder inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| X : Type* | typing | First carrier. |
| Y : Type* | typing | Second carrier. |
| [NormedAddCommGroup X] | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. First normed additive structure. |
| [NormedSpace ℝ X] | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. First real scalar structure. |
| [NormedAddCommGroup Y] | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Second normed additive structure. |
| [NormedSpace ℝ Y] | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Second real scalar structure. |
| u : ℕ → X × Y | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Arbitrary sequence. |
| z : X × Y | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Specified candidate limit. |
| f : StrongDual ℝ (X × Y) | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Universal product test functional. |
| fx : StrongDual ℝ X | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Universal first-coordinate test functional. |
| fy : StrongDual ℝ Y | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Universal second-coordinate test functional. |
| n : ℕ in scalar-evaluation maps | typing | The sequence argument quantified by the limit atTop. |

## Source status and independent proof

This is explicitly tagged and described as a source-free project lemma, so the applicable justification is plan.md §7 rather than an invented book citation. The prior reconstruction covered general filters; this note deliberately states a sequence lemma and does not advertise a result about arbitrary nets. That scope serves sequences of coupled fields/weak derivatives and meets §14's readability/use requirement.

For necessity compose fx and fy with the continuous first and second projections. For sufficiency decompose f(x,y)=f(x,0)+f(0,y); the two restrictions are continuous linear functionals on X and Y. Add their scalar limits. This proves both directions for incomplete normed spaces as well. The conjunction on the right has exactly the intended scope: both universal functional assertions must hold. The two limits have the same sequence index and the same prescribed z; there are no independent subsequences or hidden choices.

## Note → Lean, definitions and traps

The actual production theorem in `lean/AnalysisBase/FunctionalAnalysis/WeakProduct.lean` and the same-named challenge target agree with the note in every quantifier and convergence filter. `atTop` is the ordinary nontrivial filter of natural numbers tending to infinity, and `nhds` is scalar convergence in ℝ. The dual means all continuous linear functionals, and testing scalar evaluations expresses weak convergence even though `StrongDual` itself bears its norm topology. The finite product norm is the sup norm; no project-defined structure, predicate or additional field occurs. Universes and lambda-bound n:ℕ are typing binders, not extra hypotheses.

Constant zero sequences give non-vacuous examples; e.g. real coordinate spaces and z=0. No derivatives, integrals, division, conditional supremum or arbitrary-choice fallback occurs. No existential witness or numerical constant is returned, and the candidate limit is fixed before all functional tests. The claim is an equivalence about convergence, not an existence or compactness claim; it does not infer subsequences from L¹ boundedness. The compact-support, L∞-duality and vector-integration traps are also absent. This is the whole named project lemma, not a weak substitute for a cited theorem.

Verdict: PASS — note, production statement and challenge give the same coordinate characterization, justified by the independent continuous-dual decomposition.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement or its definition closure, including no nullary Prop warning. It exited 1 for unrelated missing notes Box-C1-Face-Trace-Inequality-Top, Box-C1-Poincare-Face-Top, Box-C1-Slice-Holder-Top, and an out-of-date built book. Its five task-status warnings concern FGU/GPSM paper notes, not this statement. Thus this is not a claim that the repository-wide coherence gate passed. This review compares source text, note, actual Lean signature and definitions; no new build or kernel replay was run. No other comparison or audit fixture was read.

