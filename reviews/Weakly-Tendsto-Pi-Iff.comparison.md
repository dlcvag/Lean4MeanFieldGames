# Fidelity comparison — codex, 2026-11-28

## Premises reconstructed before reading the note statement or Lean

No printed source is listed in citation metadata. Independently, weak convergence in a finite product of real normed spaces is equivalent to weak convergence in each coordinate, for every net/filter and every candidate limit. Coordinate projections give necessity; every continuous functional on a finite product is the sum of its restrictions to coordinate injections, giving sufficiency. Finiteness is essential for the normed product formulation; the empty product causes no problem.

## Binder inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| ι : Type* | typing | Index carrier. |
| [Fintype ι] | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Finite index set stated in title and Statement. |
| X : ι → Type* | typing | Family of carriers. |
| [∀ i, NormedAddCommGroup (X i)] | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Normed additive structures. |
| [∀ i, NormedSpace ℝ (X i)] | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Real scalar structures. |
| u : ℕ → ∀ i, X i | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Arbitrary sequence, not an arbitrary net claimed in prose. |
| z : ∀ i, X i | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Specified candidate limit. |
| f : StrongDual ℝ (∀ i, X i) | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Universal product test functional. |
| i : ι | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Universal coordinate. |
| fi : StrongDual ℝ (X i) | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Universal coordinate test functional. |
| n : ℕ in scalar-evaluation maps | typing | The sequence argument quantified by the limit atTop. |

## Source status and independent proof

This is explicitly tagged and described as a source-free project lemma, so the applicable justification is plan.md §7 rather than an invented book citation. The prior reconstruction covered general filters; this note deliberately states a sequence lemma and does not advertise a result about arbitrary nets. That scope serves sequences of coupled fields/weak derivatives and meets §14's readability/use requirement.

Compose every coordinate functional with the continuous projection to get the forward implication. Conversely, for each product functional f, set f_i=f∘single_i. Every vector v equals the finite sum of its coordinate injections, so f(v)=∑ᵢf_i(v_i). Finite sums preserve scalar convergence, giving f(u_n)→f(z). This proves both directions with no completeness. The empty index type gives the zero space and a true equivalence, not an inconsistent hypothesis; a singleton recovers the ordinary test-functional definition. Finiteness is explicit and necessary for the stated sup-norm product construction. All coordinate conclusions use the same z and the same sequence, with no separately chosen subsequences.

## Note → Lean, definitions and traps

The actual production theorem in `lean/AnalysisBase/FunctionalAnalysis/WeakProduct.lean` and the same-named challenge target agree with the note in every quantifier and convergence filter. `atTop` is the ordinary nontrivial filter of natural numbers tending to infinity, and `nhds` is scalar convergence in ℝ. The dual means all continuous linear functionals, and testing scalar evaluations expresses weak convergence even though `StrongDual` itself bears its norm topology. The finite product norm is the sup norm; no project-defined structure, predicate or additional field occurs. Universes and lambda-bound n:ℕ are typing binders, not extra hypotheses.

Constant zero sequences give non-vacuous examples; e.g. real coordinate spaces and z=0. No derivatives, integrals, division, conditional supremum or arbitrary-choice fallback occurs. No existential witness or numerical constant is returned, and the candidate limit is fixed before all functional tests. The claim is an equivalence about convergence, not an existence or compactness claim; it does not infer subsequences from L¹ boundedness. The compact-support, L∞-duality and vector-integration traps are also absent. This is the whole named project lemma, not a weak substitute for a cited theorem.

Verdict: PASS — note, production statement and challenge give the same coordinate characterization, justified by the independent continuous-dual decomposition.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement or its definition closure, including no nullary Prop warning. It exited 1 for unrelated missing notes Box-C1-Face-Trace-Inequality-Top, Box-C1-Poincare-Face-Top, Box-C1-Slice-Holder-Top, and an out-of-date built book. Its five task-status warnings concern FGU/GPSM paper notes, not this statement. Thus this is not a claim that the repository-wide coherence gate passed. This review compares source text, note, actual Lean signature and definitions; no new build or kernel replay was run. No other comparison or audit fixture was read.

