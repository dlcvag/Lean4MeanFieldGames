# Fidelity comparison — codex

## Premises reconstructed before reading the note body or Lean

Source: `literature/books/foundations/Bog07-Vol2.txt`, §8.6, Definition
8.6.1 and Theorem 8.6.2 (pp. 202–203), Theorems 8.6.7–8.6.8 (p. 206).
Fix a complete separable metric space X and an arbitrary family M of Borel
measures. Every sequence in M has a weakly converging subsequence iff M is
uniformly tight and uniformly bounded in total variation. Weak topology is
σ(M,C_b(X)). Uniform tightness means: for every ε>0 there exists a compact
Kε such that for every μ∈M, |μ|(X\Kε)<ε. Kε may depend on ε and the entire
family but not on the individual μ. For probability measures, total variation
is uniformly one and all measures are Radon on a Polish space. Theorem 8.6.7
gives compact closure for bounded tight Radon families on completely regular
spaces; 8.6.8 gives uniform tightness for weakly compact Radon families on
complete metric spaces. Thus for an arbitrary family of Borel probabilities
on a Polish space, compact closure is equivalent to uniform tightness.
No fixed compact support, moment bound, or uniform integrability of a density
is assumed. The probability case is a specialization, not the signed-measure
statement in its full generality. Empty families are allowed.

## Comparison and verdict

Verdict: PASS

The note explicitly states the probability-measure case of Bogachev, rather
than claiming the full signed-measure theorem. This is the classical Prokhorov
criterion and retains both directions. Replacing the source's strict tail
bound by ≤ does not weaken uniform tightness: apply the latter at ε/2.
Theorem 8.6.2 is sequential; 8.6.7–8.6.8 and metrizability of narrow probability
measures on Polish X justify the note's compact-closure formulation. Limits
remain probability measures: positivity is preserved and the bounded
continuous test function 1 preserves total mass. Polish topology rather than
a specified complete metric is equivalent here, since a compatible complete
separable metric exists and neither Borel sets nor narrow convergence changes.

The source implementation in `lean/AnalysisBase/Transport/NarrowConvergence.lean`
and the requested challenge have identical binders and conclusion. There is
no hypothesis of tightness hiding inside the family S or inside the space.
The proof combines the two corresponding Mathlib implications after installing
a compatible complete metric. The upstream definitions and implications were
checked in Mathlib's `MeasureTheory/Measure/{ProbabilityMeasure,Tight,Prokhorov}.lean`.

Definitions: body PASS — `IsTightMeasureSet` is a filter formulation, whose
`isTightMeasureSet_iff_exists_isCompact_measure_compl_le` is exactly the uniform
compact-tail condition. Carrier PASS — `ProbabilityMeasure X` is the subtype
of measures with `IsProbabilityMeasure`, not all finite or signed measures;
its topology is induced by `toFiniteMeasure` with the weak/narrow topology.
Representative independence PASS — the subtype coercion preserves the measure,
and the image set `{μ | μ∈S}` does not discard or add measures. Characterization
PASS — all and only tight probability families are covered. Choice independence
PASS — choosing a compatible metric in the proof changes none of these objects.
There is no local project structure used by this signature.

Witness dependencies: the compact K for a tightness assertion depends on X,
S and ε and is uniform over μ∈S. No convergence rate, common compact support,
or uniform moment constant is claimed. The equivalence introduces no further
choice of witness in its surface signature.

Vacuity and traps: on X=R, S={δ₀} satisfies both sides. S=∅ is also handled;
if X is empty, no probability measure exists and only the empty family occurs.
For contrast S={δₙ:n∈N} in R is neither tight nor relatively compact, so this
is not a disguised assertion that all probability families are compact. No
Bochner integral, derivative or division occurs in the target. The narrow
topology tests bounded continuous functions, which are integrable under finite
probabilities. Nothing invokes L¹ boundedness alone to infer weak compactness,
asserts L∞ duality, or uses compact support to assert a boundary condition.
The statement is readable standard measure theory and is the full named
probability criterion, not a weak substitute.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| X : Type* | source |
| [TopologicalSpace X] | typing |
| [PolishSpace X]: compatible complete separable metric | source |
| [MeasurableSpace X] | typing |
| [BorelSpace X]: measurable sets are Borel | source |
| S : Set (ProbabilityMeasure X), universally arbitrary | source |
| ProbabilityMeasure underlying μ : Measure X | source |
| ProbabilityMeasure subtype property IsProbabilityMeasure μ (mass one) | source |
| Unfolded tightness: every ε>0; some compact K; every μ∈S | source |

## Mechanical checks and audit limits

`python3 tools/mfg.py coherence` was run without `--write`. It exited 1
because the built book and status editions are out of date. It also printed
five unrelated paper-task warnings and a global count of 422 upstream
declarations without notes. It printed no warning for this statement and no
zero-argument Prop warning in its closure. The relevant local definitions
were inspected directly; none conceals a fixed mathematical assertion.
No build, audit recording, approval, or Git write was performed. This is a
fidelity verdict, not a new kernel or challenge-check receipt. No other
system's comparison or seeded expected verdict was consulted.
