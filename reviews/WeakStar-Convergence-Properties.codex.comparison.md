# Fidelity comparison: WeakStar-Convergence-Properties

Audit system: codex. Date: 2026-11-23. Source reconstructed before reading the note body, Lean statement, or challenge. Only citation metadata was consulted first. Source: `literature/books/foundations/Brezis2011.pdf`, checked against bibliography key `brezisFunctionalAnalysisSobolev2010` (the bibliography correctly records publication year 2011 despite the key suffix). No other comparison was read.

## Source premises and quantifiers (recorded first)

Brezis §3.4, Proposition 3.13, printed p.63. Standing setting: a real Banach space E (§3.2, p.57), continuous dual E′ with its norm, its weak topology σ(E′,E″), and its weak-star topology σ(E′,E). For every sequence (f_n) in E′ and f∈E′: (i) weak-star convergence to f iff f_n(x)→f(x) for every x∈E; (ii) norm convergence implies weak convergence in E′, and weak convergence implies weak-star convergence; (iii) weak-star convergence implies the sequence of real operator norms is bounded and ‖f‖≤liminf_n‖f_n‖; (iv) for every sequence x_n∈E and x∈E, weak-star convergence f_n→f together with norm convergence x_n→x implies f_n(x_n)→f(x). The bound in (iii) may depend on E and the whole sequence; it is uniform in n. Completeness of E is relevant to uniform boundedness. In (iv), x_n must converge strongly, not just weakly (Remark 9 gives the caution).

## Source against note; note against Lean

All four clauses of Proposition 3.13 are present. Splitting its clause (ii) into two implications produces the five conjuncts in the note and Lean. Replacing weak-star convergence in clauses (iii) and (iv) by pointwise convergence is equivalent by the first conjunct, not an added restriction. The primal sequence in the last clause converges in the norm topology of E, as the source requires. The production declaration at `lean/AnalysisBase/FunctionalAnalysis/WeakTopologyBasics.lean:220` and its challenge have the same types, implications, and quantifier order. No subsequence or reflexivity hypothesis has been inserted.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe level needed to represent the source space in Lean. |
| `E : Type u_1` | source | The arbitrary underlying Banach space E of the source. |
| `[NormedAddCommGroup E]` | standing | Normed additive structure of the source Banach space. |
| `[NormedSpace ℝ E]` | standing | Real normed-vector-space structure. |
| `[CompleteSpace E]` | standing | E is Banach in the source; needed for Banach–Steinhaus. |
| `f : ℕ → StrongDual ℝ E` | source | Arbitrary sequence of continuous dual functionals. |
| `f₀ : StrongDual ℝ E` | source | Arbitrary proposed limit. |
| `n : ℕ` in the weak-star sequence in conjunct (1) | source | All sequence indices. |
| `x : E` in conjunct (1) | source | Pointwise convergence at every primal vector. |
| `n : ℕ` in the evaluation sequence in conjunct (1) | source | Sequence of scalar values at x. |
| Norm-convergence antecedent `Tendsto f atTop (𝓝 f₀)` in conjunct (2) | source | Source clause (ii), first implication. |
| `n : ℕ` in the weak-space sequence in conjunct (2) | source | Same sequence, with weak topology on E′. |
| Weak-convergence antecedent in conjunct (3) | source | Source clause (ii), second implication. |
| `n : ℕ` in the antecedent's weak-space sequence in conjunct (3) | source | All indices of the weakly convergent sequence. |
| `n : ℕ` in the consequent's weak-dual sequence in conjunct (3) | source | All indices of the same sequence for weak-star convergence. |
| Pointwise-convergence antecedent in conjunct (4) | source | Equivalent to the weak-star hypothesis of source clause (iii), by conjunct (1). |
| `x : E` in the antecedent of conjunct (4) | source | Every primal vector is tested. |
| `n : ℕ` in that evaluation sequence | source | All scalar sequence indices. |
| `n : ℕ` in `liminf (fun n => ‖f n‖) atTop` | source | Norm liminf along the full sequence. |
| `u : ℕ → E` in conjunct (5) | source | Arbitrary primal sequence in clause (iv). |
| `x : E` in conjunct (5) | source | Arbitrary strong limit of u. |
| Pointwise-convergence antecedent in conjunct (5) | source | Equivalent form of source weak-star convergence. |
| `y : E` in that antecedent | source | Every primal test vector, independently of x and u. |
| `n : ℕ` in that antecedent's scalar sequence | source | Every index of f. |
| `Tendsto u atTop (𝓝 x)` | source | Strong convergence of the primal sequence, not weak convergence. |
| `n : ℕ` in `fun n => f n (u n)` | source | The paired sequence uses the same n in both factors. |

The bound implicit in `Bornology.IsBounded (Set.range f)` quantifies one real norm bound for all indices n; this is exactly the source's boundedness claim. `Set.range` contains every f(n), not just a tail or a selected subsequence. There is no project-defined structure or bundle in the statement and no hidden field hypothesis.

## Proof check and dependence

The initial topology gives (1). Norm convergence implies convergence under every bounded linear functional on E′, proving (2). Testing weak convergence on the canonical evaluations J(x)∈E″ proves (3). Pointwise convergence makes every scalar sequence f_n(x) bounded; since E is Banach, uniform boundedness gives M<∞ with ‖f_n‖≤M for all n. The inequalities |f_n(x)|≤‖f_n‖‖x‖, passage to the liminf, and the operator-norm characterization yield ‖f₀‖≤liminf ‖f_n‖. Finally,

`|f_n(u_n) - f₀(x)| ≤ M ‖u_n-x‖ + |f_n(x)-f₀(x)| → 0`.

M may depend on E and the entire sequence f, uniformly in n. The same bound works for every primal sequence u; the final universal quantifiers are not hidden inside an existential bound depending on n. The theorem makes no quantitative claim of a bound depending only on a dimension or exponent, consistent with Brezis.

## Definitions, junk values, vacuity, and traps

`StrongDual ℝ E` is `E →L[ℝ] ℝ` with its operator norm. `WeakDual ℝ E` carries the initial topology of evaluations at E, whereas `WeakSpace ℝ (StrongDual ℝ E)` carries the initial topology of evaluations by the full continuous bidual E″. Inspection of Mathlib's `Spaces/WeakDual.lean` and `Spaces/WeakBilin.lean` confirms these are distinct topologies on the same carrier. The conversion maps are identity linear equivalences. Thus the intermediate weak topology has not been mistakenly replaced by weak-star topology. Boundedness is in the normed `StrongDual`, not the weaker bornology of `WeakDual`.

Definition-body check: all three topologies and evaluation functions are correct. Carrier/type check: every f_n and f₀ is an actual continuous linear functional. Representative-independence check: no quotient representative is involved. Characterization check: the two weak topologies use exactly the source's test spaces. Choice check: no choice or fallback defines the dual objects, the conversion maps, or the statement.

The real-valued `Filter.liminf` deserves a separate junk-value check. Mathlib defines it using the supremum of eventual lower bounds; on an arbitrary unbounded real sequence conditional completeness can cause a default value. Here every norm is nonnegative and the very same pointwise-convergence antecedent implies a finite global upper bound by Banach–Steinhaus. The set of eventual lower bounds is therefore nonempty and bounded above, and the real liminf is the ordinary finite mathematical liminf. The production proof explicitly establishes boundedness before its liminf estimate. No default value is used. No integral, derivative, or division occurs in the target.

Nonvacuity: E=ℝ with constant f_n=f₀ (e.g. the identity) and any norm-convergent u_n satisfies the assumptions. The zero Banach space and zero functional sequence also have their correct harmless meaning. Strong convergence in the pairing clause is necessary: in ℓ² take u_n=e_n and f_n(v)=⟨v,e_n⟩; both sequences converge weakly/weak-star to zero but f_n(u_n)=1. The actual statement excludes this counterexample by retaining strong convergence of u_n. It does not identify (L∞)′ with L¹ or claim subsequence compactness from L¹ boundedness. There is no compact-support or non-scalar-target issue. The five-part packaging is readable and contains the whole source proposition, not a preparatory lemma.

## Mechanical warnings

The centrally run `python3 tools/mfg.py coherence` completed with exit 1 because the built book edition is out of date. Its only named warnings concerned unrelated open tasks `GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold`, and `GPSM16-Lemma-Parameters`; its global informational inventory lists 331 upstream declarations without notes. It printed no warning for this statement and no zero-argument `Prop` warning. No build, audit-record command, or git write was run.

Verdict: PASS
The complete source proposition is faithfully represented. Completeness and the strong convergence hypothesis prevent the relevant failures, and the real liminf is used only under hypotheses guaranteeing its ordinary value.
