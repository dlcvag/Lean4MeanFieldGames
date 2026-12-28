# Fidelity comparison: Prob-Simplex-Contraction-Fixed-Point-Exists-Unique

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

The cited local Gomes–Pimentel–Voskanyan book, literature/books/GomesPimentelVoskanyan2016.pdf, §10.1, printed pp. 91–93, concerns first-order nonlocal PDE: all initial probability measures m0 with a density, a C² terminal cost, a coupling continuous into C², uniformly bounded C² norms and a C¹ Lipschitz estimate in Wasserstein distance. The conclusion is existence of a PDE solution, not uniqueness of a contraction fixed point. Section 10.2, pp. 93–94, explicitly uses Schauder. The other cited paper is absent from literature; the author preprint https://arxiv.org/pdf/0903.1620 was consulted. It assumes a finite state space, probability vectors and costs; Theorem 1 proves existence of a Nash minimizer from quasiconvexity and continuity (not a contraction). Its large-entropy contraction result is Proposition 10, §5.6, on the coupled population/value map, assuming C¹ costs and sufficiently large entropy. These source premises do not supply a strict sup-metric contraction hypothesis for an arbitrary simplex self-map. Independently, the Banach fixed-point principle would require a nonempty complete metric space and a self-map with a uniform Lipschitz factor K in [0,1), and would give exactly one fixed point.

## Comparison and verdict

Verdict: FAIL — The Statement matches a correct Banach fixed-point lemma, but its Fidelity section attributes it to sources that do not state it. It is not labelled or explained as a project lemma, as section 7 requires.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Source correspondence / justification |
|---|---|---|
| universe u_1 | typing | Universe level of a carrier type; no mathematical restriction. |
| ι : Type* | source | Finite state index set, allowing arbitrary names for the states. |
| [Fintype ι] | source | Finite number of states. |
| [Nonempty ι] | standing | A probability distribution requires at least one state; the paper uses d>1. |
| Φ : (ι → ℝ) → (ι → ℝ) | excess | Arbitrary simplex self-map is not the cited Nash-minimizer theorem or the cited nonlocal PDE operator; no project-lemma ruling is claimed in the note. |
| K : NNReal | excess | The cited passages provide no uniform contraction factor; this is substantive, not a typing requirement. |
| K.val : ℝ (NNReal underlying value) | typing | Representation of a real factor. |
| K.property : 0 ≤ K.val | excess | Bundled factor nonnegativity, a contraction-lemma premise, not a hypothesis of the cited source result. |
| hMap : MapsTo Φ Δ Δ | source | Self-map property in a fixed-point argument; this by itself gives no contraction. |
| hK : K < 1 | excess | Strict contraction is absent from both cited passages. |
| hLip | excess | Global sup-metric contraction on the simplex is the added mathematical hypothesis. |
| m₁ in hLip | source | First probability vector being compared. |
| m₁ ∈ ProbSimplex ι | source | Probability constraint. |
| m₂ in hLip | source | Second probability vector being compared. |
| m₂ ∈ ProbSimplex ι | source | Probability constraint. |
| m_star in ∃! | typing | Fixed-point witness, determined uniquely by Φ on Δ. |
| ProbSimplex.ι | source | Finite state set. |
| ProbSimplex.[Fintype ι] | source | Finite sum over states. |
| ProbSimplex.m | source | Real vector of probabilities. |
| ProbSimplex.i | source | Every state index. |
| ProbSimplex: 0 ≤ m i | source | Each probability coordinate is nonnegative. |
| ProbSimplex: ∑ i, m i = 1 | source | Total mass one. |

## Source against note; note against Lean

The production theorem is at lean/MFG/FiniteState/Existence.lean:147. It has exactly the note's quantifier order and conclusion: uniqueness among vectors which are in the simplex AND fixed; it does not claim uniqueness of fixed points outside the simplex. There is no challenge for this target. The simplex is the direct set `{m : ι→R : (∀i, 0≤m i) ∧ ∑i,m i=1}` in lean/MFG/Spec/FiniteState/Basic.lean:49, not a bundle hiding assumptions. Its current location also makes the note's explanation that it lives outside Spec outdated.

The source claim fails independently of Lean correctness. The local GPV book explicitly invokes Schauder in §10.1 on p.93, not Banach contraction, and treats a PDE fixed point. The cited finite-state paper is absent from literature; its author preprint's Theorem 1 proves existence of Nash minimizers from quasiconvexity/continuity, not this lemma. The preprint's separate large-entropy result concerns an iterate of a coupled population/value map. Version/section numbering may differ from the journal, so the local GPV contradiction is the decisive fully local citation check. The source reconstruction above identifies that limitation rather than pretending to have checked an unavailable journal PDF.

Concrete counterexample to the alleged implication from the cited hypotheses: the identity map on the two-state simplex is continuous, preserves the simplex and has every probability vector as a fixed point. For distinct m₁,m₂, the inequality d(m₁,m₂)≤K d(m₁,m₂) fails for every K<1. Continuity/compactness in a Schauder/Brouwer argument therefore cannot supply hLip or unique fixed points. In the Nash-minimizer setting, zero costs and zero terminal values satisfy the quasiconvexity and continuity assumptions and every stochastic matrix is a Nash minimizer. These counterexamples refute the claimed source correspondence, not the conditional Lean theorem.

## Independent proof and dependence check

The finite simplex is nonempty (a unit mass at any state), closed in the finite-dimensional sup-norm space, and hence complete. Restrict Φ to it. Iteration satisfies d(m_{n+1},m_n)≤K^n d(m₁,m₀), so the geometric tail makes the sequence Cauchy. Its limit lies in Δ and is fixed by Lipschitz continuity. Two fixed points have distance ≤K times their distance, hence coincide. The witness depends only on Φ restricted to Δ and the index set, not on the choice of starting mass or the chosen valid K. Thus this is an appropriate project lemma after the Fidelity section says it has no such printed source and the note is tagged `project-lemma`, as required by plan.md section 7 (decision of 22 November 2026). That repair is not made during this audit.

## Other checks

Constant maps into Δ with K=0 witness satisfiability, including a singleton index type. The finite sup metric matches the note; no Euclidean-norm substitution is used. NNReal's bundled nonnegativity was unpacked above. There are no project structures beyond the set predicate, and no integrals, derivatives, divisions, quotient representatives, or zero-argument Prop definitions. The witness chosen in the proof has a unique mathematical characterization, so Classical choice is harmless here. The statement is readable and useful as a lemma, but does not establish an MFG equilibrium until the relevant response map has actually been shown contractive.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.
