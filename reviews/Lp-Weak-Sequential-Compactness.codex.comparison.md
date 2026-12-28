# Fidelity audit: Lp-Weak-Sequential-Compactness

Auditor: codex (OpenAI); 2026-11-27. Independent comparison; no other auditor comparison consulted.

## Source premises recorded before reading Lean

Source inspected: `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies the 2011 book (ISBN 978-0-387-70914-7); the key suffix is not the publication year. Chapter 4, pp. 89–90, fixes a sigma-finite measure space, real scalar functions, and identification modulo equality almost everywhere.

Theorem 3.18, p. 69: every bounded sequence in a reflexive Banach space has a weakly convergent subsequence. Theorem 4.10, p. 95, applies it to real Lp, 1<p<infinity. Neither separability nor finite total measure is a source hypothesis (Chapter 4 still assumes sigma-finiteness). For each sequence there exist one strictly increasing index map and one Lp limit such that EVERY continuous linear functional converges along that same subsequence. This is weak, not weak-star, convergence.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| α : Type* | standing | Underlying measure space |
| MeasurableSpace α | standing | Sigma-algebra |
| μ : Measure α | standing | Measure |
| [IsFiniteMeasure μ] | ruled | plan.md section 7 restricted-statement decision of 22 November 2026; explicitly disclosed finite-measure case |
| [IsSeparable μ] | ruled | plan.md section 7 restricted-statement decision; source needs no separability, and Fidelity says so |
| IsSeparable.exists_countable_measureDense | ruled | plan.md section 7 decision, disclosed separable-measure restriction |
| 𝒜 and 𝒜.Countable in the field | ruled | plan.md section 7 decision; a countable approximating family |
| MeasureDense.measurable | ruled | plan.md section 7 decision; every member of 𝒜 measurable |
| MeasureDense.approx: measurable S, μ S finite, ε>0, ∃T in 𝒜 with μ(S△T)<ε | ruled | plan.md section 7 decision; μ finite makes the finite-S qualifier automatic |
| p : ℝ≥0∞ | source | Lp exponent |
| [Fact (1 ≤ p)] / Fact.out | typing | Normed-space instance, follows from hp |
| hp : 1 < p | source | Reflexive range |
| hp_top : p ≠ ⊤ | source | Finite exponent |
| u : ℕ → Lp ℝ p μ | source | Sequence in the Banach space |
| hu : Bornology.IsBounded (Set.range u) | source | Uniform norm boundedness of the sequence |
| ∃ x : Lp ℝ p μ | source | Single weak limit |
| ∃ φ : ℕ → ℕ | source | Single subsequence |
| StrictMono φ | source | Strictly increasing indices |
| ∀ f : StrongDual ℝ (Lp ℝ p μ) | source | Every continuous linear functional, after x and φ |
| n : ℕ in Tendsto | source | Subsequence parameter |
| Tendsto (f (u (φ n))) to f x | source | Weak convergence against the entire dual |

## Source → note → Lean

Verdict: PASS

The target at `lean/AnalysisBase/Lp/Reflexive.lean:79` agrees with the challenge and the note. The Statement declares both finite measure and the precise measure-separability condition. Fidelity explicitly states that Brezis's general result needs neither restriction. This satisfies the restricted-statement decision in plan.md section 7; the note must not be counted as full coverage of the general source result. Calling the replacement of countable generation a generalization is meaningful only for that separate definition, not for Theorem 3.18, which has no separability premise. The subsequent explicit scope disclosure makes the overall restriction clear.

The upstream `IsSeparable` and `MeasureDense` fields were read, not assumed from their names. On a finite measure space they are exactly the approximation definition in the Statement. Body and characterization: PASS for that definition; carrier: PASS; null-set invariance: PASS; arbitrary-choice dependence: PASS. The family of approximating sets is existential, with no chosen member entering the theorem's conclusion. There is no project-defined compactness bundle.

Independent proof: finite p>1 makes Lp a reflexive Banach space. Apply Brezis 3.18 to the bounded sequence to obtain the desired weak subsequence directly; this already proves the theorem under a weaker measure-separability hypothesis than the one stated. Alternatively, rational simple functions on the countable measure-dense family make conjugate Lq separable; duality then makes (Lp)* separable. Its evaluations metrize the weak topology on a bounded ball, which is weakly compact by reflexivity, giving sequential compactness. Either route works for completed finite measures such as completed Lebesgue measure on [0,1].

The witness order is correct: x and φ are chosen before the universally quantified dual functional f. `StrictMono φ` prevents choosing a constant index map, and all continuous dual functionals are tested, not merely one countable selection. x and φ may depend on the whole sequence and ambient measure/p, not on f. This is weak convergence, not weak-star convergence against L1.

The zero sequence on [0,1] and constant nonzero Lp sequences show satisfiability. Zero measure is benign. There are no raw integrals, derivatives or divisions in the statement, and Lp membership ensures norm finiteness and a.e.-representative invariance. The p=1 bounded-only weak-compactness trap is excluded. At infinity the note correctly supplies the Rademacher example: any subsequence spans an isometric copy of finite-support ℓ1 combinations; the bounded functional assigning alternating signs to its basis extends by Hahn–Banach, so that subsequence cannot be weakly convergent. Weak-star compactness is a separate theorem and cannot replace this conclusion. At p=1, normalized shrinking indicators on [0,1] give the standard lack of uniform integrability and hence of weak subsequential compactness.

## Mechanical and scope checks

`python3 tools/mfg.py coherence` completed with no warning for this statement and no nullary-Prop warning in its closure. Its three task warnings concern unrelated paper results; its sole failure is the stale built book edition. No regeneration or new Lean compilation was performed. The production signature agrees with the named challenge. No other auditor comparison or seeded-test expectation was read.

