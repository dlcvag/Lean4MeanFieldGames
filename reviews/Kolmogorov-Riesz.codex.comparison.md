# Fidelity audit: Kolmogorov-Riesz

Auditor: codex (OpenAI); 2026-11-27. Independent comparison; no other auditor comparison consulted.

## Source premises recorded before reading Lean

Source inspected: `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies the 2011 book (ISBN 978-0-387-70914-7); the key suffix is not the publication year. Chapter 4, pp. 89–90, fixes a sigma-finite measure space, real scalar functions, and identification modulo equality almost everywhere.

Theorem 4.26, pp. 111–113, fixes any bounded subset F of real Lp(R^N), 1 ≤ p < infinity. For each epsilon > 0 there must be a delta > 0 such that every f in F and every translation h with |h| < delta satisfy ||f(.+h)-f||p < epsilon. This gives compact closure after restriction to any measurable finite-measure set. Corollary 4.27, pp. 113–114, adds: for each epsilon > 0 there exists a bounded measurable set Omega such that every f in F has exterior norm < epsilon, and concludes global compact closure. Remark 13, p. 114, states the converse. Thus the global equivalence has three conditions: boundedness, uniform translation continuity and uniform spatial tails. No uniformity parameter may depend on f.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| d : ℕ | ruled | plan.md section 14; positive dimensions are the source setting, and the d=0 extension is proved below |
| p : ℝ≥0∞ | source | Exponent of Lp |
| [Fact (1 ≤ p)] / Fact.out | source | Lower endpoint 1 is included |
| hp_top : p ≠ ⊤ | source | Finite exponent |
| ι : Type* | typing | Indexing a set by an arbitrary family |
| f : ι → EuclideanSpace ℝ (Fin d) → ℝ | source | Family whose range is the source set |
| hf : ∀ i, MemLp (f i) p volume | source | Every member belongs to real Lp |
| i in hf and range | typing | Index of a member, with quotient map toLp |
| TotallyBounded (range toLp) | source | Compact closure in the complete Lp metric |
| Bornology.IsBounded (range toLp) | source | Norm boundedness |
| HasUniformLpTails: ε : ℝ | source | Tolerance in (27) |
| HasUniformLpTails: 0 < ε | source | Positive tolerance |
| HasUniformLpTails: ∃ R : ℝ | source | Bounded set in (27) replaced by an enclosing ball |
| HasUniformLpTails: 0 < R | typing | Can enlarge the enclosing radius to be positive |
| HasUniformLpTails: ∀ i and exterior norm < ε | source | Uniformity over the entire set in (27) |
| Translation ε : ℝ | source | Tolerance in (22) |
| Translation 0 < ε | source | Positive tolerance |
| Translation ∃ δ : ℝ | source | Uniform translation scale |
| Translation 0 < δ | source | Positive scale |
| h : EuclideanSpace ℝ (Fin d) | source | Every translation vector |
| ‖h‖ < δ | source | Small translations |
| Translation ∀ i | source | Same δ for every member |
| eLpNorm (f i (. + h) - f i) < ofReal ε | source | Exactly the source translation estimate |

## Source → note → Lean

Verdict: PASS

The statement at `lean/AnalysisBase/Lp/KolmogorovRiesz.lean:555` and its challenge express the full global criterion. The note cites the sufficiency theorem and corollary accurately; the converse is also printed in Remark 13, p. 114. Passing from a set to the range of an indexed family loses nothing, including repeated indices and the empty set. Complete real Lp identifies total boundedness with compact closure. A bounded measurable exceptional set fits in a positive closed ball, and such balls are themselves bounded measurable sets, so the two formulations of tails are equivalent.

The only project predicate is `HasUniformLpTails`. Body: PASS (∀epsilon>0 ∃R>0 ∀i, exterior norm<epsilon). Carrier: PASS (real functions on Euclidean space). Representative independence: PASS, including translation because Lebesgue translation preserves null sets. Characterization: PASS by the enclosing-ball argument and monotonicity. Choice dependence: PASS, no arbitrary representative is used observably. `toLp` is legitimate because hf supplies membership; its selected representative is a.e. equal to the original. The Lp norm is not an infinity-to-real zero: hf makes all displayed norms finite, and translation/subtraction preserve membership.

Proof check independent of the implementation: compact closure yields a finite epsilon-net, common tail radii for its centers, and a common translation scale from continuity of translation. Triangle inequalities extend these to the family. Conversely translation continuity gives uniform mollification error; tails reduce to a ball; boundedness gives uniform bounds and equicontinuity for the fixed mollifications, so Ascoli and a finite net give total boundedness. This is the full criterion, not merely one implication. For d=0 tails vanish and translations are zero, leaving bounded iff totally bounded in R, a valid finite-dimensional fact.

R and δ may depend on the family, epsilon, p and d, but never on i; δ is also chosen before h. No unreported constant occurs. Zero and finite families satisfy the conditions, while translating a fixed nonzero compactly supported function to infinity shows why tails are necessary. Boundedness alone at p=1 is not being used to claim weak compactness. At p=infinity a singleton indicator of [0,1] is totally bounded but translations fail norm continuity, and the singleton constant 1 fails tails. The exclusions and real target are justified. No differentiation, division by zero, C_c-domain ambiguity or nonintegrable Bochner integral appears.

## Mechanical and scope checks

`python3 tools/mfg.py coherence` completed: no warning names this statement or a nullary Prop in its closure. The only warnings concern three unrelated open paper tasks; the sole failure is the already stale built book edition. No files were regenerated. This is a fidelity audit by source and definition inspection, not a new kernel/build certification. The production and challenge signatures agree; no additional section hypotheses were found. Other comparison files and the seeded-test expectations were not read.

