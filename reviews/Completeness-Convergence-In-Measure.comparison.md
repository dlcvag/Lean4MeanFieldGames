# Fidelity comparison: Completeness-Convergence-In-Measure

Auditor: codex (OpenAI); 2026-11-24.

## Source premises reconstructed first

Source inspected before opening Lean or challenge: `literature/books/foundations/Friedman1982.pdf`, Chapter 2, §2.1, printed p.29, and §2.4, printed pp.37–39 (PDF leaves 18,22–23), especially Corollary 2.4.4, p.39. Citation metadata and citation-bearing sentences were used to locate these passages.

Fix an arbitrary measure space (X,Q,μ); neither finiteness nor sigma-finiteness nor completeness is assumed. For every sequence of measurable extended-real functions f_n that are finite a.e., if for each ε>0 the measure of {|f_m−f_n|≥ε} tends to zero jointly as m,n→infinity, there exists a measurable function f finite a.e. such that μ{|f_n−f|≥ε}→0 for every ε>0. No fixed rate is asserted. Corollary 2.4.4 uses Theorem 2.4.3's almost-uniform convergent subsequence. That proof chooses n_k with summably small exceptional sets, obtains a real uniform limit off decreasing exceptional sets, and defines it as zero on the null remainder. Thus the limit can depend on the whole sequence and measure, and is unique only up to a.e. equality; an everywhere finite representative is legitimate by modifying measurable null sets. The source's ≥ threshold is material but equivalent to > by rescaling ε.

## Comparison and verdict

Verdict: PASS

The source explicitly assumes only a measure space, not a finite or sigma-finite measure space. The note retains that quantification. It replaces a.e.-finite extended-real measurable functions by genuine real measurable functions and explains the representative change. This is equivalent: for each input function its infinite-value set is measurable and null; zeroing it gives a measurable real function. The countable union of these sets is null, so every difference event has unchanged measure. The real-valued limit produced by Lean also qualifies as the source's a.e.-finite limit. This argument does not require completion of μ.

`lean/AnalysisBase/Lp/MeasureComplements.lean:119` matches `Challenges/AnalysisBase/Lp/MeasureComplements.lean:33` and the note's Statement. The Cauchy condition tends jointly in `(n,m)` through `atTop` on `ℕ × ℕ`, not just along the diagonal n=m (which would be vacuous). It controls μ itself as an extended nonnegative real, not `μ.real`, so infinite measure cannot silently become zero. The conclusion asserts measurability of g as well as convergence. The human-readable Friedman citation is verified in the local PDF; the empty `sources` array is not a claim that the cited passage is absent.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `α` | typing | No mathematical restriction. |
| `α : Type*` | source | The arbitrary underlying space X. |
| `[MeasurableSpace α]` | source | The source's sigma-algebra Q. |
| `μ : Measure α` | source | Arbitrary measure; no size or completeness restriction. |
| `f : ℕ → α → ℝ` | source | The source's sequence after the a.e.-finite representative normalization justified above. |
| `hf : ∀ n, Measurable (f n)` | source | Every member of the sequence is measurable. |
| `n : ℕ` in `hf` | source | Universal sequence index. |
| `hcauchy` | source | Cauchy in measure for all positive thresholds. |
| `ε : ℝ` in `hcauchy` | source | Arbitrary real error threshold. |
| `0 < ε` in `hcauchy` | source | Positive thresholds exactly as in the source. |
| `p : ℕ × ℕ` in the `Tendsto` expression | source | Both indices tend independently to infinity. |
| `x : α` in the exceptional event | typing | Event's point variable; no added hypothesis. |
| `g : α → ℝ` existentially quantified | source | An everywhere finite representative of the measurable a.e.-finite limit. |
| `Measurable g` | source | The limit is measurable, not merely a formal pointwise selection. |
| Threshold `ε : ℝ≥0∞` inside `TendstoInMeasure` | typing | Upstream encoding of error sizes by extended distance; finite positive thresholds suffice, and the infinity event is empty for real functions. |
| `0 < ε` inside `TendstoInMeasure` | source | Every positive threshold must converge. |
| Sequence index and point variable inside `TendstoInMeasure` | source | The full original sequence converges in measure on X. |

There are no project-defined structures, no bundled hidden hypotheses, and no project predicate with zero arguments in this statement. `Measure` and `MeasurableSpace` are the standard upstream measure-space structures.

## Independent proof and witness dependence

For each k choose a tail index where the difference event at threshold 2^{−k−1} has measure at most 2^{−k}. Choose a strictly increasing subsequence n_k meeting these thresholds. Let E_k be the adjacent-difference event and F_m=⋃_{k≥m}E_k. Countable subadditivity gives μ(F_m)≤2^{1−m}; thus S=⋂_m F_m is measurable and null, without any finite-measure assumption on X. Off S the tail differences form a convergent geometric series, so f_{n_k}(x) is Cauchy in R and has a real limit. Define the subsequence as zero on S; its everywhere pointwise limit g is measurable. Off F_m, its distance from f_{n_m} is at most 2^{−m}. This proves convergence in measure for the subsequence. The original Cauchy condition and the triangle inequality then prove convergence for the whole sequence.

The witness g may depend on μ and the entire sequence f. Threshold-tail indices may depend on both ε and the requested measure error. No rate, pointwise convergence of the full sequence, or common exceptional set of uniform convergence for that full sequence is promised. Values on S are immaterial; any measurable modification there gives the same convergence-in-measure class. This matches the source's a.e. uniqueness, not a canonical pointwise limit assertion.

## Definitions, vacuity, junk values, and known traps

Definition body: PASS. `TendstoInMeasure` is exactly that every positive-distance exceptional event has measure tending to zero; the source's absolute value is the real metric. Carrier/type: PASS, all input and output values are finite real numbers, with complete scalar target. Representative independence: PASS, countably many measurable null modifications leave all relevant event measures unchanged. Characterization: PASS, joint product-order `atTop` means `∀δ>0, ∃N, ∀n,m≥N`, not a diagonal or existential-pair weakening. Arbitrary choice: PASS, the proof chooses subsequences and pointwise limits with their defining properties and proves measurability and convergence; it does not smuggle an unconstrained selected function into a premise.

The constant zero sequence satisfies all hypotheses on every measure space, including μ=0 and infinite counting measure. On counting measure over ℕ, f_n=1_{\{1,…,n\}} is not Cauchy in measure: for n≠m the half-unit difference event has positive counting measure. Thus an infinite event measure does not accidentally pass through a real-valued zero conversion. On a one-point probability space an alternating 0/1 sequence is not Cauchy despite diagonal differences always vanishing, confirming that joint quantification matters. No integral, derivative, division, or extended-real subtraction occurs in the formal hypothesis. No L¹ boundedness-to-weak-compactness claim, L-infinity duality, or test-support issue is present. The conclusion is the full completeness theorem, not just a subsequence result. The hypotheses are ordinary measure-theoretic notions.

## Mechanical warnings and scope of verification

The parent auditor ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because generated book/status editions were stale, with three unrelated GPSM task warnings and a global notice concerning 388 undocumented upstream declarations. It printed no warning specific to this statement and no zero-argument `Prop` warning for its closure. This is not a claim that the whole coherence gate passed. The source, statement, challenge, relevant definitions, and proof text were inspected; this audit did not rebuild Lean or record an approval.
